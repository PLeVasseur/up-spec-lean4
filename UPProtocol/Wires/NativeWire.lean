import UPProtocol.Wires.ReplayWindow

/-!
# Borrowing a native value from its carrying frame

* up-l1/wires/native/layout-and-abi.adoc (oft-sid req~wire-native-agreement~1,
  req~wire-native-complete-comparison~1, req~wire-native-three-identities~1).
* up-l1/wires/native/payload-types.adoc (req~wire-native-padding-meaningless~1,
  req~wire-native-zero-size-present-payload~1, req~wire-native-no-invalid-bits~1).
* up-l1/wires/native/in-place-and-bounds.adoc (req~wire-native-in-place~1) and
  up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-receive-view~1,
  req~wire-native-view-read-only~1, req~wire-native-view-lifetime~1).
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~1, req~wire-native-clock-failure-fail-closed~1).
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-profile-v1~1,
  req~wire-e2e-native-extent-limit~1, req~wire-e2e-native-span-exact~1,
  req~wire-e2e-native-crc-spans~1) and up-l1/wires/e2e/frame-checks-and-refusals.adoc
  (req~wire-e2e-native-selector-same-bytes~1, req~wire-e2e-native-verdict-names-shape~1).
-/

namespace UPProtocol.Wires.Native
open E2E

/-- Relative byte range of a scalar field or a merged set of meaningful bytes. -/
structure Span where
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- A flattened scalar leaf retains its full path in the agreed nested type. -/
structure Leaf where
  path : List String
  scalar : String
  bytes : Span
  deriving DecidableEq, Repr

/-- Complete structural comparison includes the deployed type name and every field.
A short schema hash may accelerate lookup but never establishes layout equality alone. -/
structure Layout where
  typeID : String
  size : Nat
  alignment : Nat
  fields : List Leaf
  deriving DecidableEq, Repr

/-- Writer evidence supplied by the binding for this peer incarnation. -/
structure Identity where
  layout : Layout
  abi : String
  schemaHash : Option Nat
  deriving DecidableEq, Repr

/-- Released type, encoding and span record. Type admission covers all-bit validity,
fixed layout and identical meaningful offsets for every admitted union alternative. -/
structure Agreement where
  expected : Identity
  encoding : BitVec 16
  spans : List Span
  typeAdmitted : Bool
  deriving Repr

/-- A plain frame, a replay-checked ingress frame, or a response tied to a call. -/
inductive Mode where
  | plain
  | ingress (policy : Replay.Policy) (binding : Binding) (state : Replay.State) (slotFree : Bool)
  | reply (binding : Binding) (call : Call)

/-- Header bytes before any gap. Plain native places the value at zero. -/
def header : Mode → Nat
  | .plain => 0
  | .ingress p _ _ _ => headerSize p.route.kind
  | .reply _ _ => 48

/-- Round header length up to the next allowed inner address offset. -/
def offset (m : Mode) (a : Agreement) : Nat :=
  let alignment := a.expected.layout.alignment
  ((header m + alignment - 1) / alignment) * alignment

/-- Exact configured outer length of a present native value. -/
def extent (m : Mode) (a : Agreement) : Nat := offset m a + a.expected.layout.size

/-- Verify positive lengths, containment, sorting, disjointness and merging. -/
def ordered (size next : Nat) : List Span → Bool
  | [] => true
  | s :: ss =>
    decide (next ≤ s.offset ∧ 0 < s.size ∧ s.offset + s.size ≤ size) &&
      ordered size (s.offset + s.size + 1) ss

/-- Membership in one half-open scalar range. -/
def contains (s : Span) (i : Nat) : Bool := decide (s.offset ≤ i ∧ i < s.offset + s.size)

/-- Check a released span map against every scalar position, excluding all padding. -/
def complete (a : Agreement) : Bool :=
  let l := a.expected.layout
  ordered l.size 0 a.spans &&
    (List.range l.size).all fun i =>
      (a.spans.any fun s => contains s i) == (l.fields.any fun f => contains f.bytes i)

/-- Setup bounds the full possible Value even on routes carrying header-only errors. -/
def setup (m : Mode) (a : Agreement) : Bool :=
  let l := a.expected.layout
  a.typeAdmitted && decide (0 < l.alignment) &&
    l.fields.all (fun f => decide (f.bytes.offset + f.bytes.size ≤ l.size)) &&
    match m with
    | .plain => true
    | _ => decide (extent m a ≤ 8192) && complete a

/-- The post-header bytes enter CRC in span order, with both forms of padding skipped. -/
def meaningful (m : Mode) (a : Agreement) (afterHeader : Bytes) : Bytes :=
  let gap := offset m a - header m
  a.spans.flatMap fun s => (afterHeader.drop (gap + s.offset)).take s.size

/-- Time of the actual acceptance event on the relevant clock. A failed read expires. -/
structure Deadline where
  now : Option Nat
  limit : Nat
  deriving Repr

/-- Monotonic operation bounds and wall-clock RPC TTL use their respective clocks. -/
def timely (d : Deadline) : Bool :=
  match d.now with
  | none => false
  | some t => isWithinDeadline t d.limit

/-- The acceptance event at the last allowed instant is on time. -/
theorem deadline_tie (limit : Nat) : timely ⟨some limit,limit⟩ = true :=
  deadline_tie_accepted limit

/-- Every strictly later event misses its deadline. -/
theorem deadline_missed (t d : Nat) (late : d < t) : timely ⟨some t,d⟩ = false := by
  simp [timely, isWithinDeadline, Nat.not_le.mpr late]

/-- Immutable evidence for one acquired frame. The bytes model the original storage.
Tenure, synchronization and physical containment come from the binding. -/
structure Frame where
  bytes : Bytes
  present : Bool
  encoding : BitVec 16
  base : Nat
  capacity : Nat
  live : Bool
  excludesWrites : Bool
  initialized : Bool
  writer : Option Identity
  deriving Repr

/-- Wire shape distinguishes three possible value routes and the three header-only rows. -/
inductive Shape where
  | plainValue | topicValue | requestValue | responseValue | failed | finalControl | advisoryControl
  deriving DecidableEq, Repr

/-- Only these four shape labels may ever yield a borrowed view. -/
def Shape.value : Shape → Bool
  | .plainValue | .topicValue | .requestValue | .responseValue => true
  | _ => false

/-- Inspect extent and response fields in the acquired bytes. The E=H case needs the tuple.
Full tuple, CRC and reserved-byte checks still follow selection. -/
def select (m : Mode) (a : Agreement) (f : Frame) : Option Shape :=
  let fits := f.bytes.length = extent m a
  match m with
  | .plain => if fits then some .plainValue else none
  | .ingress p _ _ _ =>
    if fits then some (if p.route = .topic then .topicValue else .requestValue) else none
  | .reply _ _ =>
    if f.bytes.length < 48 then none
    else if field f.bytes 29 1 = 0 ∧ field f.bytes 30 2 = 0 then
      if fits then some .responseValue else none
    else if f.bytes.length = 48 then
      match field f.bytes 29 1 with
      | 1 => some .failed
      | 2 => some .finalControl
      | 3 => some .advisoryControl
      | _ => none
    else none

/-- Check external source membership before TTL, encoding and preflight. -/
def sourceOK : Mode → Bool
  | .plain => true
  | .ingress _ b _ _ | .reply b _ => member b

/-- Outer extent and storage are checked even for header-only responses. -/
def outerOK (a : Agreement) (f : Frame) : Bool :=
  f.present && decide (f.encoding = a.encoding) && f.live && f.excludesWrites && f.initialized &&
    decide (0 < f.base ∧ f.base % a.expected.layout.alignment = 0 ∧ f.bytes.length ≤ f.capacity)

/-- Value preflight includes exact type, layout, ABI, optional hash, size and alignment. -/
def writerOK (m : Mode) (a : Agreement) (f : Frame) : Bool :=
  decide (f.bytes.length = extent m a ∧
    (f.base + offset m a) % a.expected.layout.alignment = 0 ∧ f.writer = some a.expected)

/-- Return protection success and the replay update, if applicable. Header-only
responses have no inner address and contribute no inner CRC bytes. -/
def protect (m : Mode) (a : Agreement) (f : Frame) (value : Bool) : Bool × Option Replay.Result :=
  match m with
  | .plain => (true, none)
  | .ingress p b state free =>
    let result := Replay.receive p state b (meaningful m a) f.bytes free
    (result.refusal.isNone, some result)
  | .reply b call =>
    let coverage := if value then meaningful m a else fun _ => []
    ((verify .response b coverage f.bytes).isNone && echoes call f.bytes, none)

/-- One admission result. The returned slot transition is retained even on replay refusals. -/
structure Report where
  accepted : Option Shape
  update : Option Replay.Result

/-- Admission in order. An unsuccessful preflight cannot consume a replay counter. -/
def assess (m : Mode) (a : Agreement) (d : Deadline) (f : Frame) : Report :=
  if setup m a && sourceOK m && timely d && outerOK a f then
    match select m a f with
    | none => ⟨none, none⟩
    | some shape =>
      if shape.value && !writerOK m a f then ⟨none, none⟩
      else
        let check := protect m a f shape.value
        ⟨if check.1 then some shape else none, check.2⟩
  else ⟨none, none⟩

/-- A read-only capability indexed by one original frame. Construction requires evidence
of a successful value verdict for that same frame, layout, deadline and receiver state. -/
structure View (m : Mode) (a : Agreement) (d : Deadline) (f : Frame) where
  shape : Shape
  admitted : (assess m a d f).accepted = some shape
  isValue : shape.value = true

/-- Borrow only after admission. Neither failed checks nor Control/Failed tuples can succeed. -/
def borrow (m : Mode) (a : Agreement) (d : Deadline) (f : Frame) : Option (View m a d f) :=
  match h : (assess m a d f).accepted with
  | none => none
  | some shape => if hv : shape.value then some ⟨shape,h,hv⟩ else none

/-- Every possible view, including a directly constructed one, has passed every gate. -/
theorem view_sound {m : Mode} {a : Agreement} {d : Deadline} {f : Frame} (v : View m a d f) :
    setup m a = true ∧ sourceOK m = true ∧ timely d = true ∧ outerOK a f = true ∧
    select m a f = some v.shape ∧ writerOK m a f = true ∧ (protect m a f true).1 = true := by
  have accepted := v.admitted
  have value := v.isValue
  unfold assess at accepted
  split at accepted
  · rename_i prelim
    simp only [Bool.and_eq_true] at prelim
    split at accepted
    · contradiction
    · rename_i s selected
      split at accepted
      · contradiction
      · rename_i writer
        simp at accepted
        obtain ⟨protection, rfl⟩ := accepted
        simp_all
  · contradiction

/-- The actual writer matches every field of the deployment agreement. The whole
borrowed range lies inside the acquired extent and its first byte is aligned. -/
theorem view_layout {m : Mode} {a : Agreement} {d : Deadline} {f : Frame} (v : View m a d f) :
    f.writer = some a.expected ∧ f.encoding = a.encoding ∧
    (f.base + offset m a) % a.expected.layout.alignment = 0 ∧
    offset m a + a.expected.layout.size = f.bytes.length ∧ f.bytes.length ≤ f.capacity ∧
    f.live = true ∧ f.excludesWrites = true ∧ f.initialized = true := by
  obtain ⟨_,_,_,outer,_,writer,_⟩ := view_sound v
  have writerFacts := of_decide_eq_true (show decide (_ ∧ _ ∧ _) = true from writer)
  simp [outerOK] at outer
  exact ⟨writerFacts.2.2, outer.1.1.1.1.2, writerFacts.2.1, writerFacts.1.symm,
    outer.2.2.2, outer.1.1.1.2, outer.1.1.2, outer.1.2⟩

/-- An actual protected native ingress view implies a successful numeric and CRC check
and an accepted replay decision on the exact header stamp. -/
theorem ingress_checked {p : Replay.Policy} {b : Binding} {state : Replay.State} {free : Bool}
    {a : Agreement} {d : Deadline} {f : Frame} (v : View (.ingress p b state free) a d f) :
    verify p.route.kind b (meaningful (.ingress p b state free) a) f.bytes = none ∧
    free = true ∧ (Replay.dispatch p state (stamp f.bytes)).refusal = none := by
  have h := (view_sound v).2.2.2.2.2.2
  simp only [protect, Option.isNone_iff_eq_none] at h
  exact (Replay.delivery_checked _ _ _ _ _ _ h).2

/-- Failed clock reads and expired events cannot yield a typed view. -/
theorem expired_refused (m : Mode) (a : Agreement) (d : Deadline) (f : Frame)
    (expired : timely d = false) : borrow m a d f = none := by
  cases h : borrow m a d f with
  | none => rfl
  | some v => exact absurd (view_sound v).2.2.1 (by simp [expired])

/-- Every inner byte index in a valid view is bounded by the actual carrying frame. -/
theorem view_index_bound {m : Mode} {a : Agreement} {d : Deadline} {f : Frame}
    (v : View m a d f) (i : Fin a.expected.layout.size) : offset m a + i.val < f.bytes.length := by
  rw [← (view_layout v).2.2.2.1]
  exact Nat.add_lt_add_left i.isLt _

/-- Read a meaningful octet of the original loan. Padding has no observable value. -/
def View.read {m : Mode} {a : Agreement} {d : Deadline} {f : Frame}
    (v : View m a d f) (i : Fin a.expected.layout.size) : Option Octet :=
  if a.expected.layout.fields.any (fun leaf => contains leaf.bytes i.val) then
    some (f.bytes.get ⟨offset m a + i.val, view_index_bound v i⟩)
  else none

/-- Every accepted reply value passed CRC, identity, echoed request and status checks. -/
theorem reply_checked {b : Binding} {call : Call} {a : Agreement} {d : Deadline} {f : Frame}
    (v : View (.reply b call) a d f) :
    verify .response b (meaningful (.reply b call) a) f.bytes = none ∧ echoes call f.bytes = true := by
  have h := (view_sound v).2.2.2.2.2.2
  simpa [protect] using h

private def padded (size alignment : Nat) : Agreement :=
  let fields : List Leaf := [⟨["flag"], "u8", ⟨0,1⟩⟩, ⟨["time"], "u64", ⟨8,8⟩⟩]
  ⟨⟨⟨"Sample", size, alignment, fields⟩, "le64", some 123⟩, 0xf0e2, [⟨0,1⟩, ⟨8,8⟩], true⟩

private def emptyType : Agreement := ⟨⟨⟨"Empty",0,1,[]⟩,"le64",none⟩,0xf0e2,[],true⟩
private def event : Deadline := ⟨some 30,30⟩
private def binding (n : Nat) : Binding := ⟨⟨"peer",1,1,1,0⟩, [], none, n, [n]⟩
private def topic : Mode :=
  .ingress {route := .topic, increasing := true, strict := false} (binding 0x75b13ae9) .init true
private def reply (status : UCode) : Mode :=
  .reply (binding 0xd3bf92a1) ⟨0x7bf89893, ⟨0x000102030405,0x0102030405060708090a⟩,status⟩

private def sample (a : Agreement) (bs : Bytes) : Frame :=
  ⟨bs,true,a.encoding,4096,bs.length,true,true,true,some a.expected⟩

-- SPEC-GAP [L03-GAP-06]: the cited WV25/WV26 examples actually use A=N=64
-- and spans (0,1),(8,8). Exercise those literal records separately from the prose.
private def wv01 : Bytes :=
  [0x75,0xb1,0x3a,0xe9,0x00,0x00,0x00,0x30,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x23,0x0f,0x60,0xb6,0x7f,0xe2,0xc9,0x65,
   0x11,0xa1,0xa2,0xa3,0xa4,0xa5,0xa6,0xa7,0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01]

private def wv02 : Bytes :=
  [0x75,0xb1,0x3a,0xe9,0x00,0x00,0x00,0x30,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x23,0x0f,0x60,0xb6,0x7f,0xe2,0xc9,0x65,
   0x11,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7,0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01]

private def wv09 : Bytes :=
  [0xd3,0xbf,0x92,0xa1,0x00,0x00,0x00,0x30,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x7b,0xf8,0x98,0x93,0x03,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x57,0x49,0xa2,0xb8,0xb6,0x17,0x8e,0x53]

private def wv10 : Bytes :=
  [0xd3,0xbf,0x92,0xa1,0x00,0x00,0x00,0x30,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x7b,0xf8,0x98,0x93,0x03,0x02,0x00,0x0a,
   0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x50,0xac,0x0b,0x31,0x7e,0xe1,0x4b,0xbb]

private def wv11 : Bytes :=
  [0xd3,0xbf,0x92,0xa1,0x00,0x00,0x00,0x30,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x7b,0xf8,0x98,0x93,0x03,0x01,0x00,0x03,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xf2,0x57,0xec,0x43,0x86,0xb9,0x5f,0x86]

private def wv25 : Bytes :=
  [0xd3,0xbf,0x92,0xa1,0x00,0x00,0x00,0x80,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x7b,0xf8,0x98,0x93,0x03,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xaa,0x31,0xbe,0xc9,0xa2,0xae,0xdf,0xe4,
   0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,
   0x11,0xa1,0xa2,0xa3,0xa4,0xa5,0xa6,0xa7,0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01,
   0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,
   0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,
   0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb,0xbb]

private def wv26 : Bytes :=
  [0xd3,0xbf,0x92,0xa1,0x00,0x00,0x00,0x80,0x00,0x01,0x02,0x03,0x04,0x05,0x01,0x02,
   0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x7b,0xf8,0x98,0x93,0x03,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xaa,0x31,0xbe,0xc9,0xa2,0xae,0xdf,0xe4,
   0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,0xa5,
   0x11,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7,0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01,
   0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,
   0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,
   0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc,0xcc]

private def expected := padded 16 8
private def good := sample expected wv01
private def shifted := {expected.expected.layout with typeID := "Different"}
private def shortHashCollision := {expected.expected with layout := shifted}

#guard (borrow topic expected event good).isSome
#guard (borrow topic expected event (sample expected wv02)).isSome
#guard ((borrow topic expected event good).bind fun v => v.read ⟨0, by decide⟩) == some 17
#guard ((borrow topic expected event good).bind fun v => v.read ⟨1, by decide⟩).isNone
#guard (borrow topic expected event {good with bytes := wv01.set 32 0}).isNone
#guard (borrow topic expected event {good with base := 4097}).isNone
#guard (borrow topic expected event {good with capacity := 47}).isNone
#guard (borrow topic expected event {good with excludesWrites := false}).isNone
#guard (borrow topic expected event {good with encoding := 0}).isNone
#guard (borrow topic expected event {good with writer := some shortHashCollision}).isNone
#guard (borrow topic expected event {good with writer := some {expected.expected with abi := "be64"}}).isNone
#guard (borrow topic expected event {good with writer := some {expected.expected with schemaHash := some 42}}).isNone
#guard (borrow topic expected ⟨some 31,30⟩ good).isNone
#guard (borrow topic expected ⟨none,30⟩ good).isNone
#guard (borrow .plain emptyType event (sample emptyType [])).isSome
#guard (borrow .plain emptyType event {(sample emptyType []) with present := false}).isNone
#guard (borrow (reply .ok) emptyType event (sample emptyType wv09)).isSome
#guard (borrow (reply .invalidArgument) emptyType event (sample emptyType wv11)).isNone
#guard (assess (reply .invalidArgument) emptyType event (sample emptyType wv11)).accepted == some .failed
#guard (assess (reply .aborted) emptyType event
  {(sample emptyType wv10) with writer := none}).accepted == some .finalControl
#guard (borrow (reply .aborted) emptyType event (sample emptyType wv10)).isNone
#guard (borrow (reply .ok) (padded 64 64) event (sample (padded 64 64) wv25)).isSome
#guard (borrow (reply .ok) (padded 64 64) event (sample (padded 64 64) wv26)).isSome
#guard !setup (reply .ok) (padded 8160 16)
#guard !setup topic {expected with spans := [⟨0,16⟩]}
#guard !ordered 8 0 [⟨0,1⟩, ⟨1,2⟩]

end UPProtocol.Wires.Native
