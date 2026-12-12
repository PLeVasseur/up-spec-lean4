import UPProtocol.Spec.Transport.ZeroCopy

/-!
# LoLa version 2 sample bytes and whole-sample return

## Main definitions

`checkEnvelope`, `encode`, `handBack`, `pull`, `revisit`, `discard`, `complete`.

## Main theorems

See `UPProtocol.Thm.Transport.LoLa` for proofs of the following results.
`round_trip`, `emitted_parts`, `envelope_round_trip`, `discard_once`.

## up-spec References

* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `dsn~up-transport-lola-hint-use~1`
  * `dsn~up-transport-lola-retained-discard-counted-at-most-once~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc`
  * `req~ssr-binding-lola-envelope-checks~1`
  * `req~ssr-binding-lola-pull-refused-sample-one-work-unit~1`
-/

namespace UPProtocol.Transport.LoLa

/-- Lengths are natural numbers until field widths have been checked. -/
structure Fields where
  /-- Metadata byte count. -/
  metadata : Nat
  /-- Logical payload byte count. -/
  payload : Nat
  /-- Payload offset from sample start. -/
  offset : Nat
  /-- Source hint byte count. -/
  sourceHint : Nat
  /-- Sink hint byte count. -/
  sinkHint : Nat
  deriving DecidableEq

/-- Little-endian low halfword, used for each hint length. -/
def half (n : Nat) : List UInt8 := [UInt8.ofNat n, UInt8.ofNat (n / 256)]

/-- Little-endian 32-bit metadata length, payload length or payload offset. -/
def word (n : Nat) : List UInt8 := half n ++ half (n / 65536)

/-- Fixed positions for the identifier, version, reserved bytes and five lengths
    or offsets. Use encode to check representability before emitting this layout. -/
def layout (h : Fields) : List UInt8 :=
  [0x55, 0x4C, 0x4F, 0x4C, 0x02, 0, 0, 0] ++
  word h.metadata ++ word h.payload ++ word h.offset ++ half h.sourceHint ++ half h.sinkHint

/-- Reject out-of-range fields before any narrowing to bytes. -/
def widths (h : Fields) : Bool :=
  decide (h.metadata < 2^32 ∧ h.payload < 2^32 ∧ h.offset < 2^32 ∧
          h.sourceHint < 2^16 ∧ h.sinkHint < 2^16)

/-- Little-endian reconstruction of a two-byte field. -/
def readHalf (a b : UInt8) : Nat := a.toNat + 256 * b.toNat

/-- Read only an exact 24-byte header with the specified constant prefix. -/
def decode : List UInt8 → Option Fields
  | [0x55, 0x4C, 0x4F, 0x4C, 2, 0, 0, 0, a,b,c,d, e,f,g,h, i,j,k,l, m,n, p,q] =>
    some ⟨readHalf a b + 65536 * readHalf c d, readHalf e f + 65536 * readHalf g h,
      readHalf i j + 65536 * readHalf k l, readHalf m n, readHalf p q⟩
  | _ => none

/-- Binding-owned numerical limits, including the target's maximum address. -/
structure Limits where
  /-- Maximum metadata bytes. -/
  metadata : Nat
  /-- Maximum payload bytes. -/
  payload : Nat
  /-- Required alignment at each mapping. -/
  alignment : Nat
  /-- Target address ceiling. -/
  addressMax : Nat := 2^64 - 1
  deriving DecidableEq

/-- All configured mappings must have one congruent payload offset. -/
def setupMaps (r : Limits) (base : Nat) (receivers : List Nat) : Bool :=
  alignmentOk r.alignment && receivers.all (fun b => b % r.alignment == base % r.alignment)

/-- No length or pointer from the header becomes a bound until checked against real storage. -/
def fits (h : Fields) (r : Limits) (base size : Nat) : Bool :=
  decide (0 < h.metadata ∧ 0 < h.sourceHint ∧ h.metadata ≤ r.metadata ∧
    h.payload ≤ r.payload ∧ 24 + h.sourceHint + h.sinkHint + h.metadata ≤ h.offset ∧
    h.offset + h.payload ≤ size ∧ base + size ≤ r.addressMax ∧
    r.alignment > 0 ∧ (base + h.offset) % r.alignment = 0)

/-- Bounded slices passed to the next layer. Hints provide syntax, never admission. -/
structure Parts where
  /-- Scheme-less UTF-8 source hint. -/
  source : Bytes
  /-- Optional scheme-less sink hint. -/
  sink : Bytes
  /-- Opaque metadata for the Library. -/
  metadata : Bytes
  /-- Exact payload extent. -/
  payload : Bytes
  deriving DecidableEq

/-- Slice after geometry checks and ignore padding and trailing bytes. -/
def splitSample (bs : Bytes) (h : Fields) : Parts :=
  let body := bs.drop 24
  let afterSource := body.drop h.sourceHint
  { source := body.take h.sourceHint
    sink := afterSource.take h.sinkHint
    metadata := (afterSource.drop h.sinkHint).take h.metadata
    payload := (bs.drop h.offset).take h.payload }

/-- Physical checks precede both URI parsers. Only this receiver's base is consulted. -/
def checkEnvelope (r : Limits) (base : Nat) (bs : Bytes) : Option Parts := do
  let h ← decode (bs.take 24)
  guard (fits h r base bs.length)
  let parts := splitSample bs h
  guard ((hintUri parts.source).isSome && (parts.sink.isEmpty || (hintUri parts.sink).isSome))
  return parts

-- SPEC-GAP [A02-U03]: the neutral restriction alone is silent when hints are unused.
/-- The neutral hint-use implication, separate from the positive safety gate. -/
def hintRestriction (used : Bool) (r : Limits) (base : Nat) (bs : Bytes) : Bool :=
  !used || (checkEnvelope r base bs).isSome

/-- Build the canonical routing hints from the actual metadata addresses. -/
def partsOf (m : Message) (metadata : Bytes) : Parts :=
  { source := m.source.render.toUTF8.data.toList
    sink := (m.sink.map Uri.render).getD "" |>.toUTF8.data.toList
    metadata, payload := m.bytes }

/-- Position the first payload byte at the next aligned address in all mappings. -/
def header (p : Parts) (base alignment : Nat) : Fields :=
  let start := 24 + p.source.length + p.sink.length + p.metadata.length
  let gap := (alignment - (base + start) % alignment) % alignment
  ⟨p.metadata.length,p.payload.length,start + gap,p.source.length,p.sink.length⟩

/-- Complete sample with zero-filled padding and no optional tail. -/
def assemble (p : Parts) (h : Fields) : Bytes :=
  let pre := layout h ++ p.source ++ p.sink ++ p.metadata
  pre ++ List.replicate (h.offset - pre.length) 0 ++ p.payload

-- SPEC-GAP [A02-U04]: request bytes alone cannot signal presence. Use an explicit bit.
/-- Writer uses the final slot and a binding-specific intent, never parses metadata. -/
def encode (r : Limits) (base : Nat) (others : List Nat) (h : Handle)
    (w : ZeroCopy.Slot) (present : Bool) (serialize : Message → Bytes) : Option Bytes := do
  let m := ZeroCopy.materialize w
  guard (setupMaps r base others && r.alignment == h.route.alignment)
  guard (ZeroCopy.exactSize h.route w && h.route.accepts m && present == w.length.isSome)
  guard (ready h.route { w.sample with message := m } .send)
  let p := partsOf m (serialize { m with payload := none })
  let f := header p base r.alignment
  guard (widths f && fits f r base (f.offset + f.payload))
  guard (others.all fun b => b + f.offset + f.payload ≤ r.addressMax)
  return assemble p f

/-- Who counted the first rejection, and why. -/
inductive Cause where
  /-- Binding rejected the envelope. -/
  | envelope
  /-- Metadata decoder failed. -/
  | decode
  /-- Required fields missing or invalid. -/
  | required
  /-- Payload extent disagrees with metadata. -/
  | presence
  /-- Library route or metadata mismatch. -/
  | filter
  /-- Retained sample discarded. -/
  | retainedLoss
  deriving DecidableEq

/-- Library hand-back follows decoding, required fields, extent agreement, then filters. -/
def handBack (r : Route) (parse : Bytes → Option Message) (p : Parts) :
    Except Cause Message := do
  let some m := parse p.metadata | throw .decode
  if !m.id.valid || !m.source.valid || m.kind == .unspecified then throw .required
  if m.encoding.isNone && !p.payload.isEmpty then throw .presence
  let frame := { m with payload := m.encoding.map fun _ => p.payload }
  if !r.accepts frame then throw .filter
  return frame

/-- Whole-sample custody and charged pending returns on one receiving route. -/
structure Receiver where
  /-- Complete samples waiting for acquisition. -/
  queue : List Bytes
  /-- Charges waiting for middleware return. -/
  pending : List (Nat × Bytes) := []
  /-- Samples retained by hint. -/
  retained : List (Nat × (Nat × Bytes)) := []
  /-- Samples held after delivery. -/
  held : List (Nat × Bytes) := []
  /-- Route and first refusal or loss per sample. -/
  counts : List (Nat × Cause) := []
  /-- Next acquisition identity. -/
  next : Nat := 0
  deriving DecidableEq

/-- Discard a retained sample exactly once, on the retaining route. -/
def discard (s : Receiver) (id : Nat) : Option Receiver := do
  let (route,bs) ← s.retained.lookup id
  return { s with retained := s.retained.filter (·.1 != id)
                  pending := (id,bs) :: s.pending, counts := (route,.retainedLoss) :: s.counts }

/-- Release a delivered sample without counting a discard. -/
def release (s : Receiver) (id : Nat) : Option Receiver := do
  let bs ← s.held.lookup id
  return { s with held := s.held.filter (·.1 != id), pending := (id,bs) :: s.pending }

/-- Complete physical return once. -/
def complete (s : Receiver) (id : Nat) : Option Receiver := do
  guard ((s.pending.lookup id).isSome)
  return { s with pending := s.pending.filter (·.1 != id) }

/-- Disjoint pull outcomes, including exhaustion of work and owner capacity. -/
inductive Result where
  /-- No queued sample. -/
  | empty
  /-- Invocation exhausted its work units. -/
  | workLimit
  /-- No owner charge available. -/
  | ownerLimit
  /-- Delivered handle and value. -/
  | frame (id : Nat) (value : Message)
  deriving DecidableEq

/-- A successful acquisition charges the whole sample until release. -/
def pull (h : Handle) (r : Limits) (base owners : Nat) (parse : Bytes → Option Message)
    (retainOther : Bool) (s : Receiver) : Nat → Result × Receiver
  | 0 => (.workLimit,s)
  | n + 1 =>
    match s.queue with
    | [] => (.empty,s)
    | bs :: tail =>
      if s.pending.length + s.retained.length + s.held.length ≥ owners then (.ownerLimit,s)
      else
        let a := { s with queue := tail, next := s.next + 1 }
        let keep := { a with retained := (s.next,h.route.number,bs) :: s.retained }
        let verdict : Except Cause (Option Message) := do
          let some p := checkEnvelope r base bs | throw .envelope
          if retainOther && hintUri p.source != some h.route.source then return none
          return some (← handBack h.route parse p)
        match verdict with
        | .ok (some m) => (.frame s.next m, { a with held := (s.next,bs) :: s.held })
        | .ok none => pull h r base owners parse retainOther keep n
        | .error c =>
          let b := { a with pending := (s.next,bs) :: s.pending
                            counts := (h.route.number,c) :: s.counts }
          pull h r base owners parse retainOther b n

/-- Recheck a retained sample for a later receive, keeping its original charge. -/
def revisit (h : Handle) (r : Limits) (base : Nat) (parse : Bytes → Option Message)
    (s : Receiver) (id : Nat) : Option (Result × Receiver) := do
  let (route,bs) ← s.retained.lookup id
  guard (route == h.route.number)
  let p ← checkEnvelope r base bs
  let a := { s with retained := s.retained.filter (·.1 != id) }
  match handBack h.route parse p with
  | .ok m => return (.frame id m, { a with held := (id,bs) :: a.held })
  | .error why =>
    return (.empty,{ a with pending := (id,bs) :: a.pending, counts := (route,why) :: a.counts })

end UPProtocol.Transport.LoLa
