import UPProtocol.Spec.Transport.Metadata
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

/-- Inspect bounded hints only after all lengths, offsets and address checks. -/
def inspect (r : Limits) (base : Nat) (bs : Bytes) : Option Fields := do
  let h ← decode (bs.take 24)
  guard (fits h r base bs.length)
  let source := (bs.drop 24).take h.sourceHint
  let sink := (bs.drop (24 + h.sourceHint)).take h.sinkHint
  guard ((hintUri source).isSome && (sink.isEmpty || (hintUri sink).isSome))
  return h

/-- Sender round-trip diagnostic. The receive path keeps the body private until hand-back. -/
def checkEnvelope (r : Limits) (base : Nat) (bs : Bytes) : Option Parts :=
  (inspect r base bs).map (splitSample bs)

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

/-- The Rust safety profile requires fixed-size slots. -/
inductive Profile where
  /-- The neutral binding admits either sizing option. -/
  | neutral
  /-- ASIL B fixed-size transmit slots. -/
  | rust
  deriving DecidableEq

/-- Match the route limits and establish one offset across all address mappings. -/
def supported (h : Handle) (r : Limits) (base : Nat) (others : List Nat) (p : Profile) : Bool :=
  h.route.storage == .zeroCopy && r.alignment == h.route.alignment &&
    r.payload == h.route.maxBytes && r.metadata > 0 && setupMaps r base others &&
    (p != .rust || h.route.fixed)

/-- A prepared mapping and sizing choice accompany every acquisition and retained sample. -/
structure Setup where
  /-- Admitted transport route. -/
  handle : Handle
  /-- Pinned bounds. -/
  limits : Limits
  /-- Local mapping. -/
  base : Nat
  /-- Other mappings. -/
  others : List Nat
  /-- Selected profile. -/
  profile : Profile
  /-- Setup evidence. -/
  checked : supported handle limits base others profile

/-- Construct the fixed Rust branch only from supported settings. -/
def rustSetup (h : Handle) (r : Limits) (base : Nat) (others : List Nat) : Option Setup :=
  if ok : supported h r base others .rust then some ⟨h,r,base,others,.rust,ok⟩ else none

/-- One request fixes metadata, presence, length and the original granted geometry. -/
structure Acquisition (cfg : Setup) where
  /-- Original request, with absence distinct from present empty. -/
  request : Option Nat
  /-- Opaque metadata supplied by the Library. -/
  metadata : Bytes
  /-- Current slot. -/
  slot : ZeroCopy.Slot
  deriving DecidableEq

/-- Start with the physical grant, before writing any payload bytes. -/
def acquire (cfg : Setup) (m : Message) (request : Option Nat) (raw : Bytes) :
    Option (Acquisition cfg) := do
  let extent := cfg.handle.route.maxBytes
  guard (request.getD 0 ≤ extent && request.isSome == m.encoding.isSome)
  guard (!raw.isEmpty && raw.length ≤ cfg.limits.metadata)
  let sample : Sample := { message := { m with payload := none }, owned := some extent }
  return ⟨request,raw,{ requested := request.getD 0, extent, sample }⟩

/-- Apply only permitted edits while preserving acquisition facts. -/
def edit {cfg : Setup} (a : Acquisition cfg) (op : ZeroCopy.Edit) : Option (Acquisition cfg) := do
  let w ← ZeroCopy.editSlot cfg.handle a.slot op
  return { a with slot := w }

/-- Fixed sizing binds the final length, including empty and absent, to the request. -/
def agrees {cfg : Setup} (a : Acquisition cfg) : Bool :=
  a.request.isSome == a.slot.length.isSome && a.slot.requested == a.request.getD 0 &&
    (!cfg.handle.route.fixed || (a.slot.length == a.request && a.slot.surrendered.isEmpty))

/-- The binding uses the acquisition's metadata unchanged and never parses it. -/
def encode {cfg : Setup} (a : Acquisition cfg) : Option Bytes := do
  let w := a.slot
  let m := ZeroCopy.materialize w
  let r := cfg.limits
  let route := cfg.handle.route
  guard (agrees a && ZeroCopy.exactSize route w && route.accepts m)
  guard (ready route (ZeroCopy.physical w) .send)
  let p := partsOf m a.metadata
  let f := header p cfg.base r.alignment
  guard (widths f && fits f r cfg.base (f.offset + f.payload))
  guard (cfg.others.all fun b => b + f.offset + f.payload ≤ r.addressMax)
  return assemble p f

/-- Physical and retained losses are binding counts. Metadata failures are element counts. -/
inductive Cause where
  /-- Binding rejected the envelope. -/
  | envelope
  /-- One element refusal with the first failed check. -/
  | element (why : Metadata.Failure)
  /-- Retained sample discarded. -/
  | retainedLoss
  deriving DecidableEq

/-- Only the verified metadata and length cross into the Library. -/
def handBack (r : Route) (parse : Bytes → Option Metadata.Decoded) (t : Metadata.Transfer) :=
  Metadata.admission r parse t

/-- Consume a verified header privately and form the payload view only on acceptance. -/
private def deliver (cfg : Setup) (parse : Bytes → Option Metadata.Decoded)
    (bs : Bytes) (f : Fields) : Except Cause Message :=
  let raw := (bs.drop (24 + f.sourceHint + f.sinkHint)).take f.metadata
  let decision := handBack cfg.handle.route parse ⟨raw,f.payload⟩
  (Metadata.view decision (fun _ => (bs.drop f.offset).take f.payload)).mapError Cause.element

/-- Whole-sample custody and charged pending returns on one receiving route. -/
structure Receiver (cfg : Setup) where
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
def discard {cfg : Setup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  let (route,bs) ← s.retained.lookup id
  return { s with retained := s.retained.filter (·.1 != id)
                  pending := (id,bs) :: s.pending, counts := (route,.retainedLoss) :: s.counts }

/-- Release a delivered sample without counting a discard. -/
def release {cfg : Setup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  let bs ← s.held.lookup id
  return { s with held := s.held.filter (·.1 != id), pending := (id,bs) :: s.pending }

/-- Complete physical return once. -/
def complete {cfg : Setup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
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
def pull (cfg : Setup) (owners : Nat) (parse : Bytes → Option Metadata.Decoded)
    (noCurrentMatch : Bool) (s : Receiver cfg) : Nat → Result × Receiver cfg
  | 0 => (.workLimit,s)
  | n + 1 =>
    match s.queue with
    | [] => (.empty,s)
    | bs :: tail =>
      if s.pending.length + s.retained.length + s.held.length ≥ owners then (.ownerLimit,s)
      else
        let a : Receiver cfg := { s with queue := tail, next := s.next + 1 }
        let keep : Receiver cfg :=
          { a with retained := (s.next,cfg.handle.route.number,bs) :: s.retained }
        let verdict : Except Cause (Option Message) := do
          let some f := inspect cfg.limits cfg.base bs | throw .envelope
          if noCurrentMatch && hintUri ((bs.drop 24).take f.sourceHint) !=
              some cfg.handle.route.source then return none
          return some (← deliver cfg parse bs f)
        match verdict with
        | .ok (some m) => (.frame s.next m, { a with held := (s.next,bs) :: s.held })
        | .ok none => pull cfg owners parse noCurrentMatch keep n
        | .error c =>
          let b : Receiver cfg :=
            { a with pending := (s.next,bs) :: s.pending
                     counts := (cfg.handle.route.number,c) :: s.counts }
          pull cfg owners parse noCurrentMatch b n

/-- Recheck a retained sample for a later receive, keeping its original charge. -/
def revisit (cfg : Setup) (parse : Bytes → Option Metadata.Decoded)
    (s : Receiver cfg) (id : Nat) : Option (Result × Receiver cfg) := do
  let (route,bs) ← s.retained.lookup id
  guard (route == cfg.handle.route.number)
  let f ← inspect cfg.limits cfg.base bs
  let a : Receiver cfg := { s with retained := s.retained.filter (·.1 != id) }
  match deliver cfg parse bs f with
  | .ok m => return (.frame id m, { a with held := (id,bs) :: a.held })
  | .error why =>
    return (.empty,{ a with pending := (id,bs) :: a.pending, counts := (route,why) :: a.counts })

end UPProtocol.Transport.LoLa
