import UPProtocol.Spec.Transport.ZeroCopy

/-!
# LoLa version 2 neutral sample bytes and envelope encoding

## Main definitions

`Fields`, `layout`, `decode`, `Limits`, `setupMaps`, `fits`, `Parts`, `splitSample`,
`inspect`, `checkEnvelope`, `fitsChecked`, `inspectChecked`, `checkEnvelopeChecked`, `partsOf`,
`header`, `assemble`, `Setup`, `Acquisition`, `acquire`, `edit`, `agrees`, `encode`.

## Main theorems

See `UPProtocol.Thm.Transport.LoLa` for proofs of the following results.
`round_trip`, `emitted_parts`, `envelope_round_trip`, `intent_required`.

## up-spec References

* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
  * `dsn~up-transport-lola-payload-aligned~1`
* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `def~up-transport-lola-receive-envelope~1`
  * `dsn~up-transport-lola-hint-use~1`
  * `dsn~up-transport-lola-source-hint-content~1`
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

/-- Binding-owned numerical limits, including the target's maximum address and whether the
receiving contract requires nonzero metadata (`def~up-transport-lola-receive-envelope~1`). -/
structure Limits where
  /-- Maximum metadata bytes. -/
  metadata : Nat
  /-- Maximum payload bytes. -/
  payload : Nat
  /-- Required alignment at each mapping. -/
  alignment : Nat
  /-- Target address ceiling. -/
  addressMax : Nat := 2^64 - 1
  /-- Whether nonzero metadata (`metadata_length > 0`) is required by the receiving policy. -/
  metadataRequired : Bool := true
  deriving DecidableEq

/-- All configured mappings must have one congruent payload offset. -/
def setupMaps (r : Limits) (base : Nat) (receivers : List Nat) : Bool :=
  0 < base && alignmentOk r.alignment &&
    receivers.all (fun b => 0 < b && b % r.alignment == base % r.alignment)

/-- No length or pointer from the header becomes a bound until checked against real storage. -/
def fits (h : Fields) (r : Limits) (base size : Nat) : Bool :=
  decide ((r.metadataRequired = true → 0 < h.metadata) ∧ 0 < h.sourceHint ∧
    h.metadata ≤ r.metadata ∧ h.payload ≤ r.payload ∧
    24 + h.sourceHint + h.sinkHint + h.metadata ≤ h.offset ∧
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

/-- Checked geometry over the held `fits`. The checked fit also requires a non-null mapping base,
a power-of-two alignment (`alignmentOk`, as `setupMaps` requires), and a representable payload start
address (`base + h.offset ≤ r.addressMax`, even for zero-length payloads, matching `strideOK`); a
divisibility test alone admits the null base `0` and any positive alignment
(`dsn~up-transport-lola-payload-aligned~1`). The address ceiling is inclusive: a mapping may end at
`r.addressMax + 1` (exclusive end), so its last byte may sit at `r.addressMax`. -/
def fitsChecked (h : Fields) (r : Limits) (base size : Nat) : Bool :=
  decide (0 < base) && alignmentOk r.alignment &&
    fits h { r with addressMax := r.addressMax + 1 } base size &&
    decide (base + h.offset ≤ r.addressMax)

/-- Checked inspection over the held `inspect`: the `fitsChecked` geometry (including representable
zero-payload start address `base + h.offset ≤ r.addressMax`), then a source hint that parses as a
concrete address (`Uri.concrete`). A frame's source never carries a wildcard field
(`dsn~up-transport-lola-source-hint-content~1`), so an all-wildcard source hint is refused.
The optional sink hint keeps its syntax-only check. -/
def inspectChecked (r : Limits) (base : Nat) (bs : Bytes) : Option Fields := do
  guard (decide (0 < base) && alignmentOk r.alignment)
  let h ← inspect { r with addressMax := r.addressMax + 1 } base bs
  guard (base + h.offset ≤ r.addressMax)
  guard ((hintUri ((bs.drop 24).take h.sourceHint)).any Uri.concrete)
  return h

/-- Sender round-trip diagnostic over `inspectChecked`. -/
def checkEnvelopeChecked (r : Limits) (base : Nat) (bs : Bytes) : Option Parts :=
  (inspectChecked r base bs).map (splitSample bs)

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

/-- Match the route limits and establish one offset across all address mappings. -/
def supported (h : Handle) (r : Limits) (base : Nat) (others : List Nat) : Bool :=
  h.route.storage == .zeroCopy && r.alignment == h.route.alignment &&
    r.payload == h.route.maxBytes && (!r.metadataRequired || r.metadata > 0) &&
    setupMaps r base others

/-- A prepared neutral mapping accompanies every acquisition. -/
structure Setup where
  /-- Admitted transport route. -/
  handle : Handle
  /-- Pinned bounds. -/
  limits : Limits
  /-- Local mapping. -/
  base : Nat
  /-- Other mappings. -/
  others : List Nat
  /-- Setup evidence. -/
  checked : supported handle limits base others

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
  guard ((!cfg.limits.metadataRequired || !raw.isEmpty) && raw.length ≤ cfg.limits.metadata)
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
  guard (widths f && fitsChecked f r cfg.base (f.offset + f.payload))
  guard (cfg.others.all fun b =>
    b + f.offset + f.payload ≤ r.addressMax + 1 && b + f.offset ≤ r.addressMax)
  return assemble p f

end UPProtocol.Transport.LoLa
