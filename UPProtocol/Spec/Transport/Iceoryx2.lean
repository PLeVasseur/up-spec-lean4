import UPProtocol.Spec.Transport.Routes

/-!
# iceoryx2 neutral native header and ordered layout checks

## Main definitions

`Endian`, `Layout`, `Limits`, `Limits.coherent`, `Limits.withAddressMax`, `Limits.validated`,
`header`, `checkLayout`, `check`, `checkedLayout`, `checkedCheck`, `extract`, `write`,
`checkedWrite`.

## Main theorems

See `UPProtocol.Thm.Transport.Iceoryx2` for proofs of the following results.
`header_size`, `checked_end`, `version_first`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
  * `def~up-transport-iceoryx2-receive-envelope~2`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Configured processor byte order, shared by participants in a deployment. -/
inductive Endian where
  /-- Least significant byte first. -/
  | littleEndian
  /-- Most significant byte first. -/
  | bigEndian
  deriving DecidableEq

/-- Exactly the four numerical fields of the native header. -/
structure Layout where
  /-- Metadata bytes. -/
  metadata : UInt64
  /-- Payload offset relative to the byte region. -/
  offset : UInt64
  /-- Logical payload bytes. -/
  payload : UInt64
  /-- Alignment stated by the writer. -/
  alignment : UInt64
  deriving DecidableEq

/-- Encode one native 64-bit word. -/
def word (order : Endian) (x : UInt64) : Bytes :=
  let bs := little 8 x.toNat
  if order == .littleEndian then bs else bs.reverse

/-- Version and seven reserved bytes precede four native-order unsigned words. -/
def header (order : Endian) (h : Layout) : Bytes :=
  List.replicate 8 0 ++ word order h.metadata ++ word order h.offset ++
    word order h.payload ++ word order h.alignment

/-- Read a word from an already bounded header. -/
def field (order : Endian) (bs : Bytes) (offset : Nat) : UInt64 :=
  let part := (bs.drop offset).take 8
  let digits := if order == .littleEndian then part.reverse else part
  digits.foldl (fun acc b => acc * 256 + b.toUInt64) 0

/-- Decode after checking size. Reserved fields are checked separately in order. -/
def layout (order : Endian) (bs : Bytes) : Layout :=
  ⟨field order bs 8, field order bs 16, field order bs 24, field order bs 32⟩

/-- Limits belong to the receiver and are independent of the claimed frame size. Neutral
policies separate the target unsigned address ceiling, the single-object byte-offset ceiling,
the implementation alignment ceiling, any enclosing byte-region ceiling, and nonzero-metadata
enforcement (`def~up-transport-iceoryx2-receive-envelope~2`). The single-object and alignment
ceilings stay independent fields, but their defaults follow `addressMax`, so narrowing the
target width alone cannot leave a wider object ceiling behind. `Limits.coherent` states the
sealed width caps for values that set the ceilings explicitly. -/
structure Limits where
  /-- Maximum metadata length. -/
  metadata : Nat
  /-- Maximum payload length. -/
  payload : Nat
  /-- Required route alignment in bytes. -/
  alignment : Nat
  /-- Largest addressable target unsigned size (`2^W - 1` on a `W`-bit target). -/
  addressMax : Nat := 2^64 - 1
  /-- Whether the target's pointer arithmetic uses signed displacements. A target lifts the
  `2^(W - 1) - 1` single-object cap only by declaring `false` here. -/
  signedDisplacements : Bool := true
  /-- Maximum single-object byte offset and extent within the byte region
  (at most `2^(W - 1) - 1` where pointer arithmetic uses signed displacements). The default is
  that cap for `addressMax`, or `addressMax` itself under declared unsigned displacements. -/
  objectMax : Nat := if signedDisplacements then addressMax / 2 else addressMax
  /-- Maximum payload alignment supported by the receiving implementation
  (at most `2^(W - 1)` on a `W`-bit target). The default is that cap for `addressMax`. -/
  alignmentMax : Nat := (addressMax + 1) / 2
  /-- Native processor order. -/
  order : Endian := .littleEndian
  /-- Optional enclosing byte-region ceiling (`none` allows arbitrarily long aligned gaps). -/
  enclosingMax : Option Nat := none
  /-- Whether the route's contract requires nonzero metadata (`m > 0`). -/
  metadataRequired : Bool := false
  deriving DecidableEq

/-- Width coherence of the receive envelope's addressable-fields condition
(`def~up-transport-iceoryx2-receive-envelope~2`): the single-object ceiling never exceeds the
address ceiling and stays within `addressMax / 2` (`2^(W - 1) - 1`) unless the target declares
unsigned displacements, and the alignment ceiling stays within `(addressMax + 1) / 2`
(`2^(W - 1)`). Narrower declared ceilings remain coherent. -/
def Limits.coherent (r : Limits) : Bool :=
  decide (r.objectMax ≤ (if r.signedDisplacements then r.addressMax / 2 else r.addressMax) ∧
    r.alignmentMax ≤ (r.addressMax + 1) / 2)

/-- Rebuild limits for target width `addressMax`, recomputing the dependent single-object and
alignment ceilings from it. A plain structure update (`{ r with addressMax := w }`) keeps the
old ceilings, so narrowing the width that way can leave the signed `2^(W - 1) - 1` cap behind
(`def~up-transport-iceoryx2-receive-envelope~2`). This constructor cannot. -/
def Limits.withAddressMax (r : Limits) (addressMax : Nat) : Limits :=
  { metadata := r.metadata, payload := r.payload, alignment := r.alignment, addressMax
    signedDisplacements := r.signedDisplacements, order := r.order
    enclosingMax := r.enclosingMax, metadataRequired := r.metadataRequired }

/-- Admit a receive envelope only when its ceilings are coherent with its width. -/
def Limits.validated (r : Limits) : Option Limits :=
  if r.coherent then some r else none

/-- An aligned user header is separate from the byte region. -/
structure Frame where
  /-- Mapped address of the user header. -/
  headerBase : Nat
  /-- Raw user header including reserved bytes. -/
  headerBytes : Bytes
  /-- Mapped start of the byte region. -/
  base : Nat
  /-- Metadata, gap, payload and optional tail. -/
  region : Bytes
  deriving DecidableEq

/-- The first failure determines the refusal, including a malformed header extent. -/
inductive Failure where
  /-- Invalid header storage. -/
  | header
  /-- Check 1, bad version. -/
  | version
  /-- Check 2, reserved bits set. -/
  | reserved
  /-- Check 3, target width exceeded. -/
  | width
  /-- Check 4, invalid or insufficient alignment. -/
  | alignment
  /-- Check 5, payload overlaps metadata. -/
  | overlap
  /-- Check 6, invalid extent or overflow. -/
  | extent
  /-- Check 7, misaligned payload address. -/
  | mappedAddress
  deriving DecidableEq

/-- Mathematical addition guards target-size, single-object offset/extent, implementation
alignment, explicit enclosing ceiling, optional nonzero metadata policy, and actual extent
before any slicing. -/
def bounded (r : Limits) (base size : Nat) (h : Layout) : Bool :=
  let last := h.offset.toNat + h.payload.toNat
  decide (h.metadata.toNat ≤ r.metadata ∧
    (!r.metadataRequired || 0 < h.metadata.toNat) ∧
    h.payload.toNat ≤ r.payload ∧
    h.metadata.toNat ≤ r.objectMax ∧
    h.offset.toNat ≤ r.objectMax ∧
    h.payload.toNat ≤ r.objectMax ∧
    last ≤ r.objectMax ∧
    h.alignment.toNat ≤ r.alignmentMax ∧
    last < 2^64 ∧
    r.enclosingMax.all (size ≤ ·) ∧
    last ≤ r.addressMax ∧
    last ≤ size ∧
    base + last ≤ r.addressMax)

/-- Checks three through seven, independent of any padding contents. -/
def checkLayout (r : Limits) (base size : Nat) (h : Layout) : Option Failure :=
  let m := h.metadata.toNat
  let o := h.offset.toNat
  let n := h.payload.toNat
  let a := h.alignment.toNat
  if [h.metadata,h.offset,h.payload,h.alignment].any (·.toNat > r.addressMax) ||
      m > r.objectMax || o > r.objectMax || n > r.objectMax || o + n > r.objectMax ||
      a > r.alignmentMax then
    some .width
  else if !alignmentOk a || a < r.alignment then some .alignment
  else if h.offset < h.metadata then some .overlap
  else if !bounded r base size h then some .extent
  else if base + o == 0 || (base + o) % a != 0 then
    some .mappedAddress
  else none

/-- Seven checks run in order. The gap need not be minimal on receive. -/
def check (r : Limits) (f : Frame) : Option Failure :=
  let bs := f.headerBytes
  if bs.length != 40 || f.headerBase % 8 != 0 || f.headerBase + 39 > r.addressMax then
    some .header
  else if bs.head? != some 0 then some .version
  else if (bs.drop 1 |>.take 7).any (· != 0) then some .reserved
  else checkLayout r f.base f.region.length (layout r.order bs)

/-- Coherence-checked layout entry: incoherent limits (a width narrowed by structure update,
or a declared ceiling above the width's signed cap) are a target-width refusal before any
field is judged. Otherwise exactly `checkLayout`. -/
def checkedLayout (r : Limits) (base size : Nat) (h : Layout) : Option Failure :=
  if !r.coherent then some .width else checkLayout r base size h

/-- Coherence-checked frame entry: `.width` on incoherent limits, otherwise exactly `check`. -/
def checkedCheck (r : Limits) (f : Frame) : Option Failure :=
  if !r.coherent then some .width else check r f

/-- Neutral physical extraction returns the metadata bytes and declared payload length. Limits
whose ceilings are incoherent with their width are refused with `.width` before any check, so
a structure-updated width cannot widen the signed single-object cap. -/
def extract (r : Limits) (f : Frame) : Except Failure (Bytes × Nat) :=
  match checkedCheck r f with
  | some reason => .error reason
  | none =>
    let h := layout r.order f.headerBytes
    .ok (f.region.take h.metadata.toNat, h.payload.toNat)

/-- Writer chooses a short gap, emits zero padding and checks width before narrowing. -/
def write (r : Limits) (headerBase base : Nat) (metadata payload : Bytes)
    (tail := 0) : Option Frame := do
  let a := r.alignment
  guard (alignmentOk a && a < 2^64 && headerBase % 8 == 0 && headerBase + 39 ≤ r.addressMax)
  let gap := (a - (base + metadata.length) % a) % a
  let offset := metadata.length + gap
  guard (offset < 2^64 && payload.length < 2^64 && gap < a)
  let h : Layout := ⟨UInt64.ofNat metadata.length, UInt64.ofNat offset,
    UInt64.ofNat payload.length, UInt64.ofNat a⟩
  guard ((checkLayout r base (offset + payload.length + tail) h).isNone)
  return { headerBase, headerBytes := header r.order h, base
           region := metadata ++ List.replicate gap 0 ++ payload ++ List.replicate tail 0 }

/-- Coherence-checked writer: no frame under incoherent limits, otherwise exactly `write`. -/
def checkedWrite (r : Limits) (headerBase base : Nat) (metadata payload : Bytes)
    (tail := 0) : Option Frame :=
  if r.coherent then write r headerBase base metadata payload tail else none

end UPProtocol.Transport.Iceoryx2
