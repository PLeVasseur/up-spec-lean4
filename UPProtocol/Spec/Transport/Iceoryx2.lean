import UPProtocol.Spec.Transport.Metadata

/-!
# iceoryx2 native header and ordered frame checks

## Main definitions

`Layout`, `header`, `checkLayout`, `check`, `physical`, `library`, `write`.

## Main theorems

See `UPProtocol.Thm.Transport.Iceoryx2` for proofs of the following results.
`header_size`, `checked_end`, `version_first`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-frame-checks~1`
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

/-- Limits belong to the receiver and are independent of the claimed frame size. -/
structure Limits where
  /-- Maximum metadata length. -/
  metadata : Nat
  /-- Maximum payload length. -/
  payload : Nat
  /-- Required route alignment in bytes. -/
  alignment : Nat
  /-- Largest addressable target size. -/
  addressMax : Nat := 2^64 - 1
  /-- Native processor order. -/
  order : Endian := .littleEndian
  deriving DecidableEq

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

/-- Mathematical addition guards both target-size and actual extent before any slicing. -/
def bounded (r : Limits) (base size : Nat) (h : Layout) : Bool :=
  let last := h.offset.toNat + h.payload.toNat
  decide (h.metadata.toNat ≤ r.metadata ∧ h.payload.toNat ≤ r.payload ∧
    last < 2^64 ∧ size ≤ r.metadata + r.payload + r.alignment - 1 ∧ last ≤ r.addressMax ∧
    last ≤ size ∧ base + last ≤ r.addressMax)

/-- Checks three through seven, independent of any padding contents. -/
def checkLayout (r : Limits) (base size : Nat) (h : Layout) : Option Failure :=
  let a := h.alignment.toNat
  if [h.metadata,h.offset,h.payload,h.alignment].any (·.toNat > r.addressMax) then some .width
  else if !alignmentOk a || a < r.alignment then some .alignment
  else if h.offset < h.metadata then some .overlap
  else if !bounded r base size h then some .extent
  else if base + h.offset.toNat == 0 || (base + h.offset.toNat) % a != 0 then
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

/-- Physical admission exports only metadata and a length. -/
def physical (r : Limits) (f : Frame) : Except Failure Metadata.Transfer :=
  match check r f with
  | some reason => .error reason
  | none =>
    let h := layout r.order f.headerBytes
    .ok ⟨f.region.take h.metadata.toNat,h.payload.toNat⟩

/-- The Library returns the first cause or admitted facts without seeing the payload. -/
def library (h : Handle) (decode : Bytes → Option Metadata.Decoded) (t : Metadata.Transfer) :=
  Metadata.admission h.route decode t

/-- Exactly one actor owns the first refusal. -/
inductive Refusal where
  /-- Binding's physical check. -/
  | binding (why : Failure)
  /-- Element's metadata check. -/
  | element (why : Metadata.Failure)
  deriving DecidableEq

/-- The same checked frame supplies both transfer facts and the later bounded view. -/
def receive (r : Limits) (h : Handle) (decode : Bytes → Option Metadata.Decoded)
    (f : Frame) : Except Refusal Message :=
  match physical r f with
  | .error why => .error (.binding why)
  | .ok t =>
    let slice := fun _ : Unit => (f.region.drop (layout r.order f.headerBytes).offset.toNat).take
      t.length
    (Metadata.view (library h decode t) slice).mapError Refusal.element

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

end UPProtocol.Transport.Iceoryx2
