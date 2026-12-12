import UPProtocol.Spec.Prelude

/-!
# Protected bytes and CRC-64/XZ

## Main definitions
`crc`, `sealBlock` and `OctetFault` describe the protected byte sequence and its stored tag.

## Main theorems
See `Thm.Safety.Checksum` for the single-octet substitution proof.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-serialized-coverage~1`
* safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc
  `aou~seooc-e2e-undetectable-faults-accepted~1`
-/

namespace UPProtocol.Safety

/-- Fixed-width network-order encoding, after width admission. -/
def bigEndian (width value : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value >>> (8 * i))

/-- Interpret a network-order unsigned field. -/
def number (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => n * 256 + b.toNat) 0

/-- One reflected CRC-64/XZ bit. -/
def crcBit (r : UInt64) : UInt64 :=
  if r.toNat % 2 = 1 then (r >>> 1) ^^^ 0xC96C5795D7870F42 else r >>> 1

/-- XOR one octet into the low register before eight reflected shifts. -/
def crcByte (r : UInt64) (b : UInt8) : UInt64 :=
  Nat.repeat crcBit 8 (r ^^^ b.toUInt64)

/-- Apply initialization and final XOR exactly once. -/
def crc (bytes : List UInt8) : UInt64 :=
  bytes.foldl crcByte 0xFFFFFFFFFFFFFFFF ^^^ 0xFFFFFFFFFFFFFFFF

/-- Decoded topic block with the eight stored CRC octets removed from coverage. -/
structure Block where
  /-- First 24 network octets. -/
  header : List UInt8
  /-- Numerical stored checksum. -/
  tag : UInt64
  /-- Wrapped serialized bytes. -/
  payload : List UInt8
  deriving DecidableEq

/-- The checked byte sequence omits the stored tag. -/
def covered (b : Block) : List UInt8 := b.header ++ b.payload

/-- The sending event precedes all observations of the frame. -/
def sealBlock (header payload : List UInt8) : Block :=
  ⟨header, crc (header ++ payload), payload⟩

/-- Serialize the tag between the first 24 bytes and the inner value. -/
def serialize (b : Block) : Array UInt8 :=
  (b.header ++ bigEndian 8 b.tag.toNat ++ b.payload).toArray

/-- One substituted octet anywhere in the covered sequence. No syndrome premise. -/
def OctetFault (before after : List UInt8) : Prop :=
  ∃ pre post x y, x ≠ y ∧ before = pre ++ x :: post ∧ after = pre ++ y :: post

end UPProtocol.Safety
