import Std
import UPProtocol.Spec.Prelude

/-! # Byte arithmetic independent of framing -/
namespace UPProtocol.Wires

/-- One octet, with exactly eight significant bits. -/
abbrev Octet := BitVec 8

/-- Bytes in physical order, starting at offset zero. -/
abbrev Bytes := List Octet

/-- Fixed-width little-endian digits. Transmitters check range before use. -/
def writeLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => BitVec.ofNat 8 n :: writeLE w (n / 256)

/-- Recover the unsigned value of little-endian digits using unbounded arithmetic. -/
def readLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * readLE bs

/-- Fixed-width big-endian digits. -/
def writeBE (w n : Nat) : Bytes := (writeLE w n).reverse

/-- Interpret a big-endian slice of bytes. -/
def readBE (bs : Bytes) : Nat := readLE bs.reverse

end UPProtocol.Wires
