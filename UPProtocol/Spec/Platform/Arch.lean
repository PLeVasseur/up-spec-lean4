import UPProtocol.Spec.Basics.Startup

/-! # Target arithmetic and native layout identity -/
namespace UPProtocol.Platform

/-- Supported pointer widths. -/
inductive WordWidth where
  /-- Four-byte pointer. -/
  | bits32
  /-- Eight-byte pointer. -/
  | bits64
  deriving DecidableEq

/-- Width of an unsigned address in bits. -/
def WordWidth.bits : WordWidth → Nat
  | .bits32 => 32
  | .bits64 => 64

/-- Host order, independent of any protocol byte order. -/
inductive Endian where
  /-- Least significant byte first. -/
  | littleEndian
  /-- Most significant byte first. -/
  | bigEndian
  deriving DecidableEq

/-- Installation inputs. Missing geometry grants no capability. -/
structure TargetParams where
  /-- Address width. -/
  width : WordWidth
  /-- Native byte order. -/
  endian : Endian
  /-- Measured page size if available. -/
  pageBytes : Option Nat
  /-- Measured maintenance granule if available. -/
  cacheLineBytes : Option Nat
  /-- Implementation alignment limit. -/
  routeAlignMax : Nat
  /-- Native 32-bit operations available. -/
  atomic32 : Bool
  /-- Native 64-bit operations available. -/
  atomic64 : Bool
  /-- Stack available to this context. -/
  stackBytes : Nat
  deriving DecidableEq

/-- Project the target into the existing placement checker. -/
def TargetParams.layout (t : TargetParams) : Basics.Startup.TargetLayout :=
  { ptrBits := t.width.bits }

/-- Largest unsigned address. -/
def TargetParams.addressMax (t : TargetParams) : Nat := t.layout.addressLimit - 1

/-- Largest representable power-of-two alignment. -/
def TargetParams.alignmentMax (t : TargetParams) : Nat := 2 ^ (t.width.bits - 1)

/-- Keep general divisibility separate from the mask optimization. -/
def isPow2 (n : Nat) : Bool := decide (0 < n) && (n &&& (n - 1) == 0)

/-- Installation geometry, without assuming a page or a cache exists. -/
def TargetParams.coherent (t : TargetParams) : Bool :=
  t.pageBytes.all isPow2 && t.cacheLineBytes.all isPow2 &&
    isPow2 t.routeAlignMax && t.routeAlignMax ≤ t.alignmentMax && 0 < t.stackBytes

/-- Mathematical end can be one past the largest address. Empty objects still need a pointer. -/
def fitsObject (t : TargetParams) (base bytes : Nat) : Bool :=
  decide (0 < base ∧ base ≤ t.addressMax ∧ bytes ≤ t.layout.objectMax ∧
    base + bytes ≤ t.layout.addressLimit)

/-- Check alignment before rounding and check the result before narrowing. -/
def roundUp? (t : TargetParams) (n alignment grant : Nat) : Option Nat :=
  if isPow2 alignment && alignment ≤ min t.routeAlignMax (min grant t.alignmentMax) then
    let result := n + (alignment - n % alignment) % alignment
    if result ≤ t.addressMax then some result else none
  else none

/-- Platform identity includes the revision and strictly ordered offsets. Recursive
field widths and alignments are checked separately by the native layout model. -/
structure NativeAbiDescriptor where
  /-- Registry identifier. -/
  tag : Nat
  /-- Encoding registry identifier. -/
  encoding : Nat
  /-- Stable native layout identifier. -/
  layoutId : Nat
  /-- Independently assigned ABI identity. -/
  abi : Nat
  /-- Layout generation. -/
  revision : Nat
  /-- Pointer representation. -/
  width : WordWidth
  /-- Participant order. -/
  endian : Endian
  /-- Ordered field offsets. -/
  offsets : List Nat
  /-- Total bytes, including padding. -/
  extent : Nat
  /-- Required alignment. -/
  alignment : Nat
  deriving DecidableEq

/-- Fail closed on duplicate registry keys even if both entries look identical. -/
def nativeAbi (t : TargetParams) (registry : List NativeAbiDescriptor)
    (a : NativeAbiDescriptor) : Bool :=
  decide (a.width = t.width ∧ a.endian = t.endian ∧
    registry.filter (fun b => b.tag == a.tag) = [a] ∧ 0 < a.tag ∧ 0 < a.revision ∧
    (a.encoding = 0 ∨ 0xf000 ≤ a.encoding ∧ a.encoding ≤ 0xfffe) ∧
    a.offsets ≠ [] ∧ a.offsets.Pairwise (· < ·) ∧ 0 < a.layoutId ∧ 0 < a.abi ∧ 0 < a.extent ∧
    a.extent ≤ t.layout.objectMax ∧ a.alignment ≤ min t.routeAlignMax t.alignmentMax) &&
    isPow2 a.alignment && a.extent % a.alignment == 0 && a.offsets.all (· < a.extent)

end UPProtocol.Platform
