import UPProtocol.Spec.Platform.Memory

/-! # Publication and private capture of a bounded image -/
namespace UPProtocol.Platform

/-- Two independently observed 32-bit words. Version zero is the startup sentinel. -/
structure Stamp where
  /-- Increases before reusing the first even version. -/
  epoch : Nat
  /-- Odd while a writer is active. -/
  version : Nat
  deriving DecidableEq

/-- Only the exclusive writer can enter. The first stamp is visible before any payload write.
An interrupted writer leaves that odd value in place. Exhaustion never resets a live mapping. -/
def beginPublish (exclusive : Bool) (s : Stamp) : UCode × Option (Stamp × Stamp) :=
  if !exclusive then (.failedPrecondition, none)
  else if s.version % 2 = 1 then (.aborted, none)
  else if s.epoch ≥ 2^32 ∨ s.version > 0xfffffffc then (.invalidArgument, none)
  else if s.version = 0xfffffffc ∧ s.epoch = 0xffffffff then (.resourceExhausted, none)
  else
    let next := if s.version = 0xfffffffc then Stamp.mk (s.epoch + 1) 2
                else Stamp.mk s.epoch (s.version + 2)
    (.ok, some (⟨s.epoch, s.version + 1⟩, next))

/-- All scatter/gather segments are private copies of one bounded publication. -/
structure Segment where
  /-- Before copying this segment. -/
  first : Stamp
  /-- After copying this segment. -/
  last : Stamp
  /-- Bytes in logical order. -/
  bytes : List UInt8
  deriving DecidableEq

/-- Check stamps even on a bad length. No failure returns any private bytes. -/
def capture (a b : Stamp) (parts : List Segment) (declared limit capacity : Nat)
    (integrity : Bool) : UCode × List UInt8 :=
  let window := stableSnapshot a.version b.version
    (parts.map fun p => (p.first.version, p.last.version))
  if !window || a.epoch ≥ 2^32 || a.epoch != b.epoch ||
      !parts.all (fun p => p.first.epoch == a.epoch && p.last.epoch == a.epoch) then
    (.aborted, [])
  else if declared > limit || (parts.map (·.bytes.length)).sum != declared || !integrity then
    (.dataLoss, [])
  else if capacity < declared then (.outOfRange, [])
  else (.ok, parts.flatMap (·.bytes) ++ List.replicate (capacity - declared) 0)

end UPProtocol.Platform
