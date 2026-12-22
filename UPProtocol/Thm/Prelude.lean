import UPProtocol.Spec.Prelude

/-!
# Eclipse uProtocol — Prelude Theorems

Machine-checked round-trip and boundary lemmas for `UPProtocol.Spec.Prelude`.
-/

namespace UPProtocol

/-- Every canonical `UCode` round-trips faithfully through its canonical numeric tag. -/
theorem ucode_of_nat_to_nat (c : UCode) : UCode.ofNat? c.toNat = some c := by
  cases c <;> rfl

/-- Only tags `0..16` decode to a `UCode`. -/
theorem ucode_of_nat_out_of_range (n : Nat) (h : n > 16) : UCode.ofNat? n = none := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
  | n + 17 => rfl

/-- Exact deadline equality (`nowMs = deadlineMs`) is accepted by `isWithinDeadline`. -/
theorem deadline_tie_accepted (d : MonotonicMs) : isWithinDeadline d d = true := by
  simp [isWithinDeadline]

/-- Any monotonic clock strictly past the deadline (`d + 1 > d`) is rejected. -/
theorem deadline_strictly_past_refused (d : MonotonicMs) :
    isWithinDeadline (d + 1) d = false := by
  simp [isWithinDeadline]

/-- Priority `CS4`, `CS5`, and `CS6` are RPC-eligible; `unspecified` and `CS0..CS3` are not. -/
theorem upriority_rpc_eligible_iff (p : UPriority) :
    p.isRpcEligible = true ↔ p = .cs4 ∨ p = .cs5 ∨ p = .cs6 := by
  cases p <;> decide

/-- `Basics.Bytes` is a plain octet list: concatenation adds lengths and adds no framing. -/
theorem bytes_append_length (a b : Basics.Bytes) :
    (a ++ b : Basics.Bytes).length = a.length + b.length := by
  simp

end UPProtocol
