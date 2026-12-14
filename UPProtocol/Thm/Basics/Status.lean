import UPProtocol.Spec.Basics.Status

/-!
# Priority assignments, status parsing and clock boundaries

## Main theorems
`priority_table`, `refusal_rejects_success` and `deadline_past`.

## up-spec References
basics/upriority.adoc, `def~upriority-classes~1`, up-core-api/uprotocol/v1/ucode.proto,
up-l2/api.adoc (invocation deadline).
-/

namespace UPProtocol.Basics

/-- All seven classes are described, with unchanged wire order and CS4 request floor. -/
theorem priority_table (p : UPriority) :
    (priorityGuide p).isSome = decide (1 ≤ p.rank ∧ p.rank ≤ 7) ∧
    p.isRpcEligible = decide (5 ≤ p.rank ∧ p.rank ≤ 7) := by cases p <;> decide

/-- Only a success is rejected at the failure port. -/
theorem refusal_rejects_success (c : UCode) : refusal? c = none ↔ c = .ok := by
  simp [refusal?]

/-- Any strictly later reading misses the deadline, regardless of the overrun. -/
theorem deadline_past (now deadline : MonotonicMs) (late : deadline < now) :
    isWithinDeadline now deadline = false := by
  simp [isWithinDeadline, Nat.not_le.mpr late]

end UPProtocol.Basics
