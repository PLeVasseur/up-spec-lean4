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

/-! ## Systemic property wave SPW-1: exact priority guide table -/

/-- Only the unspecified class lacks guidance. -/
theorem priorityGuide_none_iff (p : UPriority) : priorityGuide p = none ↔ p = .unspecified := by
  cases p <;> simp [priorityGuide]

/-- Every named class carries guidance; the unspecified class carries none. -/
theorem priorityGuide_isSome_iff (p : UPriority) :
    (priorityGuide p).isSome = true ↔ p ≠ .unspecified := by
  cases p <;> simp [priorityGuide]

/-- Exact class table: each description and typical use belongs to exactly one class. -/
theorem priorityGuide_table (p : UPriority) (g : String × String) :
    priorityGuide p = some g ↔
      (p = .cs0 ∧ g = ("Low priority, with no assured bandwidth", "Bulk data transfer")) ∨
      (p = .cs1 ∧
        g = ("Default class when unset", "Generic, non-specific application-level events")) ∨
      (p = .cs2 ∧ g = ("Operations, Administration, and Management", "OAM traffic")) ∨
      (p = .cs3 ∧ g = ("Streaming of multimedia content", "Audio/Video frames")) ∨
      (p = .cs4 ∧
        g = ("Real-time interactive", "High-priority interactive traffic (RPC messages)")) ∨
      (p = .cs5 ∧ g = ("Important", "Signaling")) ∨
      (p = .cs6 ∧ g = ("Highest priority class", "Network control")) := by
  cases p <;> simp [priorityGuide, eq_comm]

/-- The default-class description names CS1 and no other class. -/
theorem priorityGuide_default_iff (p : UPriority) :
    (priorityGuide p).map (·.1) = some "Default class when unset" ↔ p = .cs1 := by
  cases p <;> simp [priorityGuide]

/-- The RPC typical use names CS4, the request floor, and no other class. -/
theorem priorityGuide_rpc_iff (p : UPriority) :
    (priorityGuide p).map (·.2) = some "High-priority interactive traffic (RPC messages)" ↔
      p = .cs4 := by
  cases p <;> simp [priorityGuide]

/-- Distinct classes never share guidance, so the guide identifies its class. -/
theorem priorityGuide_injective (p q : UPriority) (g : String × String)
    (hp : priorityGuide p = some g) (hq : priorityGuide q = some g) : p = q := by
  have h : priorityGuide p = priorityGuide q := hp.trans hq.symm
  cases p <;> cases q <;> first | rfl | simp [priorityGuide] at h

/-- Rank boundary: guidance starts exactly at rank 1 and is absent at rank 0. -/
theorem priorityGuide_isSome_iff_rank (p : UPriority) :
    (priorityGuide p).isSome = true ↔ 1 ≤ p.rank := by
  cases p <;> simp [priorityGuide, UPriority.rank]

end UPProtocol.Basics
