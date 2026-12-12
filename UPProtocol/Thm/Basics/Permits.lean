import UPProtocol.Spec.Basics.Permits

/-!
# Allocation contracts and named Class 2 permits

## Main definitions
`Path` names an operation and contract. `matchesScope` compares against configured middleware.

## Main theorems
`exact_identity`, `configured_bounds` and `measured_refused` separate evidence from observation.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-class2-permit~1`,
`req~sdk-heap-class2-permit-envelope-no-count-only~1`,
basics/resources/heap-policies.adoc, `req~sdk-heap-five-part-policy~1`,
basics/resources/heap-allocators-and-cleanup.adoc (allocator contract and cleanup).
-/

namespace UPProtocol.Basics.Heap

/-- Each accepted permit identifies exactly the required build, actor, paths and contracts. -/
theorem exact_identity (required : Scope) (p : Permit) (h : matchesScope required p) :
    p.scope = required ∧ justified p := by
  simp only [matchesScope, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

/-- Exact configuration parameters determine both byte envelopes separately. -/
theorem configured_bounds (s : Scope) (p : Permit) (h : matchesScope s p) :
    p.live = .derived (s.config.active * s.config.unitBytes) ∧
    p.peak = .derived (s.config.limit * s.config.unitBytes) ∧ 0 < s.config.unitBytes := by
  obtain ⟨rfl, hj⟩ := exact_identity s p h
  simpa [justified] using hj

/-- A measurement alone fails even when it happens to equal the configured peak. -/
theorem measured_refused (s : Scope) (p : Permit) (n : Nat) :
    matchesScope s { p with peak := .measured n } = false := by
  simp [matchesScope, justified]

/-- The example's two numeric bounds are derived from parameters, independent of measurement. -/
theorem peer_bounds :
    peers.active * peers.unitBytes = 1024 ∧ peers.limit * peers.unitBytes = 1280 ∧
    peers.reconnects = some 2 := by decide

end UPProtocol.Basics.Heap
