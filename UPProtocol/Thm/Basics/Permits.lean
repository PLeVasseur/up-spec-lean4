import UPProtocol.Spec.Basics.Permits

/-!
# Allocation contracts and named Class 2 permits

## Main definitions
`Path` names an operation and contract. `matchesScope` compares against configured middleware.

## Main theorems
`exact_identity`, `configured_bounds` and `measured_refused` separate evidence from observation.
`dependency_bound`, `shared_member` and `shared_combined` bind dependencies and shared permits.
`reconciled_bounds` and `partial_record_unreconciled` tie a shared record to its actual route.
`unknown_keeps_deadline` and `unsupported_not_no` keep the three evidence states distinct.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-class2-permit~2`,
`req~sdk-heap-class2-permit-envelope-no-count-only~2`,
basics/resources/heap-policies.adoc, `req~sdk-heap-five-part-policy~1`,
`def~sdk-heap-policy-evidence-state~1`,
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

/-- An unknown wait capability keeps an independently established finite deadline. -/
theorem unknown_keeps_deadline (d : Option Nat) (b : Bool) :
    (Wait.unknown d (some b)).canWait = .unknown ∧
      (Wait.unknown d (some b)).deadline = .established b := ⟨rfl, rfl⟩

/-- Without an independent answer every dependent point of an unknown wait stays unknown. -/
theorem silent_dependents :
    Wait.silent.deadline = .unknown ∧ Wait.silent.dependency = .unknown := ⟨rfl, rfl⟩

/-- An unsupported operation is never an established non-waiting operation, and it is always
distinguishable from an unknown one. -/
theorem unsupported_not_no (w : Wait) (h : w = .unsupported) :
    w.canWait ≠ .established false ∧ w.canWait ≠ .unknown ∧ w.deadline = .notApplicable := by
  subst h; simp [Wait.canWait, Wait.deadline]

/-- An established "waits" asserts the trigger; it is never used for an unknown capability. -/
theorem waits_established (d : Option Nat) (f : Option Bool) :
    (Wait.waits d f).canWait = .established true := rfl

/-- An accepted permit binds the covered dependency inventory exactly. -/
theorem dependency_bound (s : Scope) (p : Permit) (h : matchesScope s p) :
    p.scope.dependencies = s.dependencies := by
  rw [(exact_identity s p h).1]

/-- A shared permit covers only a listed participant scope. -/
theorem shared_member (s : Scope) (sh : Shared) (h : sh.covers s) : s ∈ sh.members := by
  simp only [Shared.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- A malformed extra member invalidates even a citation from another, complete scope. -/
theorem shared_all_complete (s m : Scope) (sh : Shared) (h : sh.covers s)
    (mem : m ∈ sh.members) : m.complete := by
  simp only [Shared.covers, Shared.justified, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.2.1.2 m mem).1

/-- A covering shared permit justifies the combined live and peak demand of all its
distinct participants. -/
theorem shared_combined (s : Scope) (sh : Shared) (h : sh.covers s) :
    (sh.members.map (·.actor)).Nodup ∧
    sh.live = .derived (sh.members.map fun m => m.config.active * m.config.unitBytes).sum ∧
    sh.peak = .derived (sh.members.map fun m => m.config.limit * m.config.unitBytes).sum := by
  simp only [Shared.covers, Shared.justified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1.1.2, h.2.2⟩

/-- A reconciled shared record lists exactly the actual participants, so its combined live and
peak bounds are recomputed from those participants' own scopes, not from the supplied members. -/
theorem reconciled_bounds (sh : Shared) (participants : List Scope)
    (h : sh.reconciles participants) :
    sh.members.Perm participants ∧
    sh.live = .derived (participants.map fun m => m.config.active * m.config.unitBytes).sum ∧
    sh.peak = .derived (participants.map fun m => m.config.limit * m.config.unitBytes).sum := by
  simp only [Shared.reconciles, Shared.justified, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨perm, ⟨-, live, peak⟩⟩ := h
  refine ⟨perm, ?_, ?_⟩
  · rw [live, ((perm.map _).sum_nat)]
  · rw [peak, ((perm.map _).sum_nat)]

/-- A record accurate only about its citing participant never reconciles with a route on which a
second participant references the same name. -/
theorem partial_record_unreconciled (sh : Shared) (a b : Scope)
    (only : sh.members = [a]) : sh.reconciles [a, b] = false := by
  simp only [Shared.reconciles, only, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  intro h
  have := h.length_eq
  simp at this

/-- The example's two numeric bounds are derived from parameters, independent of measurement. -/
theorem peer_bounds :
    peers.active * peers.unitBytes = 1024 ∧ peers.limit * peers.unitBytes = 1280 ∧
    peers.reconnects = some 2 := by decide

-- ============================================================================
-- SPW-3: Universal case partition for Wait.dependency
-- ============================================================================

/-- An established non-waiting operation has `.notApplicable` dependency evidence. -/
theorem wait_dependency_immediate : Wait.dependency .immediate = .notApplicable := rfl

/-- An unsupported operation has `.notApplicable` dependency evidence. -/
theorem wait_dependency_unsupported : Wait.dependency .unsupported = .notApplicable := rfl

/-- A waiting operation naming dependency `d` yields `.established d`, independent of `f`. -/
theorem wait_dependency_waits_some (d : Nat) (f : Option Bool) :
    Wait.dependency (.waits (some d) f) = .established d := rfl

/-- A waiting operation with unknown dependency yields `.unknown`, independent of `f`. -/
theorem wait_dependency_waits_none (f : Option Bool) :
    Wait.dependency (.waits none f) = .unknown := rfl

/-- An unknown wait policy that still names dependency `d` preserves `.established d`. -/
theorem wait_dependency_unknown_some (d : Nat) (f : Option Bool) :
    Wait.dependency (.unknown (some d) f) = .established d := rfl

/-- An unknown wait policy without a named dependency yields `.unknown`. -/
theorem wait_dependency_unknown_none (f : Option Bool) :
    Wait.dependency (.unknown none f) = .unknown := rfl

/-- `Wait.dependency` is `.notApplicable` if and only if the policy is `.immediate` or
`.unsupported`. -/
theorem wait_dependency_eq_notApplicable_iff (w : Wait) :
    Wait.dependency w = .notApplicable ↔ w = .immediate ∨ w = .unsupported := by
  cases w with
  | immediate => simp [Wait.dependency]
  | unsupported => simp [Wait.dependency]
  | waits d f => cases d <;> simp [Wait.dependency]
  | unknown d f => cases d <;> simp [Wait.dependency]

end UPProtocol.Basics.Heap
