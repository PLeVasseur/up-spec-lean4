import UPProtocol.Spec.Safety.PendingCleanup

/-!
# Credit conservation and conditional progress

## Main definitions
`balanced` links both ledgers to physical ownership.

## Main theorems
`aggregate_conservation`, `return_unique`, `stalled_forever` and `normal_completion`.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc
  `req~ssr-charge-restored-on-completion~1`, `req~ssr-charge-restored-at-most-once-element~1`
* safety/requirements/up-rust/up-l1/runtime/destruction-outcomes-and-external-code.adoc
  `req~ssr-no-early-reuse-on-stall~1`, `req~ssr-forgotten-value-charged~1`
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc
  `req~ssr-service-autonomous~1`, `req~ssr-cleanup-wait-scoped~1`
-/

namespace UPProtocol.Safety

/-- All outcomes, even failed destruction and exhaustion, conserve physical ownership. -/
theorem step_balanced (id : PoolId) (idx : Nat) (c : Cell) (cmd : Command)
    (ok : balanced c) : balanced (stepCell id idx c cmd).1 := by
  unfold balanced at ok ⊢
  cases cmd with
  | confirm t outcome =>
    simp only [stepCell]
    split
    · cases outcome <;> simp [finish] <;> grind
    · exact ok
  | _ =>
    simp only [stepCell]
    split <;> simp <;> grind

/-- A routed request changes only one in-range cell and preserves the shared invariant. -/
theorem update_balanced (id : PoolId) (n idx : Nat) (p : Pool) (cmd : Command)
    (h : ∀ j, balanced (p j)) : ∀ j, balanced ((updatePool id n p idx cmd).1 j) := by
  intro j
  unfold updatePool
  split
  · dsimp only
    split
    · exact step_balanced id idx _ _ (h idx)
    · exact h j
  · exact h j

/-- Every slot remains balanced after a mixed port trace from empty memory. -/
theorem pool_conservation (id : PoolId) (n : Nat) (p : Pool)
    (xs : List (Nat × Command)) (h : ∀ j, balanced (p j)) :
    ∀ j, balanced (runPool id n p xs j) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih => exact ih _ (update_balanced id n x.1 p x.2 h)

/-- Sum over the reserved indices to recover issued = returned + still charged. -/
theorem aggregate_conservation (p : Pool) (indices : List Nat) (h : ∀ j, balanced (p j)) :
    (indices.map fun j => (p j).issued).sum =
      (indices.map fun j => (p j).physical).sum +
      (indices.map fun j => if (p j).stage = .free then 0 else 1).sum := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ih, (h j).1]
    omega

/-- A restored credit authenticates the table coordinates and the observed tenure. -/
theorem restored_match (id : PoolId) (j : Nat) (c : Cell) (t : Token) (o : Outcome)
    (ok : (stepCell id j c (.confirm t o)).2 = .restored) :
    token id j c = t ∧ c.stage = .executing ∧ o = .returned := by
  simp only [stepCell] at ok
  split at ok
  · cases o <;> simp_all [finish]
  · contradiction

/-- A physical event cannot be retargeted to any other slot, pool, owner or generation. -/
theorem return_unique (a b : PoolId) (i j : Nat) (x y : Cell) (t : Token)
    (left : (stepCell a i x (.confirm t .returned)).2 = .restored)
    (right : (stepCell b j y (.confirm t .returned)).2 = .restored) :
    a = b ∧ i = j ∧ x.owner = y.owner ∧ x.issued = y.issued := by
  have same := (restored_match _ _ _ _ _ left).1.trans
    (restored_match _ _ _ _ _ right).1.symm
  simpa [token] using same

/-- A credited slot rejects replay. A new tenure also refuses this old token. -/
theorem no_replay (id : PoolId) (j : Nat) (c : Cell) (t : Token)
    (old : c.issued ≠ t.generation ∨ c.stage = .free) :
    stepCell id j c (.confirm t .returned) = (c, .rejected) := by
  simp only [stepCell]
  split
  · unfold token at *
    grind
  · rfl

-- SPEC-GAP [A10-S03]: A non-returning destructor need never issue physical confirmation.
/-- Every finite prefix of an indefinitely blocked execution keeps the submitted charge. -/
theorem stalled_forever (id : PoolId) (j k : Nat) (c : Cell) (pending : c.stage = .pending) :
    let running := (stepCell id j c .dispatch).1
    Nat.repeat (fun x => (stepCell id j x (.confirm (token id j c) .blocked)).1)
      k running = { c with stage := .executing } := by
  induction k with
  | zero => simp [stepCell, pending, Nat.repeat]
  | succ k ih =>
    simp only [Nat.repeat, ih]
    simp [stepCell, token, finish]

/-- A fair dispatch opportunity followed by normal return updates the actual receiver pool. -/
theorem normal_completion (id : PoolId) (n j : Nat) (p : Pool)
    (inRange : j < n) (pending : (p j).stage = .pending) :
    let run := service id n p j
    let done := updatePool id n run j (.confirm (token id j (p j)) .returned)
    done.2 = .restored ∧ (done.1 j).stage = .free ∧
      (done.1 j).physical = (p j).physical + 1 ∧
      (done.1 j).bindingCredits = (p j).bindingCredits + 1 ∧
      (done.1 j).elementCredits = (p j).elementCredits + 1 := by
  simp [service, updatePool, stepCell, pending, inRange, token, finish]

/-- Only the named slot can change even on a failed or reentrant completion. -/
theorem unrelated_slot (id : PoolId) (n j k : Nat) (p : Pool) (cmd : Command)
    (ne : k ≠ j) : (updatePool id n p j cmd).1 k = p k := by
  simp [updatePool]
  split <;> simp [ne]

/-- Any finite delay occupied by unrelated slots leaves this owner's submission intact. -/
theorem unrelated_trace (id : PoolId) (n j : Nat) (p : Pool) (xs : List (Nat × Command))
    (others : ∀ x ∈ xs, j ≠ x.1) : runPool id n p xs j = p j := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have keep := unrelated_slot id n x.1 j p x.2 (others x (by simp))
    exact (ih _ (fun y hy => others y (by simp [hy]))).trans keep

/-- Weak fairness gives a finite prefix before selection. No further application call is used. -/
theorem autonomous_dispatch (id : PoolId) (n j : Nat) (p : Pool)
    (xs : List (Nat × Command)) (others : ∀ x ∈ xs, j ≠ x.1) (inside : j < n)
    (submitted : (p j).stage = .pending) :
    let selected := service id n (runPool id n p xs) j
    (selected j).stage = .executing ∧ (selected j).bytes = (p j).bytes ∧
      (updatePool id n selected j .dispatch).2 = .rejected := by
  simp [service, updatePool, inside, stepCell, unrelated_trace id n j p xs others, submitted]

/-- S03. The infinite all-blocked execution has no finite time at which credit returns. -/
theorem no_eventual_return (id : PoolId) (j : Nat) (c : Cell) (submitted : c.stage = .pending) :
    let running := (stepCell id j c .dispatch).1
    let wait := fun x => (stepCell id j x (.confirm (token id j c) .blocked)).1
    ¬∃ k, (Nat.repeat wait k running).stage = .free := by
  dsimp only
  rintro ⟨k, released⟩
  have stuck := stalled_forever id j k c submitted
  dsimp only at released stuck
  rw [stuck] at released
  contradiction

end UPProtocol.Safety
