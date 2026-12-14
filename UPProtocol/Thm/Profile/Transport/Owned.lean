import UPProtocol.Spec.Profile.Transport.Owned

/-!
# Profile Transport Owned resource accounting proofs

Proves, and: setup-fixed sender, receiver, return and work
budgets cannot be bypassed per call, `receiverLimit ≤ returnLimit` guarantees every
admitted deferred-return owner has a return position, `releaseBudgeted` revokes read
authority without running physical cleanup yet, and pending plus forgotten owners remain
charged against `receiverLimit`.

## Main theorems

* `init_within_budget`, `budget_return_covers_receivers`, `budget_invariant_allocate`,
  `budget_invariant_receive`, `allocate_refused_at_sender_limit`,
  `receive_refused_at_receiver_limit`, `release_revokes_without_cleanup`,
  `forgotten_stays_charged`, `complete_return_records_observation`.
-/

namespace UPProtocol.Profile.Transport.Owned

open UPProtocol.Transport
open UPProtocol.Transport.Owned

/-- A freshly initialized budgeted arena satisfies all setup budget bounds. -/
theorem init_within_budget (h : Handle) (b : OwnedBudget) (s : BudgetedArena)
    (ok : initBudgeted h b = .ok s) : withinBudget s := by
  unfold initBudgeted at ok
  split at ok
  · cases ok
    simp [withinBudget, liveSenders, chargedReceivers, liveReceivers]
  · contradiction

/-- Every admitted `BudgetedArena` guarantees `receiverLimit ≤ returnLimit`,
so every admitted receiver owner has a pre-reserved return position. -/
theorem budget_return_covers_receivers (s : BudgetedArena) :
    s.budget.receiverLimit ≤ s.budget.returnLimit := by
  have h := s.checked
  simp only [budgetValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private theorem filter_sublist_len_le {α : Type} (xs : List α) (p q : α → Bool) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length :=
  ((List.filter_sublist (l := xs) (p := p)).filter q).length_le

/-- Successful sender allocation preserves `withinBudget`. -/
theorem budget_invariant_allocate (s s' : BudgetedArena) (m : Message) (id : Nat)
    (inv : withinBudget s) (ok : allocateBudgeted s m = .ok (id, s')) :
    withinBudget s' := by
  unfold allocateBudgeted at ok
  split at ok; · contradiction
  rename_i hLt
  cases hAlloc : Owned.allocate s.handle s.arena m with
  | none => simp [hAlloc] at ok
  | some pair =>
    obtain ⟨nid, a'⟩ := pair
    simp only [hAlloc, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    unfold Owned.allocate at hAlloc
    simp only [Bind.bind, Option.bind, guard, pure, Sample.write, Sample.fill] at hAlloc
    split at hAlloc; · contradiction
    split at hAlloc; · contradiction
    split at hAlloc; · contradiction
    dsimp only at hAlloc
    split at hAlloc; · contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hAlloc
    obtain ⟨_, rfl⟩ := hAlloc
    obtain ⟨_, hRec, hRet⟩ := inv
    refine ⟨?_, ?_, hRet⟩
    · simp only [liveSenders, List.filter_cons, ↓reduceIte, List.length_cons] at hLt ⊢
      omega
    · simp only [chargedReceivers, liveReceivers, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte] at hRec ⊢
      exact hRec

/-- Successful receiver acquisition preserves `withinBudget`. -/
theorem budget_invariant_receive (s s' : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (optId : Option Nat) (inv : withinBudget s)
    (ok : receiveBudgeted s i push ev = .ok (optId, s')) :
    withinBudget s' := by
  unfold receiveBudgeted at ok
  split at ok; · contradiction
  rename_i hLt
  cases hRec : Owned.receive s.handle s.arena i push ev with
  | error _ => simp [hRec] at ok
  | ok pair =>
    obtain ⟨oid, a'⟩ := pair
    simp only [hRec, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    unfold Owned.receive at hRec
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hRec
    split at hRec; · contradiction
    cases hTake : takeNext s.handle s.arena.port i push ev with
    | error _ => simp [hTake] at hRec
    | ok tp =>
      obtain ⟨t, p⟩ := tp
      simp only [hTake] at hRec
      cases t with
      | none =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hRec
        obtain ⟨_, rfl⟩ := hRec
        exact inv
      | some ticket =>
        simp only at hRec
        cases hLook : s.arena.live.lookup ticket.key.index with
        | none => simp [hLook] at hRec
        | some blk =>
          cases blk with
          | sender _ => simp [hLook] at hRec
          | receiver _ _ => simp [hLook] at hRec
          | middleware m =>
            simp only [hLook] at hRec
            split at hRec; · contradiction
            simp only [Except.ok.injEq, Prod.mk.injEq] at hRec
            obtain ⟨_, rfl⟩ := hRec
            obtain ⟨hSend, _, hRet⟩ := inv
            refine ⟨?_, ?_, hRet⟩
            · unfold liveSenders at hSend ⊢
              simp only [Owned.collect, Owned.copyTo, List.filter_cons, ↓reduceIte,
                Bool.false_eq_true]
              exact Nat.le_trans (filter_sublist_len_le s.arena.live _ _) hSend
            · unfold chargedReceivers liveReceivers at hLt ⊢
              simp only [Owned.collect, Owned.copyTo, List.filter_cons, ↓reduceIte,
                List.length_cons]
              have hSub := filter_sublist_len_le s.arena.live
                (fun entry : Nat × Block => match entry.2 with
                  | .middleware _ => p.queued.any (·.key.index == entry.1)
                  | _ => true)
                (fun e : Nat × Block => match e.2 with | .receiver _ _ => true | _ => false)
              have h1 := Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.add_le_add_right hSub 1) s.pendingReturns.length)
                s.forgottenOwners.length
              have h2 : ((s.arena.live.filter fun e => match e.2 with
                  | .receiver _ _ => true
                  | _ => false).length + 1) +
                  s.pendingReturns.length + s.forgottenOwners.length ≤ s.budget.receiverLimit := by
                have hLt' : (s.arena.live.filter fun e => match e.2 with
                  | .receiver _ _ => true
                  | _ => false).length +
                  s.pendingReturns.length + s.forgottenOwners.length < s.budget.receiverLimit :=
                  Nat.lt_of_not_le hLt
                omega
              exact Nat.le_trans h1 h2

/-- Sender allocation refuses once `liveSenders` reaches `senderLimit`. -/
theorem allocate_refused_at_sender_limit (s : BudgetedArena) (m : Message)
    (full : liveSenders s ≥ s.budget.senderLimit) :
    allocateBudgeted s m = .error .senderBudgetExhausted := by
  simp [allocateBudgeted, full]

/-- Receiver acquisition refuses once `chargedReceivers` (live + pending + forgotten)
reaches `receiverLimit`. -/
theorem receive_refused_at_receiver_limit (s : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (full : chargedReceivers s ≥ s.budget.receiverLimit) :
    receiveBudgeted s i push ev = .error .receiverBudgetExhausted := by
  simp [receiveBudgeted, full]

private theorem filter_erase_receiver_dec (xs : List (Nat × Block)) (id : Nat) (m : Message)
    (t : Ticket) (hLook : xs.lookup id = some (.receiver m t)) :
    let isRec := fun e : Nat × Block => match e.2 with | .receiver _ _ => true | _ => false
    ((xs.filter (·.1 != id)).filter isRec).length + 1 ≤ (xs.filter isRec).length := by
  dsimp only
  induction xs with
  | nil => simp at hLook
  | cons x xs ih =>
    cases x with
    | mk k blk =>
      by_cases hk : id = k
      · subst hk
        simp only [List.lookup_cons_self, Option.some.injEq] at hLook
        subst hLook
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        have := filter_sublist_len_le xs (·.1 != id)
          (fun e : Nat × Block => match e.2 with | .receiver _ _ => true | _ => false)
        omega
      · have hne : (id == k) = false := beq_false_of_ne hk
        simp only [List.lookup_cons, hne] at hLook
        have hkeep : (k != id) = true := bne_iff_ne.mpr (Ne.symm hk)
        have hih := ih hLook
        cases blk with
        | sender _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          omega
        | middleware _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          omega
        | receiver _ _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, List.length_cons] at hih ⊢
          omega

private theorem lookup_erase_self (xs : List (Nat × Block)) (id : Nat) :
    (xs.filter (·.1 != id)).lookup id = none := by
  rw [List.lookup_eq_none_iff]
  intro a hmem
  have hne : a.1 ≠ id := bne_iff_ne.mp (List.mem_filter.mp hmem).2
  exact bne_iff_ne.mpr (Ne.symm hne)

/-- Every live receiver owner in a `withinBudget` arena has guaranteed
return room (never fails with `returnBudgetExhausted`): `releaseBudgeted` revokes read
authority immediately (`Owned.read s'.arena id = none`), leaves the ticket in
`s'.arena.port.pending` (physical cleanup deferred until `completeReturn`), and preserves
`withinBudget s'`. -/
theorem release_revokes_without_cleanup (s : BudgetedArena) (id : Nat) (m : Message)
    (t : Ticket) (p' : Port) (inv : withinBudget s)
    (hBound : s.arena.bound = some s.handle.route)
    (hLook : s.arena.live.lookup id = some (.receiver m t))
    (hDrop : drop s.handle s.arena.port t = some p') :
    ∃ s', releaseBudgeted s id = .ok s' ∧
      Owned.read s'.arena id = none ∧
      s'.arena.port = p' ∧
      t ∈ p'.pending ∧
      withinBudget s' := by
  have hCov := budget_return_covers_receivers s
  have hDec := filter_erase_receiver_dec s.arena.live id m t hLook
  obtain ⟨hSend, hRec, hRet⟩ := inv
  have hRecPos : 1 ≤ liveReceivers s := by
    unfold liveReceivers
    exact Nat.le_trans (Nat.le_add_left 1 _) hDec
  have hRoom : s.pendingReturns.length < s.budget.returnLimit := by
    simp only [chargedReceivers] at hRec
    omega
  have hRev : Owned.revoke s.handle s.arena id =
      some (t, { Owned.erase s.arena id with port := p' }) := by
    simp [Owned.revoke, hLook, hBound, hDrop, guard]
  have hPend : t ∈ p'.pending := by
    unfold drop at hDrop
    split at hDrop
    · contradiction
    · simp only [Option.some.injEq] at hDrop
      subst hDrop
      simp
  let s' : BudgetedArena :=
    { s with arena := { Owned.erase s.arena id with port := p' }
             pendingReturns := (id, t) :: s.pendingReturns }
  refine ⟨s', ?_, ?_, rfl, hPend, ?_⟩
  · simp [releaseBudgeted, Nat.not_le.mpr hRoom, hRev, s']
  · dsimp only [Owned.read, Owned.erase, s']
    rw [lookup_erase_self]
  · refine ⟨?_, ?_, ?_⟩
    · unfold liveSenders at hSend ⊢
      dsimp only [Owned.erase, s']
      exact Nat.le_trans (filter_sublist_len_le s.arena.live _ _) hSend
    · unfold chargedReceivers liveReceivers at hRec ⊢
      dsimp only [Owned.erase, s', List.length_cons]
      have h1 := Nat.add_le_add_right
        (Nat.add_le_add_right hDec s.pendingReturns.length) s.forgottenOwners.length
      have hPerm : ∀ a b c : Nat, a + (b + 1) + c = (a + 1) + b + c := fun _ _ _ => by omega
      rw [hPerm]
      exact Nat.le_trans h1 hRec
    · dsimp only [s', List.length_cons]
      omega

/-- Forgetting a live receiver owner revokes read access while preserving
its permanent charge against `receiverLimit` and preserving `withinBudget`. -/
theorem forgotten_stays_charged (s s' : BudgetedArena) (id : Nat)
    (inv : withinBudget s) (ok : forgetOwner s id = .ok s') :
    s'.forgottenOwners = id :: s.forgottenOwners ∧
    s'.pendingReturns = s.pendingReturns ∧
    Owned.read s'.arena id = none ∧
    withinBudget s' := by
  unfold forgetOwner at ok
  cases hLook : s.arena.live.lookup id with
  | none => simp [hLook] at ok
  | some blk =>
    cases blk with
    | sender _ => simp [hLook] at ok
    | middleware _ => simp [hLook] at ok
    | receiver m t =>
      simp only [hLook, Except.ok.injEq] at ok
      subst ok
      have hDec := filter_erase_receiver_dec s.arena.live id m t hLook
      obtain ⟨hSend, hRec, hRet⟩ := inv
      refine ⟨rfl, rfl, ?_, ?_, ?_, hRet⟩
      · dsimp only [Owned.read, Owned.erase]
        rw [lookup_erase_self]
      · unfold liveSenders at hSend ⊢
        dsimp only [Owned.erase]
        exact Nat.le_trans (filter_sublist_len_le s.arena.live _ _) hSend
      · unfold chargedReceivers liveReceivers at hRec ⊢
        dsimp only [Owned.erase, List.length_cons]
        have h1 := Nat.add_le_add_right
          (Nat.add_le_add_right hDec s.pendingReturns.length) s.forgottenOwners.length
        have hPerm : ∀ a b c : Nat, a + b + (c + 1) = (a + 1) + b + c := fun _ _ _ => by omega
        rw [hPerm]
        exact Nat.le_trans h1 hRec

/-- Completing a pending return runs physical cleanup, removes the pending entry, and
appends one completion observation. -/
theorem complete_return_records_observation (s s' : BudgetedArena) (id : Nat)
    (ok : completeReturn s id = .ok s') :
    s'.completedReturns = id :: s.completedReturns ∧
    s'.forgottenOwners = s.forgottenOwners := by
  unfold completeReturn at ok
  cases hLook : s.pendingReturns.lookup id with
  | none => simp [hLook] at ok
  | some t =>
    simp only [hLook] at ok
    cases hComp : Owned.completeDeferred s.handle s.arena t with
    | none => simp [hComp] at ok
    | some a' =>
      simp only [hComp, Except.ok.injEq] at ok
      subst ok
      exact ⟨rfl, rfl⟩

end UPProtocol.Profile.Transport.Owned
