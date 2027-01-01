import UPProtocol.Spec.Profile.Transport.Owned

/-!
# Profile Transport Owned resource accounting proofs

Proves that setup-fixed sender, receiver, return and work
budgets cannot be bypassed per call, `receiverLimit ≤ returnLimit` guarantees every
admitted deferred-return owner has a return position, `releaseBudgeted` revokes read
authority without running physical cleanup yet, and pending plus forgotten owners remain
charged against `receiverLimit`.

## Main theorems

* `init_within_budget`, `budget_return_covers_receivers`, `budget_invariant_allocate`,
  `budget_invariant_receive`, `allocate_refused_at_sender_limit`,
  `receive_refused_at_receiver_limit`, `release_revokes_without_cleanup`,
  `forgotten_stays_charged`, `complete_return_records_observation`.
* `send_reserves_copies`, `queued_pull_progress` and `fanout_controls`.
* Owner identity distinctness `idsDistinct` beside `withinBudget`: `init_ids_distinct`,
  `ids_distinct_allocate`, `ids_distinct_send`, `ids_distinct_receive`,
  `ids_distinct_release`, `ids_distinct_forget`, `ids_distinct_complete`, and the
  conservation theorems under it, `release_conserves_charge`, `forget_conserves_charge`,
  `complete_frees_one_charge`.
* route binding: `init_binds_route`, `receive_unbound_not_found`,
  `receive_ok_bound`.
-/

namespace UPProtocol.Profile.Transport.Owned

open UPProtocol.Transport
open UPProtocol.Transport.Owned
open UPProtocol.Profile.Transport.Routes

/-- A freshly initialized budgeted arena satisfies all setup budget bounds. -/
theorem init_within_budget (h : ProfileHandle) (b : OwnedBudget) (s : BudgetedArena)
    (ok : initBudgeted h b = .ok s) : withinBudget s := by
  unfold initBudgeted at ok
  split at ok
  · cases ok
    simp [withinBudget, transportSlots, reservedSlots, middlewareIds, liveSenders,
      chargedReceivers, liveReceivers]
  · split at ok <;> contradiction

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

/-- The partition bound covers simultaneous private and transport bytes, including
a queued copy and another sender. Independent sender storage pays only its own costs. -/
theorem simultaneous_bytes (s : BudgetedArena) (inv : withinBudget s) :
    let stride := s.handle.core.route.stride
    liveSenders s * stride ≤ s.budget.senderBackingBytes ∧
    stride * transportSlots s + (if s.budget.separateSenderArena then 0
      else liveSenders s * stride) ≤ s.handle.core.capability.backingBytes := by
  have h := s.checked
  simp only [budgetValid, backingFits, Bool.and_eq_true, decide_eq_true_eq] at h
  have send := Nat.le_trans (Nat.mul_le_mul_right _ inv.1) h.2.1.2
  refine ⟨send, Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ inv.2.2.2.1) ?_) h.2.2⟩
  split
  · exact Nat.le_refl _
  · exact send

/-- Wrong storage cannot establish an arena. -/
theorem init_owned (s : BudgetedArena) : s.handle.core.route.storage = .owned := by
  have h := s.checked
  simp only [budgetValid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

private theorem allocate_within_budget (s : BudgetedArena) (m : Message) (id : Nat) (a' : Arena)
    (inv : withinBudget s) (room : liveSenders s < s.budget.senderLimit)
    (ok : Owned.allocate s.handle.core s.arena m = some (id, a')) :
    withinBudget { s with arena := a' } := by
  unfold Owned.allocate at ok
  simp only [bind, Option.bind, guard, pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨-, rfl⟩ := ok
  obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique, fresh⟩ := inv
  refine ⟨?_, hRec, hRet, hSlots, hReserved, unique, fun x hx => Nat.lt_succ_of_lt (fresh x hx)⟩
  simp only [liveSenders, List.filter_cons, ↓reduceIte, List.length_cons] at room ⊢
  omega

/-- The write is checked against the same admitted profile retained by the successor. -/
theorem allocated_accepted (s s' : BudgetedArena) (m : Message) (id : Nat)
    (inv : withinBudget s) (ok : allocateBudgeted s m = .ok (id, s')) :
    s.handle.acceptsSend m ∧ s'.handle = s.handle ∧ withinBudget s' := by
  unfold allocateBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i room
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  rename_i a' alloc
  cases ok
  exact ⟨by simpa using good, rfl,
    allocate_within_budget s m id a' inv (Nat.lt_of_not_ge room) alloc⟩

/-- Successful sender allocation preserves body and partition bounds. -/
theorem budget_invariant_allocate (s s' : BudgetedArena) (m : Message) (id : Nat)
    (inv : withinBudget s) (ok : allocateBudgeted s m = .ok (id, s')) : withinBudget s' :=
  (allocated_accepted s s' m id inv ok).2.2

/-- Submit cannot trust a stale allocation check or substitute a different wire. -/
theorem submitted_accepted (s : BudgetedArena) (id : Nat) (ev : Signal)
    (ok : (sendBudgeted s id ev).1 = .ok) :
    ∃ block, s.arena.live.lookup id = some (.sender block) ∧
      s.handle.acceptsSend block.message := by
  unfold sendBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i block found
  split at ok <;> try contradiction
  rename_i good
  exact ⟨block, found, by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at good
    cases h : s.handle.acceptsSend block.message <;> simp_all⟩

private theorem send_within_budget (s : BudgetedArena) (id : Nat) (ev : Signal)
    (inv : withinBudget s)
    (room : ev != .linkDown && ev != .overrun &&
      !(plan s.handle.core.route s.arena.port).isEmpty →
      plannedQueued s.handle.core.route s.arena.port + chargedReceivers s ≤
        s.handle.core.route.slots) :
    withinBudget { s with arena := (Owned.send s.handle.core s.arena id ev).2 } := by
  unfold Owned.send
  split
  · exact inv
  rename_i openBound
  split
  · rename_i blk found
    split
    · exact inv
    dsimp only
    split
    · exact inv
    rename_i exposed
    let k : Key := ⟨s.handle.core.route.number, s.arena.next, 1⟩
    let result := publish s.handle.core.route s.arena.port k ev
    let b := copyTo s.arena id blk.message (.middleware blk.message)
    let after := if result.code = .ok then Owned.erase b id else b
    let next : BudgetedArena := { s with arena := collect { after with port := result.port } }
    obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique, fresh⟩ := inv
    have hSub : next.arena.live.Sublist ((s.arena.next, Block.middleware blk.message) :: s.arena.live) := by
      have h1 : (collect { after with port := result.port }).live.Sublist after.live :=
        List.filter_sublist
      have h2 : after.live.Sublist b.live := by
        dsimp only [after]
        split
        · exact List.filter_sublist
        · exact List.Sublist.refl _
      exact h1.trans h2
    have hSendLe : liveSenders next ≤ liveSenders s := by
      unfold liveSenders
      exact Nat.le_trans (hSub.filter _).length_le (by simp)
    have hRecLe : chargedReceivers next ≤ chargedReceivers s := by
      unfold chargedReceivers liveReceivers
      have h : (next.arena.live.filter fun e => match e.2 with | .receiver _ _ => true | _ => false).length ≤
          (s.arena.live.filter fun e => match e.2 with | .receiver _ _ => true | _ => false).length :=
        Nat.le_trans (hSub.filter _).length_le (by simp)
      exact Nat.add_le_add_right (Nat.add_le_add_right h _) _
    have hMidSub : (middlewareIds next).Sublist (s.arena.next :: middlewareIds s) := by
      unfold middlewareIds
      have h := (hSub.filter (fun e => match e.2 with | .middleware _ => true | _ => false)).map Prod.fst
      simp only [List.filter_cons, ↓reduceIte, List.map_cons] at h
      exact h
    have hNotMem : s.arena.next ∉ middlewareIds s := fun hm => Nat.lt_irrefl _ (fresh _ hm)
    have hBigNd : (s.arena.next :: middlewareIds s).Nodup := List.nodup_cons.mpr ⟨hNotMem, unique⟩
    have hMidNd : (middlewareIds next).Nodup := hBigNd.sublist hMidSub
    have hMidFresh : ∀ x ∈ middlewareIds next, x < next.arena.next := by
      have hNextEq : next.arena.next = s.arena.next + 1 := by
        dsimp only [next, collect, after, b, copyTo, Owned.erase]
        split <;> rfl
      rw [hNextEq]
      intro x hx
      rcases List.mem_cons.mp (hMidSub.subset hx) with rfl | hold
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fresh x hold)
    have hCount : (middlewareIds next).length ≤ result.port.queued.length := by
      have subset : middlewareIds next ⊆ result.port.queued.map (·.key.index) := by
        intro j hj
        simp only [next, collect, middlewareIds, List.mem_map, List.mem_filter] at hj
        obtain ⟨⟨x, bl⟩, ⟨⟨_, keep⟩, role⟩, rfl⟩ := hj
        cases bl <;> try contradiction
        simp only [List.any_eq_true, beq_iff_eq] at keep
        exact List.mem_map.mpr keep
      simpa using hMidNd.length_le_of_subset subset
    have hNotClosed : s.arena.port.closed = false := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or] at openBound
      cases h : s.arena.port.closed <;> simp_all
    have hResBound : result.port.queued.length + chargedReceivers next ≤ s.handle.core.route.slots := by
      have hExpNot : ¬ (result.code ≠ .ok ∧ result.exposed.isEmpty = true) := exposed
      have hPub : result = publish s.handle.core.route s.arena.port k ev := rfl
      unfold publish at hPub
      simp only [hNotClosed, k, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hPub
      by_cases hSig : (ev == .linkDown || ev == .overrun) = true
      · simp only [hSig, ↓reduceIte] at hPub
        have hCode : result.code ≠ .ok := by
          rw [hPub]
          rcases (Bool.or_eq_true _ _).mp hSig with h1 | h2
          · rw [beq_iff_eq.mp h1]; simp [Signal.code]
          · rw [beq_iff_eq.mp h2]; simp [Signal.code]
        have hExp : result.exposed.isEmpty := by rw [hPub]; rfl
        exact absurd ⟨hCode, hExp⟩ hExpNot
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hPub
        by_cases hEmpty : ((plan s.handle.core.route s.arena.port).isEmpty &&
            !s.handle.core.route.receivers.isEmpty) = true
        · simp only [hEmpty, ↓reduceIte] at hPub
          exact absurd ⟨by rw [hPub]; simp, by rw [hPub]; rfl⟩ hExpNot
        · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hPub
          have hPortEq : result.port =
              enqueue s.handle.core.route s.arena.port k (plan s.handle.core.route s.arena.port) := by
            rw [hPub]
          have hQLen : result.port.queued.length =
              plannedQueued s.handle.core.route s.arena.port := by
            rw [hPortEq]
            simp [enqueue, plannedQueued]
          by_cases hT : (plan s.handle.core.route s.arena.port).isEmpty = true
          · have hNil : plan s.handle.core.route s.arena.port = [] := List.isEmpty_iff.mp hT
            have hKeepLe :
                (s.arena.port.queued.filter
                  (!(droppedOnEnqueue s.handle.core.route s.arena.port []).contains ·)).length ≤
                  s.arena.port.queued.length := List.length_filter_le _ _
            rw [hQLen]
            simp only [plannedQueued, hNil, List.length_nil, Nat.add_zero]
            unfold reservedSlots at hReserved
            omega
          · have hNotDown : ev != .linkDown := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hSig
              exact bne_iff_ne.mpr hSig.1
            have hNotOver : ev != .overrun := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hSig
              exact bne_iff_ne.mpr hSig.2
            have hRoom := room (by simp [hNotDown, hNotOver, hT])
            rw [hQLen]
            omega
    change withinBudget next
    refine ⟨Nat.le_trans hSendLe hSend, Nat.le_trans hRecLe hRec, hRet, ?_, ?_, hMidNd, hMidFresh⟩
    · change (middlewareIds next).length + chargedReceivers next ≤ s.handle.core.route.slots
      omega
    · change result.port.queued.length + chargedReceivers next ≤ s.handle.core.route.slots
      exact hResBound
  · exact inv

/-- Failed acknowledgement may leave a queued copy and a live sender. Both are charged. -/
theorem budget_invariant_send (s : BudgetedArena) (id : Nat) (ev : Signal)
    (inv : withinBudget s) : withinBudget (sendBudgeted s id ev).2 := by
  unfold sendBudgeted
  split <;> try exact inv
  split <;> try exact inv
  split <;> try exact inv
  split <;> try exact inv
  split
  · exact inv
  · rename_i noOverflow
    refine send_within_budget s id ev inv fun hcond => ?_
    have hgt : ¬ (plannedQueued s.handle.core.route s.arena.port + chargedReceivers s >
        s.handle.core.route.slots) := by
      intro h
      apply noOverflow
      simp only [hcond, Bool.true_and, decide_eq_true_eq]
      exact h
    omega

/-- A receive does no work on entry failure and examines at most one head otherwise. -/
theorem receive_work_bound (s : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal) :
    (receiveStep s i push ev).1 ≤ 1 ∧ (receiveStep s i push ev).1 ≤ s.budget.workLimit := by
  have h := s.checked
  simp only [budgetValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have pos := h.1.1.2
  dsimp only [receiveStep]
  split
  · simp
  split
  · simp
  exact ⟨Nat.le_refl _, pos⟩

private theorem collect_budget (s : BudgetedArena) (t : Ticket) (m : Message)
    (call : Option Callback)
    (inv : withinBudget s) (credit : chargedReceivers s < s.budget.receiverLimit)
    (mem : t ∈ s.arena.port.queued) :
    let port := { s.arena.port with
      queued := s.arena.port.queued.erase t,
      held := t :: s.arena.port.held, running := call }
    let a := copyTo { s.arena with port } t.key.index m (.receiver m t)
    withinBudget { s with arena := collect a } := by
  intro port a
  let next := { s with arena := collect a }
  obtain ⟨send, _, ret, _, reserved, unique, fresh⟩ := inv
  have sendLe : liveSenders next ≤ liveSenders s := by
    simp only [next, collect, a, copyTo, liveSenders, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true]
    exact filter_sublist_len_le _ _ _
  have ownerLe : chargedReceivers next ≤ chargedReceivers s + 1 := by
    simp only [next, collect, a, copyTo, chargedReceivers, liveReceivers, List.filter_cons,
      ↓reduceIte, List.length_cons]
    rw [Nat.add_right_comm _ 1, Nat.add_right_comm _ 1]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (filter_sublist_len_le _ _ _) _) _) _
  have distinct : (middlewareIds next).Nodup := by
    simp only [next, collect, a, copyTo, middlewareIds, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true]
    exact ((List.filter_sublist.filter _).map Prod.fst).nodup unique
  have nextFresh : ∀ x ∈ middlewareIds next, x < next.arena.next := by
    intro x hx
    simp only [next, collect, a, copyTo, middlewareIds, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true] at hx ⊢
    exact Nat.lt_succ_of_lt (fresh x (((List.filter_sublist.filter _).map Prod.fst).subset hx))
  have count : (middlewareIds next).length ≤ port.queued.length := by
    have subset : middlewareIds next ⊆ port.queued.map (·.key.index) := by
      intro i hi
      simp only [next, collect, a, copyTo, middlewareIds, List.filter_cons, ↓reduceIte,
        Bool.false_eq_true, List.mem_map, List.mem_filter] at hi
      obtain ⟨⟨j, blk⟩, ⟨⟨_, keep⟩, role⟩, rfl⟩ := hi
      cases blk <;> try contradiction
      simp only [List.any_eq_true, beq_iff_eq] at keep
      exact List.mem_map.mpr keep
    simpa using distinct.length_le_of_subset subset
  have len : port.queued.length + 1 = s.arena.port.queued.length := by
    simp only [port, List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  unfold reservedSlots at reserved
  change withinBudget next
  refine ⟨Nat.le_trans sendLe send, Nat.le_trans ownerLe credit, ret, ?_, ?_, distinct, nextFresh⟩
  · change (middlewareIds next).length + chargedReceivers next ≤ s.handle.core.route.slots
    omega
  · change port.queued.length + chargedReceivers next ≤ s.handle.core.route.slots
    omega

private theorem takeNext_ok_shape (h : Handle) (p p' : Port) (i : Nat) (push : Bool)
    (ev : Signal) (t : Option Ticket) (ok : takeNext h p i push ev = .ok (t, p')) :
    (t = none ∧ p' = p) ∨
      ∃ tk call, t = some tk ∧ tk ∈ p.queued ∧
        p' = { p with queued := p.queued.erase tk, held := tk :: p.held, running := call } := by
  dsimp only [takeNext] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok
  · cases ok; exact Or.inl ⟨rfl, rfl⟩
  · rename_i tk head
    cases ok
    exact Or.inr ⟨tk, _, rfl, (List.mem_filter.mp (List.mem_of_mem_head? head)).1, rfl⟩

private theorem takeNextChecked_ok_shape (h : Handle) (p p' : Port) (i : Nat) (push : Bool)
    (ev : Signal) (t : Option Ticket) (ok : takeNextChecked h p i push ev = .ok (t, p')) :
    (t = none ∧ p' = p) ∨
      ∃ tk call, t = some tk ∧ tk ∈ p.queued ∧
        p' = { p with queued := p.queued.erase tk, held := tk :: p.held, running := call } := by
  unfold takeNextChecked at ok
  split at ok
  · exact takeNext_ok_shape h p p' i push ev t ok
  · repeat' (split at ok <;> try contradiction)

private theorem receive_within_budget (s : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal)
    (optId : Option Nat) (a' : Arena) (inv : withinBudget s)
    (credit : chargedReceivers s < s.budget.receiverLimit)
    (ok : Owned.receive s.handle.core s.arena i push ev = .ok (optId, a')) :
    withinBudget { s with arena := a' } := by
  unfold Owned.receive at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok; · contradiction
  cases hTake : takeNext s.handle.core s.arena.port i push ev with
  | error e => simp [hTake] at ok
  | ok tp =>
    rcases tp with ⟨t, p⟩
    simp only [hTake] at ok
    rcases takeNext_ok_shape _ _ _ _ _ _ _ hTake with ⟨rfl, rfl⟩ | ⟨tk, call, rfl, hMem, rfl⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨-, rfl⟩ := ok
      exact inv
    · cases hLook : s.arena.live.lookup tk.key.index with
      | none => simp [hLook] at ok
      | some blk =>
        cases blk with
        | sender _ => simp [hLook] at ok
        | receiver _ _ => simp [hLook] at ok
        | middleware m =>
          simp only [hLook] at ok
          split at ok; · contradiction
          simp only [Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨-, rfl⟩ := ok
          exact collect_budget s tk m call inv credit hMem

private theorem receiveChecked_within_budget (s : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (optId : Option Nat) (a' : Arena) (inv : withinBudget s)
    (credit : chargedReceivers s < s.budget.receiverLimit)
    (ok : Owned.receiveChecked s.handle.core s.arena i push ev = .ok (optId, a')) :
    withinBudget { s with arena := a' } := by
  unfold Owned.receiveChecked at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok; · contradiction
  cases hTake : takeNextChecked s.handle.core s.arena.port i push ev with
  | error e => simp [hTake] at ok
  | ok tp =>
    rcases tp with ⟨t, p⟩
    simp only [hTake] at ok
    rcases takeNextChecked_ok_shape _ _ _ _ _ _ _ hTake with
        ⟨rfl, rfl⟩ | ⟨tk, call, rfl, hMem, rfl⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨-, rfl⟩ := ok
      exact inv
    · cases hLook : s.arena.live.lookup tk.key.index with
      | none => simp [hLook] at ok
      | some blk =>
        cases blk with
        | sender _ => simp [hLook] at ok
        | receiver _ _ => simp [hLook] at ok
        | middleware m =>
          simp only [hLook] at ok
          split at ok; · contradiction
          simp only [Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨-, rfl⟩ := ok
          exact collect_budget s tk m call inv credit hMem

/-- Acquisition requires checked receiver entry and covers both backing partitions. -/
theorem budget_invariant_receive (s s' : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (optId : Option Nat) (inv : withinBudget s)
    (ok : receiveBudgeted s i push ev = .ok (optId, s')) :
    withinBudget s' ∧ receiveStatus s push = .ok := by
  dsimp only [receiveBudgeted, receiveStep] at ok
  split at ok <;> try contradiction
  rename_i status
  split at ok <;> try contradiction
  rename_i credit
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i a' recv
  cases ok
  exact ⟨receive_within_budget s i push ev optId a' inv (Nat.lt_of_not_ge credit) recv,
    by simpa using status⟩

/-- An admitted sender on a known route cannot exceed its allocation count. -/
theorem allocate_refused_at_sender_limit (s : BudgetedArena) (m : Message)
    (sender : s.handle.direction.hasSender) (known : Owned.routeKnown s.handle.core s.arena)
    (full : liveSenders s ≥ s.budget.senderLimit) :
    allocateBudgeted s m = .error .senderBudgetExhausted := by
  simp [allocateBudgeted, sender, known, full]

/-- Entry failures take precedence over exhaustion of receiver credit. -/
theorem receive_refused_at_receiver_limit (s : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (ready : receiveStatus s push = .ok)
    (full : chargedReceivers s ≥ s.budget.receiverLimit) :
    receiveBudgeted s i push ev = .error .receiverBudgetExhausted := by
  simp [receiveBudgeted, receiveStep, ready, full]

/-- Admission reserves one transport stride per ticket in the committed fan-out,
including deliveries that survive a lost acknowledgement. -/
theorem send_reserves_copies (s : BudgetedArena) (id : Nat) (ev : Signal)
    (inv : withinBudget s) :
    let next := (sendBudgeted s id ev).2
    next.arena.port.queued.length + chargedReceivers next ≤ next.handle.core.route.slots :=
  (budget_invariant_send s id ev inv).2.2.2.2.1

/-- A valid FIFO head and a free receiver credit suffice on every fault-free pull.
No assumption about the capacity of the successor or the result of a receive is needed. -/
theorem queued_pull_progress (s : BudgetedArena) (i : Nat) (t : Ticket) (m : Message)
    (inv : withinBudget s) (status : receiveStatus s false = .ok)
    (credit : chargedReceivers s < s.budget.receiverLimit)
    (target : i ∈ s.handle.core.route.receivers)
    (head : (s.arena.port.queue i).head? = some t)
    (block : s.arena.live.lookup t.key.index = some (.middleware m))
    (issued : t.key.index < s.arena.next) (route : t.key.route = s.handle.core.route.number)
    (valid : s.handle.core.route.accepts m) :
    ∃ next, receiveBudgeted s i false = .ok (some s.arena.next, next) ∧
      next.arena.port.queued = s.arena.port.queued.erase t ∧
      Owned.read next.arena s.arena.next = some m ∧ withinBudget next := by
  have mem := (List.mem_filter.mp (List.mem_of_mem_head? head)).1
  let port := { s.arena.port with
    queued := s.arena.port.queued.erase t, held := t :: s.arena.port.held, running := none }
  let a := copyTo { s.arena with port } t.key.index m (.receiver m t)
  let next := { s with arena := collect a }
  have fits : withinBudget next := collect_budget s t m none inv credit mem
  have entry := status
  simp only [receiveStatus, ProfileHandle.receiveStatus, routeKnown, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at entry
  split at entry <;> try contradiction
  rename_i known
  split at entry <;> try contradiction
  split at entry <;> try contradiction
  rename_i offered
  split at entry <;> try contradiction
  rename_i selected
  simp at known offered selected
  have take : takeNext s.handle.core s.arena.port i false .normal = .ok (some t, port) := by
    simp [takeNext, known.1, target, offered, selected, head, port]
  have recv : Owned.receive s.handle.core s.arena i false = .ok (some s.arena.next, collect a) := by
    simp [Owned.receive, known.1.2, take, Bind.bind, Except.bind, block, Nat.not_le.mpr issued,
      route, valid, a, pure, Except.pure]
  refine ⟨next, ?_, rfl, ?_, fits⟩
  · simp only [receiveBudgeted, receiveStep, status, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.not_le.mpr credit, recv]
    rfl
  · simp [Owned.read, next, collect, a, copyTo, port, guard]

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

private theorem lookup_erase_self {α : Type} (xs : List (Nat × α)) (id : Nat) :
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
    (hBound : s.arena.bound = some s.handle.core.route)
    (hLook : s.arena.live.lookup id = some (.receiver m t))
    (hDrop : drop s.handle.core s.arena.port t = some p') :
    ∃ s', releaseBudgeted s id = .ok s' ∧
      Owned.read s'.arena id = none ∧
      s'.arena.port = p' ∧
      t ∈ p'.pending ∧
      withinBudget s' := by
  have hCov := budget_return_covers_receivers s
  have hDec := filter_erase_receiver_dec s.arena.live id m t hLook
  obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique, fresh⟩ := inv
  have hRecPos : 1 ≤ liveReceivers s := by
    unfold liveReceivers
    exact Nat.le_trans (Nat.le_add_left 1 _) hDec
  have hRoom : s.pendingReturns.length < s.budget.returnLimit := by
    simp only [chargedReceivers] at hRec
    omega
  have hRev : Owned.revoke s.handle.core s.arena id =
      some (t, { Owned.erase s.arena id with port := p' }) := by
    simp [Owned.revoke, hLook, hBound, hDrop, guard]
  have hQueue : p'.queued = s.arena.port.queued := by
    unfold drop at hDrop
    split at hDrop <;> try contradiction
    cases hDrop
    rfl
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
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · have sub := filter_sublist_len_le s.arena.live (·.1 != id)
        (fun e => match e.2 with | .middleware _ => true | _ => false)
      simp only [transportSlots, middlewareIds, List.length_map, chargedReceivers,
        liveReceivers, s', Owned.erase,
        List.length_cons] at hSlots ⊢
      have up := Nat.add_le_add sub (Nat.add_le_add_right
        (Nat.add_le_add_right hDec s.pendingReturns.length) s.forgottenOwners.length)
      rw [← Nat.add_assoc _ s.pendingReturns.length 1, Nat.add_right_comm _ _ 1]
      exact Nat.le_trans up hSlots
    · simp only [reservedSlots, chargedReceivers, liveReceivers, s', Owned.erase, hQueue,
        List.length_cons] at hReserved ⊢
      rw [← Nat.add_assoc _ s.pendingReturns.length 1, Nat.add_right_comm _ _ 1]
      exact Nat.le_trans (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.add_le_add_right hDec _) _) _) hReserved
    · exact ((List.filter_sublist.filter _).map Prod.fst).nodup unique
    · intro x hx
      exact fresh x (((List.filter_sublist.filter _).map Prod.fst).subset hx)

/-- Forgetting a live receiver owner revokes read access while preserving
its permanent charge against `receiverLimit` and preserving `withinBudget`. -/
theorem forgotten_stays_charged (s s' : BudgetedArena) (id : Nat)
    (inv : withinBudget s) (ok : forgetOwner s id = .ok s') :
    s'.forgottenOwners = id :: s.forgottenOwners ∧
    s'.pendingReturns = s.pendingReturns ∧
    Owned.read s'.arena id = none ∧
    withinBudget s' := by
  unfold forgetOwner at ok
  split at ok <;> try contradiction
  cases hLook : s.arena.live.lookup id with
  | none => simp [hLook] at ok
  | some blk =>
    cases blk with
    | sender _ => simp [hLook] at ok
    | middleware _ => simp [hLook] at ok
    | receiver m t =>
      simp only [hLook] at ok
      split at ok <;> try contradiction
      simp only [Except.ok.injEq] at ok
      subst ok
      have hDec := filter_erase_receiver_dec s.arena.live id m t hLook
      obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique, fresh⟩ := inv
      refine ⟨rfl, rfl, ?_, ?_, ?_, hRet, ?_, ?_, ?_, ?_⟩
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

      · have sub := filter_sublist_len_le s.arena.live (·.1 != id)
          (fun e => match e.2 with | .middleware _ => true | _ => false)
        simp only [transportSlots, middlewareIds, List.length_map, chargedReceivers,
          liveReceivers, Owned.erase,
          List.length_cons] at hSlots ⊢
        have up := Nat.add_le_add sub (Nat.add_le_add_right
          (Nat.add_le_add_right hDec s.pendingReturns.length) s.forgottenOwners.length)
        rw [← Nat.add_assoc _ s.forgottenOwners.length 1, Nat.add_right_comm _ _ 1,
          Nat.add_right_comm _ s.pendingReturns.length 1]
        exact Nat.le_trans up hSlots
      · simp only [reservedSlots, chargedReceivers, liveReceivers, Owned.erase,
          List.length_cons] at hReserved ⊢
        rw [← Nat.add_assoc _ s.forgottenOwners.length 1, Nat.add_right_comm _ _ 1,
          Nat.add_right_comm _ s.pendingReturns.length 1]
        exact Nat.le_trans (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.add_le_add_right hDec _) _) _) hReserved
      · exact ((List.filter_sublist.filter _).map Prod.fst).nodup unique
      · intro x hx
        exact fresh x (((List.filter_sublist.filter _).map Prod.fst).subset hx)

/-- Neither successful nor failed submission can emit a release event. -/
theorem send_not_counted (s : BudgetedArena) (id : Nat) (ev : Signal) :
    (sendBudgeted s id ev).2.releases = s.releases := by
  dsimp only [sendBudgeted]
  repeat' first | rfl | split

/-- A return request is not a completed release. -/
theorem release_not_counted (s t : BudgetedArena) (id : Nat)
    (ok : releaseBudgeted s id = .ok t) :
    t.releases = s.releases ∧ t.observations = s.observations := by
  unfold releaseBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl, rfl⟩

/-- Cleanup consumes the pending generation and emits both observations just once. -/
theorem complete_return_records_observation (s s' : BudgetedArena) (id : Nat)
    (ok : completeReturn s id = .ok s') :
    s'.completedReturns = id :: s.completedReturns ∧
    s'.forgottenOwners = s.forgottenOwners ∧
    s'.releases.element = s.releases.element + 1 ∧
    s'.releases.binding = s.releases.binding + 1 ∧
    (∃ t, s.pendingReturns.lookup id = some t ∧
      s'.observations = ZeroCopy.observeRelease (id, t) true :: s.observations) ∧
    (completeReturn s' id).isOk = false := by
  unfold completeReturn at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i t found
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl, rfl, rfl, rfl, ⟨t, found, rfl⟩, ?_⟩
  unfold completeReturn
  split
  · rfl
  · dsimp only
    rw [lookup_erase_self]
    rfl

/-- A completion frees a pending charge, leaves live blocks untouched and cannot
invalidate the simultaneous byte bound. -/
theorem completion_preserves_bounds (s t : BudgetedArena) (id : Nat)
    (inv : withinBudget s) (ok : completeReturn s id = .ok t) :
    withinBudget t ∧ t.handle = s.handle := by
  unfold completeReturn at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i a cleanup
  cases ok
  have same : a.live = s.arena.live ∧ a.port.queued = s.arena.port.queued ∧
      a.next = s.arena.next := by
    simp only [completeDeferred, Bind.bind, Option.bind, pure, guard] at cleanup
    split at cleanup <;> try contradiction
    split at cleanup <;> try contradiction
    rename_i done hd
    cases cleanup
    refine ⟨rfl, ?_, rfl⟩
    unfold UPProtocol.Transport.cleanup at hd
    split at hd <;> try contradiction
    cases hd
    rfl
  have le := List.length_filter_le (fun e : Nat × Ticket => e.1 != id) s.pendingReturns
  refine ⟨?_, rfl⟩
  simp only [withinBudget, reservedSlots, transportSlots, middlewareIds, chargedReceivers,
    liveReceivers, liveSenders, same.1, same.2.1, same.2.2] at inv ⊢
  refine ⟨inv.1, ?_, ?_, ?_, ?_, inv.2.2.2.2.2⟩ <;> omega

/- Loss of acknowledgement keeps both the committed copy and the retry sender.
The sender cannot spend a second allocation credit. -/


/- A foreign bound route is unknown even if both queues are empty. -/


/-! ### Owner identity distinctness -/

/-- Owner identities that a budgeted arena tracks: live arena blocks, pending deferred
returns and forgotten owners, in that order. -/
def ownerIds (s : BudgetedArena) : List Nat :=
  s.arena.live.map Prod.fst ++ (s.pendingReturns.map Prod.fst ++ s.forgottenOwners)

/-- Identity invariant beside `withinBudget`, which only requires distinct middleware
identities. No tracked identity occurs twice and every tracked identity was issued, so the
next one is fresh. Under it, one release, forget or completion discharges exactly one
charge. -/
def idsDistinct (s : BudgetedArena) : Prop :=
  (ownerIds s).Nodup ∧ ∀ x ∈ ownerIds s, x < s.arena.next

/-- One neutral arena step keeps a sublist of the live identities, possibly after issuing
the next one first. -/
private def FreshStep (a a' : Arena) : Prop :=
  a.next ≤ a'.next ∧
    ((a'.live.map Prod.fst).Sublist (a.live.map Prod.fst) ∨
      ((a'.live.map Prod.fst).Sublist (a.next :: a.live.map Prod.fst) ∧ a.next < a'.next))

private theorem fresh_refl (a : Arena) : FreshStep a a :=
  ⟨Nat.le_refl _, .inl (List.Sublist.refl _)⟩

private theorem fresh_arena (s : BudgetedArena) (a' : Arena) (inv : idsDistinct s)
    (step : FreshStep s.arena a') : idsDistinct { s with arena := a' } := by
  obtain ⟨nd, lt⟩ := inv
  obtain ⟨le, sub⟩ := step
  unfold ownerIds at nd lt
  unfold idsDistinct ownerIds
  dsimp only
  rcases sub with sub | ⟨sub, fresh⟩
  · refine ⟨nd.sublist (sub.append (List.Sublist.refl _)), fun x mem => ?_⟩
    exact Nat.lt_of_lt_of_le (lt x ((sub.append (List.Sublist.refl _)).subset mem)) le
  · have notMem : s.arena.next ∉ s.arena.live.map Prod.fst ++
        (s.pendingReturns.map Prod.fst ++ s.forgottenOwners) :=
      fun mem => Nat.lt_irrefl _ (lt _ mem)
    have big : (s.arena.next :: (s.arena.live.map Prod.fst ++
        (s.pendingReturns.map Prod.fst ++ s.forgottenOwners))).Nodup :=
      List.nodup_cons.mpr ⟨notMem, nd⟩
    have sub' := sub.append (List.Sublist.refl
      (s.pendingReturns.map Prod.fst ++ s.forgottenOwners))
    refine ⟨big.sublist sub', fun x mem => ?_⟩
    rcases List.mem_cons.mp (sub'.subset mem) with eq | old
    · exact eq ▸ fresh
    · exact Nat.lt_of_lt_of_le (lt x old) le

private theorem erase_sub (a : Arena) (id : Nat) :
    ((Owned.erase a id).live.map Prod.fst).Sublist (a.live.map Prod.fst) :=
  (List.filter_sublist).map _

private theorem allocate_fresh (h : Handle) (a a' : Arena) (m : Message) (id : Nat)
    (ok : Owned.allocate h a m = some (id, a')) : FreshStep a a' := by
  unfold Owned.allocate at ok
  simp only [bind, Option.bind, guard, pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨-, rfl⟩ := ok
  exact ⟨Nat.le_succ _, .inr ⟨by simp, Nat.lt_succ_self _⟩⟩

private theorem send_fresh (h : Handle) (a : Arena) (id : Nat) (ev : Signal) :
    FreshStep a (Owned.send h a id ev).2 := by
  unfold Owned.send
  split
  · exact fresh_refl a
  split
  · split
    · exact fresh_refl a
    dsimp only
    split
    · exact fresh_refl a
    dsimp only
    split
    · exact ⟨Nat.le_succ _, .inr ⟨(List.filter_sublist.trans List.filter_sublist).map Prod.fst,
        Nat.lt_succ_self _⟩⟩
    · exact ⟨Nat.le_succ _, .inr ⟨List.filter_sublist.map Prod.fst, Nat.lt_succ_self _⟩⟩
  · exact fresh_refl a

private theorem receive_fresh (h : Handle) (a a' : Arena) (i : Nat) (push : Bool) (ev : Signal)
    (r : Option Nat) (ok : Owned.receive h a i push ev = .ok (r, a')) : FreshStep a a' := by
  unfold Owned.receive at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok <;> try contradiction
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨-, rfl⟩ := ok
    exact ⟨Nat.le_succ _, .inr ⟨List.filter_sublist.map Prod.fst, Nat.lt_succ_self _⟩⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨-, rfl⟩ := ok
    exact fresh_refl a

private theorem revoke_live (h : Handle) (a a' : Arena) (id : Nat) (t : Ticket)
    (ok : Owned.revoke h a id = some (t, a')) :
    a'.live = a.live.filter (·.1 != id) ∧ a'.next = a.next ∧
      ∃ m t', a.live.lookup id = some (.receiver m t') := by
  unfold Owned.revoke at ok
  simp only [bind, Option.bind, guard, pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i m t' found _ _ _ _ _ _ _ _
  simp only [Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨-, rfl⟩ := ok
  exact ⟨rfl, rfl, m, t', found⟩

private theorem completeDeferred_live (h : Handle) (a a' : Arena) (t : Ticket)
    (ok : Owned.completeDeferred h a t = some a') :
    a'.live = a.live ∧ a'.next = a.next := by
  unfold Owned.completeDeferred at ok
  simp only [bind, Option.bind, guard, pure] at ok
  repeat' split at ok <;> try contradiction
  simp only [Option.some.injEq] at ok
  subst ok
  exact ⟨rfl, rfl⟩

private theorem mem_of_lookup {α : Type} (xs : List (Nat × α)) (id : Nat) (b : α)
    (found : xs.lookup id = some b) : id ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp at found
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    by_cases hk : id = k
    · simp [hk]
    · simp only [List.lookup_cons, beq_false_of_ne hk] at found
      exact List.mem_cons_of_mem _ (ih found)

private theorem filter_map_fst {α : Type} (xs : List (Nat × α)) (id : Nat) :
    (xs.filter (·.1 != id)).map Prod.fst = (xs.map Prod.fst).filter (· != id) := by
  rw [List.filter_map]
  rfl

private theorem perm_reinsert (L Q : List Nat) (id : Nat) (mem : id ∈ L) (nd : L.Nodup) :
    (L.filter (· != id) ++ id :: Q).Perm (L ++ Q) := by
  rw [← nd.erase_eq_filter]
  exact List.perm_middle.trans ((List.perm_cons_erase mem).symm.append_right Q)

private theorem distinct_of_perm (s s' : BudgetedArena) (inv : idsDistinct s)
    (perm : (ownerIds s').Perm (ownerIds s)) (next : s'.arena.next = s.arena.next) :
    idsDistinct s' :=
  ⟨perm.nodup_iff.mpr inv.1, fun x mem => next ▸ inv.2 x (perm.mem_iff.mp mem)⟩

/-- `initBudgeted` tracks no identity yet. -/
theorem init_ids_distinct (h : ProfileHandle) (b : OwnedBudget) (s : BudgetedArena)
    (ok : initBudgeted h b = .ok s) : idsDistinct s := by
  unfold initBudgeted at ok
  split at ok
  · cases ok
    simp [idsDistinct, ownerIds]
  · split at ok <;> contradiction

/-- A sender allocation issues the next identity, never a tracked one. -/
theorem ids_distinct_allocate (s s' : BudgetedArena) (m : Message) (id : Nat)
    (inv : idsDistinct s) (ok : allocateBudgeted s m = .ok (id, s')) : idsDistinct s' := by
  unfold allocateBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i a' alloc
  cases ok
  exact fresh_arena s _ inv (allocate_fresh _ _ _ _ _ alloc)

/-- Every send outcome, accepted, refused or rolled back, keeps the invariant. -/
theorem ids_distinct_send (s : BudgetedArena) (id : Nat) (ev : Signal) (inv : idsDistinct s) :
    idsDistinct (sendBudgeted s id ev).2 := by
  unfold sendBudgeted
  split
  · exact inv
  split
  · exact inv
  split
  · split
    · exact inv
    split
    · exact inv
    exact fresh_arena s _ inv (send_fresh _ _ _ _)
  · exact inv

/-- A receive attempt gives the received copy the next identity. -/
theorem ids_distinct_receive (s s' : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal)
    (r : Option Nat) (inv : idsDistinct s) (ok : (receiveStep s i push ev).2 = .ok (r, s')) :
    idsDistinct s' := by
  unfold receiveStep at ok
  dsimp only at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  dsimp only at ok
  split at ok
  · simp at ok
  rename_i r0 a' recv
  cases ok
  exact fresh_arena s _ inv (receive_fresh _ _ _ _ _ _ _ recv)

/-- A release moves the one live identity to the pending list. -/
theorem ids_distinct_release (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : releaseBudgeted s id = .ok s') :
    idsDistinct s' ∧ (ownerIds s').Perm (ownerIds s) := by
  unfold releaseBudgeted at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i t a' rev
  cases ok
  obtain ⟨live, next, m, t', found⟩ := revoke_live _ _ _ _ _ rev
  have ndL : (s.arena.live.map Prod.fst).Nodup := inv.1.sublist (List.sublist_append_left _ _)
  refine (fun perm => ⟨distinct_of_perm s _ inv perm next, perm⟩) ?_
  unfold ownerIds
  dsimp only
  rw [live, filter_map_fst]
  exact perm_reinsert _ _ id (mem_of_lookup _ _ _ found) ndL

/-- Forgetting moves the one live identity to the forgotten list. -/
theorem ids_distinct_forget (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : forgetOwner s id = .ok s') :
    idsDistinct s' ∧ (ownerIds s').Perm (ownerIds s) := by
  unfold forgetOwner at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i m t found
  split at ok <;> try contradiction
  cases ok
  have ndL : (s.arena.live.map Prod.fst).Nodup := inv.1.sublist (List.sublist_append_left _ _)
  refine (fun perm => ⟨distinct_of_perm s _ inv perm rfl, perm⟩) ?_
  unfold ownerIds Owned.erase
  dsimp only
  rw [filter_map_fst]
  exact (List.perm_middle.append_left _).trans
    (perm_reinsert _ _ id (mem_of_lookup _ _ _ found) ndL)

/-- Completing a return drops one pending identity and touches no live block. -/
theorem ids_distinct_complete (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : completeReturn s id = .ok s') : idsDistinct s' := by
  unfold completeReturn at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i a' done
  cases ok
  obtain ⟨live, next⟩ := completeDeferred_live _ _ _ _ done
  refine (fun sub => ⟨inv.1.sublist sub, fun x mem => next ▸ inv.2 x (sub.subset mem)⟩) ?_
  unfold ownerIds
  dsimp only
  rw [live]
  exact ((List.filter_sublist.map Prod.fst).append_right _).append_left _

private theorem filter_ne_length {α : Type} (xs : List (Nat × α)) (id : Nat)
    (nd : (xs.map Prod.fst).Nodup) (mem : id ∈ xs.map Prod.fst) :
    (xs.filter (·.1 != id)).length + 1 = xs.length := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases hk : k = id
    · subst hk
      have keep : xs.filter (·.1 != k) = xs := List.filter_eq_self.mpr fun e me => by
        have : e.1 ≠ k := fun eq => nd.1 (eq ▸ List.mem_map_of_mem me)
        simpa using this
      simp [keep]
    · have tail : id ∈ xs.map Prod.fst := by
        rcases List.mem_cons.mp mem with eq | old
        · exact absurd eq.symm hk
        · exact old
      have hkeep : (k != id) = true := bne_iff_ne.mpr hk
      simp only [List.filter_cons, hkeep, ↓reduceIte, List.length_cons]
      have := ih nd.2 tail
      omega

private theorem filter_erase_receiver_eq (xs : List (Nat × Block)) (id : Nat) (m : Message)
    (t : Ticket) (nd : (xs.map Prod.fst).Nodup) (hLook : xs.lookup id = some (.receiver m t)) :
    let isRec := fun e : Nat × Block => match e.2 with | .receiver _ _ => true | _ => false
    ((xs.filter (·.1 != id)).filter isRec).length + 1 = (xs.filter isRec).length := by
  dsimp only
  induction xs with
  | nil => simp at hLook
  | cons x xs ih =>
    rcases x with ⟨k, blk⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases hk : id = k
    · subst hk
      simp only [List.lookup_cons_self, Option.some.injEq] at hLook
      subst hLook
      have keep : xs.filter (·.1 != id) = xs := List.filter_eq_self.mpr fun e me => by
        have : e.1 ≠ id := fun eq => nd.1 (eq ▸ List.mem_map_of_mem me)
        simpa using this
      simp [keep]
    · simp only [List.lookup_cons, beq_false_of_ne hk] at hLook
      have hkeep : (k != id) = true := bne_iff_ne.mpr (Ne.symm hk)
      have hih := ih nd.2 hLook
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

/-- Under distinct identities a release moves exactly one charge from a live receiver to the
pending returns. The receiver charge total is conserved. -/
theorem release_conserves_charge (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : releaseBudgeted s id = .ok s') :
    liveReceivers s' + 1 = liveReceivers s ∧
      s'.pendingReturns.length = s.pendingReturns.length + 1 ∧
      s'.forgottenOwners = s.forgottenOwners ∧ chargedReceivers s' = chargedReceivers s := by
  unfold releaseBudgeted at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i t a' rev
  have shape : s'.arena = a' ∧ s'.pendingReturns = (id, t) :: s.pendingReturns ∧
      s'.forgottenOwners = s.forgottenOwners := by
    cases ok
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ha, hp, hf⟩ := shape
  obtain ⟨live, -, m, t', found⟩ := revoke_live _ _ _ _ _ rev
  have ndL : (s.arena.live.map Prod.fst).Nodup := inv.1.sublist (List.sublist_append_left _ _)
  have g1 : liveReceivers s' + 1 = liveReceivers s := by
    unfold liveReceivers
    rw [ha, live]
    exact filter_erase_receiver_eq _ id m t' ndL found
  refine ⟨g1, by rw [hp, List.length_cons], hf, ?_⟩
  unfold chargedReceivers
  rw [hp, hf, List.length_cons]
  omega

/-- Under distinct identities forgetting moves exactly one charge from a live receiver to the
forgotten owners. The receiver charge total is conserved. -/
theorem forget_conserves_charge (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : forgetOwner s id = .ok s') :
    liveReceivers s' + 1 = liveReceivers s ∧ s'.pendingReturns = s.pendingReturns ∧
      s'.forgottenOwners.length = s.forgottenOwners.length + 1 ∧
      chargedReceivers s' = chargedReceivers s := by
  unfold forgetOwner at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i m t found
  split at ok <;> try contradiction
  have shape : s'.arena = Owned.erase s.arena id ∧ s'.pendingReturns = s.pendingReturns ∧
      s'.forgottenOwners = id :: s.forgottenOwners := by
    cases ok
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ha, hp, hf⟩ := shape
  have ndL : (s.arena.live.map Prod.fst).Nodup := inv.1.sublist (List.sublist_append_left _ _)
  have g1 : liveReceivers s' + 1 = liveReceivers s := by
    unfold liveReceivers
    rw [ha]
    exact filter_erase_receiver_eq _ id m t ndL found
  refine ⟨g1, hp, by rw [hf, List.length_cons], ?_⟩
  unfold chargedReceivers
  rw [hp, hf, List.length_cons]
  omega

/-- Under distinct identities a completed return frees exactly one pending charge and leaves
every live block and forgotten owner charged. -/
theorem complete_frees_one_charge (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : completeReturn s id = .ok s') :
    liveReceivers s' = liveReceivers s ∧ s'.pendingReturns.length + 1 = s.pendingReturns.length ∧
      s'.forgottenOwners = s.forgottenOwners ∧ chargedReceivers s' + 1 = chargedReceivers s := by
  unfold completeReturn at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i t found
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i a' done
  have shape : s'.arena = a' ∧ s'.pendingReturns = s.pendingReturns.filter (·.1 != id) ∧
      s'.forgottenOwners = s.forgottenOwners := by
    cases ok
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ha, hp, hf⟩ := shape
  obtain ⟨live, -⟩ := completeDeferred_live _ _ _ _ done
  have ndP : (s.pendingReturns.map Prod.fst).Nodup :=
    (inv.1.sublist (List.sublist_append_right _ _)).sublist (List.sublist_append_left _ _)
  have one := filter_ne_length _ id ndP (mem_of_lookup _ _ _ found)
  have g1 : liveReceivers s' = liveReceivers s := by
    unfold liveReceivers
    rw [ha, live]
  refine ⟨g1, by rw [hp]; exact one, hf, ?_⟩
  unfold chargedReceivers
  rw [hp, hf, g1]
  omega

/-! ### A receive charge only lands on a route-bound arena -/

/-- Setup binds the arena to the admitted route, receive-only profiles included. -/
theorem init_binds_route (h : ProfileHandle) (b : OwnedBudget) (s : BudgetedArena)
    (ok : initBudgeted h b = .ok s) : s.arena.bound = some h.core.route := by
  unfold initBudgeted at ok
  split at ok
  · cases ok
    rfl
  · split at ok <;> contradiction

/-- An arena that is not bound to this exact route is unknown, before any credit test and
without any charge. -/
theorem receive_unbound_not_found (s : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal)
    (unbound : s.arena.bound ≠ some s.handle.core.route) :
    receiveStatus s push = .notFound ∧
      receiveStep s i push ev = (0, .error (.transportError .notFound)) ∧
      receiveBudgeted s i push ev = .error (.transportError .notFound) := by
  have hs : receiveStatus s push = .notFound := by
    simp [receiveStatus, unbound]
  refine ⟨hs, ?_, ?_⟩
  · simp [receiveStep, hs]
  · simp [receiveBudgeted, receiveStep, hs]

/-- Every admitted receive started on an arena bound to this exact route. -/
theorem receive_ok_bound (s s' : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal)
    (id : Option Nat) (ok : receiveBudgeted s i push ev = .ok (id, s')) :
    s.arena.bound = some s.handle.core.route := by
  have st : receiveStatus s push = .ok := by
    dsimp only [receiveBudgeted, receiveStep] at ok
    split at ok <;> try contradiction
    simpa using ‹¬ receiveStatus s push ≠ .ok›
  by_cases hb : s.arena.bound = some s.handle.core.route
  · exact hb
  · rw [(receive_unbound_not_found s i push ev hb).1] at st
    cases st

/-! ### Unknown routes, running borrowed callbacks and sender abandonment -/

/-- On an unknown route (bound elsewhere, or torn down) both sender entries answer `NOT_FOUND`:
the allocation names it ahead of the sender budget and the message check, exactly as the send
does (`req~utransport-owned-unknown-route-send-not-found~1`). -/
theorem allocate_unknown_route_not_found (s : BudgetedArena) (m : Message) (id : Nat)
    (ev : Signal) (sender : s.handle.direction.hasSender = true)
    (unknown : Owned.routeKnown s.handle.core s.arena = false) :
    allocateBudgeted s m = .error (.transportError .notFound) ∧
    (sendBudgeted s id ev).1 = .notFound := by
  simp [allocateBudgeted, sendBudgeted, sender, unknown]

/-- The direction preflight is the one refusal ahead of the unknown route, on both sender
entries and whatever the route's state is. -/
theorem receive_only_sender_entries (s : BudgetedArena) (m : Message) (id : Nat) (ev : Signal)
    (receiveOnly : s.handle.direction.hasSender = false) :
    allocateBudgeted s m = .error (.transportError .failedPrecondition) ∧
    (sendBudgeted s id ev).1 = .failedPrecondition := by
  simp [allocateBudgeted, sendBudgeted, receiveOnly]

/-- Every sender allocation was made by a sender-capable handle on a known route. -/
theorem allocated_route_known (s s' : BudgetedArena) (m : Message) (id : Nat)
    (ok : allocateBudgeted s m = .ok (id, s')) :
    s.handle.direction.hasSender = true ∧ Owned.routeKnown s.handle.core s.arena = true := by
  unfold allocateBudgeted at ok
  split at ok <;> try contradiction
  rename_i sender
  split at ok <;> try contradiction
  rename_i known
  exact ⟨by simpa using sender, by simpa using known⟩

/-- A frame that a running borrowed callback holds cannot be forgotten. The refusal is the
neutral drop barrier's `FAILED_PRECONDITION`, and the neutral `drop` refuses the same ticket
(`req~sdk-owned-frame-receive-borrowed-not-kept~1`). -/
theorem forget_running_borrowed_refused (s : BudgetedArena) (id : Nat) (m : Message)
    (t : Ticket) (bound : s.arena.bound = some s.handle.core.route)
    (found : s.arena.live.lookup id = some (.receiver m t))
    (borrowed : s.handle.core.route.delivery = .borrowed)
    (running : s.arena.port.running.any (·.ticket == t) = true) :
    forgetOwner s id = .error (.transportError .failedPrecondition) ∧
    Transport.drop s.handle.core s.arena.port t = none := by
  constructor
  · simp [forgetOwner, bound, found, borrowed, running]
  · simp [Transport.drop, borrowed, running]

/-- A forgotten owner was a live receiver block that no running borrowed callback held. -/
theorem forgotten_not_running_borrowed (s s' : BudgetedArena) (id : Nat)
    (ok : forgetOwner s id = .ok s') :
    ∃ m t, s.arena.live.lookup id = some (.receiver m t) ∧
      (s.handle.core.route.delivery == .borrowed &&
        s.arena.port.running.any (·.ticket == t)) = false ∧
      s'.arena = Owned.erase s.arena id ∧ s'.handle = s.handle := by
  unfold forgetOwner at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i m t found
  split at ok <;> try contradiction
  rename_i idle
  cases ok
  exact ⟨m, t, found, by simpa using idle, rfl, rfl⟩

/-- The permanent charge of a forgotten owner stays backed by a held ticket when the running
callback returns: the callback's return ends only its own borrowed frame, which `forgetOwner`
refused. The physical ledger and the budget therefore cannot drift apart
(`req~utransport-owned-push-borrowed-valid~1`). -/
theorem forgotten_charge_survives_return (s s' : BudgetedArena) (id : Nat)
    (ok : forgetOwner s id = .ok s') :
    ∃ m t, s.arena.live.lookup id = some (.receiver m t) ∧
      (t ∈ s.arena.port.held → t ∈ (Owned.returned s'.handle.core s'.arena).port.held) := by
  obtain ⟨m, t, found, idle, arena, handle⟩ := forgotten_not_running_borrowed s s' id ok
  refine ⟨m, t, found, fun held => ?_⟩
  rw [arena, handle]
  unfold Owned.returned
  split
  · exact held
  · cases run : s.arena.port.running with
    | none =>
      simp only [Owned.erase, run]
      exact held
    | some c =>
      simp only [Owned.erase, run]
      cases mode : (s.handle.core.route.delivery == Delivery.borrowed) with
      | false =>
        simp only [finishCall, run, mode, Bool.false_eq_true, ↓reduceIte]
        exact held
      | true =>
        have other : c.ticket ≠ t := by
          intro same
          simp [mode, run, same] at idle
        have kept : t ∈ s.arena.port.held.erase c.ticket :=
          (List.mem_erase_of_ne (Ne.symm other)).mpr held
        simp only [finishCall, run, mode, ↓reduceIte, cleanup]
        split <;> exact kept

private theorem filter_erase_sender_dec (xs : List (Nat × Block)) (id : Nat)
    (hLook : ∃ b, xs.lookup id = some (.sender b)) :
    let isSend := fun e : Nat × Block => match e.2 with | .sender _ => true | _ => false
    ((xs.filter (·.1 != id)).filter isSend).length + 1 ≤ (xs.filter isSend).length := by
  dsimp only
  obtain ⟨b, hLook⟩ := hLook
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
          (fun e : Nat × Block => match e.2 with | .sender _ => true | _ => false)
        omega
      · have hne : (id == k) = false := beq_false_of_ne hk
        simp only [List.lookup_cons, hne] at hLook
        have hkeep : (k != id) = true := bne_iff_ne.mpr (Ne.symm hk)
        have hih := ih hLook
        cases blk with
        | sender _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, List.length_cons] at hih ⊢
          omega
        | middleware _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          omega
        | receiver _ _ =>
          simp only [List.filter_cons, hkeep, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          omega

/-- Sender abandonment on an arena bound to another route is `NOT_FOUND`. -/
theorem release_sender_unbound_not_found (s : BudgetedArena) (id : Nat)
    (unbound : s.arena.bound ≠ some s.handle.core.route) :
    releaseSenderBudgeted s id = .error (.transportError .notFound) := by
  simp [releaseSenderBudgeted, unbound]

/-- Only a live sender block can be abandoned: every other identity, including a receiver
block, a middleware copy and an already released sender, is `FAILED_PRECONDITION`. -/
theorem release_sender_requires_sender (s : BudgetedArena) (id : Nat)
    (bound : s.arena.bound = some s.handle.core.route)
    (other : ∀ b, s.arena.live.lookup id ≠ some (.sender b)) :
    releaseSenderBudgeted s id = .error (.transportError .failedPrecondition) := by
  have gone : Owned.releaseSender s.handle.core s.arena id = none := by
    unfold Owned.releaseSender
    cases found : s.arena.live.lookup id with
    | none => rfl
    | some blk =>
      cases blk with
      | sender b => exact absurd found (other b)
      | middleware _ => rfl
      | receiver _ _ => rfl
  simp [releaseSenderBudgeted, bound, gone]

/-- Abandoning a live sender block erases exactly that identity, leaves the route port and
both receiver ledgers untouched, lowers the live sender count and keeps the budget invariant.
The released identity cannot be released twice. -/
theorem release_sender_restores_credit (s s' : BudgetedArena) (id : Nat)
    (inv : withinBudget s) (ok : releaseSenderBudgeted s id = .ok s') :
    (∃ b, s.arena.live.lookup id = some (.sender b)) ∧
    s'.arena = Owned.erase s.arena id ∧ s'.arena.port = s.arena.port ∧
    s'.pendingReturns = s.pendingReturns ∧ s'.forgottenOwners = s.forgottenOwners ∧
    liveSenders s' + 1 ≤ liveSenders s ∧ liveSenders s' < s'.budget.senderLimit ∧
    withinBudget s' ∧
    releaseSenderBudgeted s' id = .error (.transportError .failedPrecondition) := by
  unfold releaseSenderBudgeted at ok
  split at ok
  · contradiction
  rename_i isBound
  have bound : s.arena.bound = some s.handle.core.route := by simpa using isBound
  cases found : s.arena.live.lookup id with
  | none => simp [Owned.releaseSender, found] at ok
  | some blk =>
    cases blk with
    | middleware _ => simp [Owned.releaseSender, found] at ok
    | receiver _ _ => simp [Owned.releaseSender, found] at ok
    | sender b =>
      have erased : Owned.releaseSender s.handle.core s.arena id =
          some (Owned.erase s.arena id) := by
        simp [Owned.releaseSender, found, bound, guard, pure]
      simp only [erased, Except.ok.injEq] at ok
      subst ok
      have hDec := filter_erase_sender_dec s.arena.live id ⟨b, found⟩
      obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique, fresh⟩ := inv
      have fewer : liveSenders { s with arena := Owned.erase s.arena id } + 1 ≤
          liveSenders s := hDec
      have recv : liveReceivers { s with arena := Owned.erase s.arena id } ≤
          liveReceivers s := filter_sublist_len_le s.arena.live _ _
      have mids : (middlewareIds { s with arena := Owned.erase s.arena id }).length ≤
          (middlewareIds s).length := by
        simp only [middlewareIds, List.length_map, Owned.erase]
        exact filter_sublist_len_le s.arena.live _ _
      have charged : chargedReceivers { s with arena := Owned.erase s.arena id } ≤
          chargedReceivers s :=
        Nat.add_le_add_right (Nat.add_le_add_right recv _) _
      refine ⟨⟨b, rfl⟩, rfl, rfl, rfl, rfl, fewer, Nat.lt_of_lt_of_le fewer hSend,
        ⟨Nat.le_trans (Nat.le_of_succ_le fewer) hSend, Nat.le_trans charged hRec, hRet,
          Nat.le_trans (Nat.add_le_add mids charged) hSlots,
          Nat.le_trans (Nat.add_le_add_left charged _) hReserved,
          ((List.filter_sublist.filter _).map Prod.fst).nodup unique,
          fun x hx => fresh x (((List.filter_sublist.filter _).map Prod.fst).subset hx)⟩, ?_⟩
      apply release_sender_requires_sender
      · exact bound
      · intro other again
        have gone := lookup_erase_self s.arena.live id
        simp only [Owned.erase] at again
        rw [gone] at again
        cases again

/-- Sender abandonment keeps every tracked identity distinct and issued. -/
theorem ids_distinct_release_sender (s s' : BudgetedArena) (id : Nat) (inv : idsDistinct s)
    (ok : releaseSenderBudgeted s id = .ok s') : idsDistinct s' := by
  unfold releaseSenderBudgeted at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i a' released
  cases ok
  refine fresh_arena s _ inv ?_
  simp only [Owned.releaseSender, Bind.bind, Option.bind, guard, pure] at released
  split at released <;> try contradiction
  split at released <;> try contradiction
  cases released
  exact ⟨Nat.le_refl _, .inl (erase_sub _ _)⟩

/-- A forwarding reservation must be admitted and leave both partitions in budget. -/
theorem forward_allocation_checked (s t : BudgetedArena) (m : Message) (id : Nat)
    (inv : withinBudget s) (ok : allocateForwardBudgeted s m = .ok (id, t)) :
    s.handle.acceptsForward m ∧ t.handle = s.handle ∧ withinBudget t := by
  unfold allocateForwardBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i room
  split at ok <;> try contradiction
  rename_i accepted
  split at ok <;> try contradiction
  rename_i a' alloc
  cases ok
  exact ⟨by simpa only [Bool.not_eq_true', Bool.not_eq_false] using accepted, rfl,
    allocate_within_budget s m id a' inv (Nat.lt_of_not_ge room) alloc⟩

/-- Forwarding retains the typed path's direction, route and sender ceiling precedence. -/
theorem forward_allocation_limits (s : BudgetedArena) (m : Message)
    (sender : s.handle.direction.hasSender) (known : Owned.routeKnown s.handle.core s.arena)
    (full : liveSenders s ≥ s.budget.senderLimit) :
    allocateForwardBudgeted s m = .error .senderBudgetExhausted := by
  simp [allocateForwardBudgeted, sender, known, full]

/-- A receive-only profile cannot be used to originate or forward a frame. -/
theorem forward_receive_only (s : BudgetedArena) (m : Message) (id : Nat) (ev : Signal)
    (no : s.handle.direction.hasSender = false) :
    allocateForwardBudgeted s m = .error (.transportError .failedPrecondition) ∧
      sendForwardSpanBudgeted s id ev = (.failedPrecondition, s) := by
  simp [allocateForwardBudgeted, sendForwardSpanBudgeted, no]

/-- Successful forward submission rechecks the stored message and preserves the exact
binding successor, including its single copy record for a nonempty transfer. -/
theorem forward_submission_checked (s : BudgetedArena) (id : Nat) (ev : Signal)
    (inv : withinBudget s) (ok : (sendForwardSpanBudgeted s id ev).1 = .ok) :
    ∃ block, s.arena.live.lookup id = some (.sender block) ∧
      s.handle.acceptsForward block.message ∧
      (sendForwardSpanBudgeted s id ev).2.arena = (Owned.send s.handle.core s.arena id ev).2 ∧
      withinBudget (sendForwardSpanBudgeted s id ev).2 := by
  unfold sendForwardSpanBudgeted at ok ⊢
  split at ok <;> try contradiction
  rename_i dir
  split at ok <;> try contradiction
  rename_i known
  split at ok <;> try contradiction
  rename_i block found
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  rename_i room
  refine ⟨block, found, ?_, ?_⟩
  · revert good
    cases s.handle.acceptsForward block.message <;> simp
  · simp only [dir, known, good, room, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, send_within_budget s id ev inv fun hcond => ?_⟩
    have hgt : ¬ (plannedQueued s.handle.core.route s.arena.port + chargedReceivers s >
        s.handle.core.route.slots) := by
      intro h
      apply room
      simp only [hcond, Bool.true_and, decide_eq_true_eq]
      exact h
    omega

theorem foreign_return (s : BudgetedArena) (id : Nat) (complete : Bool)
    (foreign : s.arena.bound ≠ some s.handle.core.route) :
    returnBound s id complete = .error (.transportError .notFound) := by
  simp [returnBound, foreign]

theorem checked_delivery_budget (s q : BudgetedArena) (i n : Nat) (push : Bool)
    (ev : Signal) (id : Option Nat) (inv : withinBudget s)
    (hit : takeBudgeted s i push ev = (n, .ok (id, q))) :
    n = 1 ∧ withinBudget q := by
  simp only [takeBudgeted] at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
  rename_i credit
  split at hit
  · cases hit
  rename_i a' recv
  cases hit
  exact ⟨rfl, receiveChecked_within_budget s i push ev id a' inv (Nat.lt_of_not_ge credit) recv⟩

theorem delivery_denied (s : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (bad : receiveStatus s push ≠ .ok) :
    takeBudgeted s i push ev = (0, .error (.transportError (receiveStatus s push))) := by
  simp [takeBudgeted, bad]

theorem delivery_full (s : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (ok : receiveStatus s push = .ok)
    (full : chargedReceivers s ≥ s.budget.receiverLimit) :
    takeBudgeted s i push ev = (0, .error .receiverBudgetExhausted) := by
  simp [takeBudgeted, ok, full]

end UPProtocol.Profile.Transport.Owned
