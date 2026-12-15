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

/-- The write is checked against the same admitted profile retained by the successor. -/
theorem allocated_accepted (s s' : BudgetedArena) (m : Message) (id : Nat)
    (ok : allocateBudgeted s m = .ok (id, s')) :
    s.handle.acceptsSend m ∧ s'.handle = s.handle ∧ withinBudget s' := by
  unfold allocateBudgeted at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨by simpa using good, rfl, by assumption⟩

/-- Successful sender allocation preserves body and partition bounds. -/
theorem budget_invariant_allocate (s s' : BudgetedArena) (m : Message) (id : Nat)
    (ok : allocateBudgeted s m = .ok (id, s')) : withinBudget s' :=
  (allocated_accepted s s' m id ok).2.2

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
  exact ⟨block, found, by simpa using good⟩

/-- Failed acknowledgement may leave a queued copy and a live sender. Both are charged. -/
theorem budget_invariant_send (s : BudgetedArena) (id : Nat) (ev : Signal)
    (inv : withinBudget s) : withinBudget (sendBudgeted s id ev).2 := by
  unfold sendBudgeted
  split <;> try exact inv
  split <;> try exact inv
  split <;> try exact inv
  split <;> try exact inv
  dsimp only
  split <;> first | exact inv | assumption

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

/-- Acquisition requires checked receiver entry and covers both backing partitions. -/
theorem budget_invariant_receive (s s' : BudgetedArena) (i : Nat) (push : Bool)
    (ev : Signal) (optId : Option Nat)
    (ok : receiveBudgeted s i push ev = .ok (optId, s')) :
    withinBudget s' ∧ receiveStatus s push = .ok := by
  dsimp only [receiveBudgeted, receiveStep] at ok
  split at ok <;> try contradiction
  rename_i status
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption, by simpa using status⟩

/-- An admitted sender cannot exceed its allocation count. -/
theorem allocate_refused_at_sender_limit (s : BudgetedArena) (m : Message)
    (sender : s.handle.direction.hasSender) (full : liveSenders s ≥ s.budget.senderLimit) :
    allocateBudgeted s m = .error .senderBudgetExhausted := by
  simp [allocateBudgeted, sender, full]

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

private theorem collect_budget (s : BudgetedArena) (t : Ticket) (m : Message)
    (inv : withinBudget s) (credit : chargedReceivers s < s.budget.receiverLimit)
    (mem : t ∈ s.arena.port.queued) :
    let port := { s.arena.port with
      queued := s.arena.port.queued.erase t,
      held := t :: s.arena.port.held, running := none }
    let a := copyTo { s.arena with port } t.key.index m (.receiver m t)
    withinBudget { s with arena := collect a } := by
  intro port a
  let next := { s with arena := collect a }
  obtain ⟨send, _, ret, _, reserved, unique⟩ := inv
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
  refine ⟨Nat.le_trans sendLe send, Nat.le_trans ownerLe credit, ret, ?_, ?_, distinct⟩
  · change (middlewareIds next).length + chargedReceivers next ≤ s.handle.core.route.slots
    omega
  · change port.queued.length + chargedReceivers next ≤ s.handle.core.route.slots
    omega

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
  have fits : withinBudget next := collect_budget s t m inv credit mem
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
    simp [Owned.receive, known.2, take, Bind.bind, Except.bind, block, Nat.not_le.mpr issued,
      route, valid, a, pure, Except.pure]
  refine ⟨next, ?_, rfl, ?_, fits⟩
  · simp only [receiveBudgeted, receiveStep, status, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.not_le.mpr credit, recv]
    exact ite_eq_left fits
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
  obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique⟩ := inv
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
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
      simp only [hLook, Except.ok.injEq] at ok
      subst ok
      have hDec := filter_erase_receiver_dec s.arena.live id m t hLook
      obtain ⟨hSend, hRec, hRet, hSlots, hReserved, unique⟩ := inv
      refine ⟨rfl, rfl, ?_, ?_, ?_, hRet, ?_, ?_, ?_⟩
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
  have same : a.live = s.arena.live ∧ a.port.queued = s.arena.port.queued := by
    simp only [completeDeferred, Bind.bind, Option.bind, pure, guard] at cleanup
    split at cleanup <;> try contradiction
    split at cleanup <;> try contradiction
    rename_i done hd
    cases cleanup
    refine ⟨rfl, ?_⟩
    unfold UPProtocol.Transport.cleanup at hd
    split at hd <;> try contradiction
    cases hd
    rfl
  have le := List.length_filter_le (fun e : Nat × Ticket => e.1 != id) s.pendingReturns
  refine ⟨?_, rfl⟩
  simp only [withinBudget, reservedSlots, transportSlots, middlewareIds, chargedReceivers,
    liveReceivers, liveSenders, same.1, same.2] at inv ⊢
  refine ⟨inv.1, ?_, ?_, ?_, ?_, inv.2.2.2.2.2⟩ <;> omega

private def sampleRoute : Route :=
  { number := 10, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .owned,
    encoding := 1, maxBytes := 32, slots := 1, fixed := true }

private def sampleBudget : OwnedBudget :=
  { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 1,
    senderBackingBytes := 32 }

private def sample (payload : Option Bytes) : Message :=
  { id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩, source := sampleRoute.source,
    kind := .publish, encoding := payload.map fun _ => 1, payload }

private def trial (bytes : Nat) (separate : Bool) : Option BudgetedArena := do
  let ph ← admitProfileRoute .bidirectional sampleRoute
    { storage := .owned, backingBytes := bytes }
  (initBudgeted ph { sampleBudget with separateSenderArena := separate }).toOption

private def bothLive (bytes : Nat) (separate : Bool) : Bool :=
  (trial bytes separate).any fun s =>
    let m := sample (some (List.replicate 32 7))
    (allocateBudgeted s m).toOption.any fun (id, t) =>
      let (code, u) := sendBudgeted t id .normal
      code == .ok && (allocateBudgeted u m).toOption.any fun (_, v) =>
        liveSenders v == 1 && transportSlots v == 1 && decide (withinBudget v)

/-- One full queued copy plus a second full sender requires both reservations. -/
theorem backing_controls :
    (trial 32 false).isNone ∧ bothLive 64 false ∧ bothLive 32 true := by decide +kernel

/- Loss of acknowledgement keeps both the committed copy and the retry sender.
The sender cannot spend a second allocation credit. -/
#guard (trial 64 false).any fun s =>
  let m := sample (some (List.replicate 32 7))
  (allocateBudgeted s m).toOption.any fun (id, t) =>
    let (code, u) := sendBudgeted t id .ackLost
    code == .unknown && liveSenders u == 1 && transportSlots u == 1 &&
      u.arena.port.queued.length == 1 && (allocateBudgeted u m).toOption.isNone

private def lifecycle (payload : Option Bytes) : Bool :=
  (trial 64 false).any fun s =>
    (allocateBudgeted s (sample payload)).toOption.any fun (id, t) =>
      let (code, u) := sendBudgeted t id .normal
      code == .ok && (receiveBudgeted u 0 false).toOption.any fun (rid, v) =>
        rid.any fun owner =>
          (releaseBudgeted v owner).toOption.any fun d =>
            d.releases == {} && (completeReturn d owner).toOption.any fun done =>
              done.releases == ⟨1, 1⟩ && (completeReturn done owner).toOption.isNone &&
                chargedReceivers done == 0

/-- Logical payload size and presence never alter the fixed sender reservation. -/
theorem return_controls :
    lifecycle none ∧ lifecycle (some []) ∧ lifecycle (some [7, 6]) ∧
      lifecycle (some (List.replicate 32 7)) := by decide +kernel

private def directionControls : Bool :=
  let c : Capability := { storage := .owned, backingBytes := 64 }
  let msg := sample (some [7, 6])
  (admitProfileRoute .receive sampleRoute c).any fun rx =>
  (admitProfileRoute .bidirectional sampleRoute c (some 8)).any fun floor =>
  (admitProfileRoute .sendOnly sampleRoute c).any fun tx =>
  (admitProfileRoute .bidirectional { sampleRoute with storage := .zeroCopy }
    { c with storage := .zeroCopy }).any fun wrong =>
    (initBudgeted wrong sampleBudget).toOption.isNone &&
    (initBudgeted rx sampleBudget).toOption.isNone &&
    (initBudgeted tx { sampleBudget with receiverLimit := 0 }).toOption.any fun out =>
    (receiveBudgeted out 0 false).toOption.isNone &&
    (initBudgeted rx { sampleBudget with senderLimit := 0 }).toOption.any fun input =>
    (initBudgeted floor sampleBudget).toOption.any fun strict =>
    (Owned.allocate floor.core {} msg).any fun (id, blocks) =>
      (allocateBudgeted input msg).toOption.isNone &&
      (allocateBudgeted strict msg).toOption.isNone &&
      (sendBudgeted { input with arena := blocks } id .normal).1 == .failedPrecondition &&
      (sendBudgeted { strict with arena := blocks } id .normal).1 == .invalidArgument

#guard directionControls

/- A foreign bound route is unknown even if both queues are empty. -/
#guard (trial 64 false).any fun s =>
  let f := { s with arena := { bound := some { sampleRoute with number := 99 } } }
  match receiveStep f 0 false .normal with
  | (0, .error (.transportError .notFound)) => true
  | _ => false

private def fanoutRoute (slots : Nat) : Option ProfileHandle :=
  admitProfileRoute .bidirectional
    { sampleRoute with slots, receivers := [0, 1], depth := 2 }
    { storage := .owned, backingBytes := 128 }

private def pullOrder (first second credits : Nat) : Bool :=
  let msg := sample (some (List.replicate 32 8))
  (fanoutRoute 2).any fun ph =>
    (initBudgeted ph { sampleBudget with
      receiverLimit := credits,
      returnLimit := credits }).toOption.any fun a =>
      (allocateBudgeted a msg).toOption.any fun (id, b) =>
        let (code, c) := sendBudgeted b id .normal
        code == .ok && chargedReceivers c == 0 && transportSlots c == 1 &&
          reservedSlots c == 2 && (allocateBudgeted c msg).toOption.any fun (n, d) =>
            let (retry, e) := sendBudgeted d n .ackLost
            retry == .resourceExhausted && e.arena == d.arena && liveSenders e == 1 &&
              (receiveBudgeted e first false).toOption.any fun (owner, f) =>
                owner.any fun i =>
                  let again := fun g =>
                    (receiveBudgeted g second false).toOption.any fun (next, h) =>
                      next.any fun j =>
                        i != j && Owned.read h.arena j == some msg &&
                          h.arena.port.queued.isEmpty && chargedReceivers h == credits &&
                          liveSenders h == 1 && decide (withinBudget h)
                  Owned.read f.arena i == some msg && transportSlots f == 2 &&
                    if credits == 2 then again f
                    else (releaseBudgeted f i).toOption.any fun pending =>
                      (completeReturn pending i).toOption.any again

/-- One slot cannot support this route. With two slots either FIFO may lead, with
either one recycled owner credit or two concurrent independent receiver copies. -/
theorem fanout_controls :
    ((fanoutRoute 1).any fun ph => match initBudgeted ph sampleBudget with
      | .error (.transportError .failedPrecondition) => true
      | _ => false) ∧
    pullOrder 0 1 1 ∧ pullOrder 1 0 1 ∧ pullOrder 0 1 2 ∧ pullOrder 1 0 2 := by
  decide +kernel

end UPProtocol.Profile.Transport.Owned
