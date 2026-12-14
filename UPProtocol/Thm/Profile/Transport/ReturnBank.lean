import UPProtocol.Spec.Profile.Transport.ReturnBank
import UPProtocol.Thm.Profile.Transport.Routes

/-!
# Profile iceoryx2 return bank, endpoint provisioning, occupancy and fault coherence

Preserves all moved ReturnBank theorems and proves:
*
  `provision_enforces_extra_endpoints`, `provision_enforces_route_sum_le_h`,
  `provisionEndpoints_valid`, `firstDuplicate_mem_twice`,
  `provision_duplicate_reports_actual`, `diagnoseEnvelope_exact_completion`,
  `vacant_cannot_arrive`, `activate_blocked_at_ceiling`, `raw_active_limit_preserved`,
  `raw_active_limit_history`, `debit_enforces_route_budget`,
  `receiveHead_enforces_route_budget`, `raw_route_budget_preserved`,
  `raw_route_budget_history`.
* `grantee_room_derived`, `grantee_commit_succeeds`,
  `occupancy_preserved_history`, `raw_occupancy_preserved`.
* `second_fault_rejected`, `rollback_custody`, `uncertain_retains`.
* `debit_requires_route`, `debit_unknown_route_refused`, `history_attributed`,
  `route_charges_partition` (eval-02 T10, eval-05 E05-08).
* `retire_blocked_at_capacity`, `raw_retired_limit_preserved`, `raw_retired_limit_history`,
  `history_retired_bound` (eval-02 T04).
* `pullCall_valid`, `pullCall_no_peek`, `pullCall_entry_exhaustion`, `pullCall_route_exhaustion`,
  `pullCall_refusal_advances`, `exhaustion_distinct` (eval-02 T11).
* `provision_completion_queue` (Stage 5 completion-queue items).

## Main theorems

* `provision_enforces_extra_endpoints`, `provision_enforces_route_sum_le_h`,
  `provisionEndpoints_valid`, `firstDuplicate_mem_twice`,
  `provision_duplicate_reports_actual`, `diagnoseEnvelope_exact_completion`
* `vacant_cannot_arrive`, `activate_blocked_at_ceiling`, `raw_active_limit_preserved`,
  `raw_active_limit_history`
* `debit_enforces_route_budget`, `receiveHead_enforces_route_budget`,
  `raw_route_budget_preserved`, `raw_route_budget_history`
* `grantee_room_derived`, `grantee_commit_succeeds`, `occupancy_preserved_history`,
  `raw_occupancy_preserved`
* `second_fault_rejected`, `rollback_custody`, `uncertain_retains`
* `reserve_requires_debit`, `initial_valid`, `history_valid`, `repayment_unique`,
  `custody_disjoint`, `arrivals_accounted`, `raw_repayments`, `raw_queue_history`.
* `debit_requires_route`, `route_charges_partition`, `raw_retired_limit_history`,
  `pullCall_valid`, `pullCall_entry_exhaustion`, `pullCall_refusal_advances`,
  `pullCall_hExhausted_implies_no_credit`, `valid_hCredit_has_free_or_done`,
  `prepareCell_reclaims_done_once`, `r04_done_reclaimed_delivers_second_sample`,
  `admitted_envelope_fits_bank`, `provision_completion_queue`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
  * `req~ssr-binding-iceoryx2-completion-queue-reserved~3`
  * `req~ssr-binding-iceoryx2-completion-queue-bound~2`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-slots.adoc`
  * `req~ssr-binding-iceoryx2-sample-charged~1`
  * `req~ssr-binding-iceoryx2-sample-charged-aggregate~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/activation-and-arrival-reporting.adoc`
  * `req~ssr-binding-iceoryx2-concurrent-receive-ordinary-path~2`
  * `req~ssr-binding-iceoryx2-genuine-h-exhaustion-refused~2`
-/

namespace UPProtocol.Profile.Transport.ReturnBank

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2

/-- `firstDuplicate` returns only an element that actually appears at least twice
-/
theorem firstDuplicate_mem_twice (rs : List Nat) (d : Nat)
    (h : firstDuplicate rs = some d) : 2 ≤ rs.count d := by
  induction rs with
  | nil => simp [firstDuplicate] at h
  | cons r tail ih =>
    unfold firstDuplicate at h
    cases hc : tail.contains r with
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hmem : r ∈ tail := List.contains_iff_mem.mp hc
      have hpos : 0 < tail.count r := List.count_pos_iff.mpr hmem
      simp only [List.count_cons_self]
      omega
    | false =>
      simp only [hc] at h
      have htail := ih h
      simp only [List.count_cons]
      omega

private theorem nodup_of_firstDuplicate_none (rs : List Nat)
    (h : firstDuplicate rs = none) : rs.Nodup := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons r tail ih =>
    unfold firstDuplicate at h
    cases hc : tail.contains r with
    | true => rw [hc] at h; simp at h
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      refine List.nodup_cons.mpr ⟨?_, ih h⟩
      intro hmem
      have : tail.contains r = true := List.contains_iff_mem.mpr hmem
      rw [hc] at this
      cases this

/-- Endpoint provisioning refuses `E < 2 * H` with exact counts named. -/
theorem provision_enforces_extra_endpoints (ep : EndpointProvision)
    (hPosA : ep.activeEndpoints ≠ 0) (hPosH : ep.aggregateH ≠ 0)
    (hSmall : ep.extraEndpoints < 2 * ep.aggregateH) :
    provisionEndpoints ep =
      .error (.insufficientExtraEndpoints ep.extraEndpoints (2 * ep.aggregateH)) := by
  simp [provisionEndpoints, beq_false_of_ne hPosA, beq_false_of_ne hPosH, hSmall,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Endpoint provisioning reports the actual duplicated route identifier rather than the
list head. -/
theorem provision_duplicate_reports_actual (ep : EndpointProvision)
    (hPosA : ep.activeEndpoints ≠ 0) (hPosH : ep.aggregateH ≠ 0)
    (hExtra : ¬ ep.extraEndpoints < 2 * ep.aggregateH) (d : Nat)
    (hDup : firstDuplicate (ep.routeBudgets.map Prod.fst) = some d) :
    provisionEndpoints ep = .error (.duplicateRoute d) ∧
    2 ≤ (ep.routeBudgets.map Prod.fst).count d := by
  refine ⟨?_, firstDuplicate_mem_twice _ _ hDup⟩
  simp [provisionEndpoints, beq_false_of_ne hPosA, beq_false_of_ne hPosH, hExtra, hDup,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Queue envelope diagnosis preserves the exact failed guarantee when `Kc < N`
-/
theorem diagnoseEnvelope_exact_completion (h s : Nat) (q : Bounds) (sub ret : Nat)
    (hFits : fitsBank h s q = true) (hSub : q.submission ≠ 0) (hPub : q.publisher ≠ 0)
    (hBad : q.completion < q.publisher) :
    diagnoseEnvelope h s q sub ret =
      some (.completionBelowPublisher q.completion q.publisher) := by
  simp [diagnoseEnvelope, hFits, beq_false_of_ne hSub, beq_false_of_ne hPub, hBad]

/-- Endpoint provisioning refuses shared-receiver route budgets summing above `H`. -/
theorem provision_enforces_route_sum_le_h (ep : EndpointProvision) (b : Bank)
    (ok : provisionEndpoints ep = .ok b) :
    ep.extraEndpoints ≥ 2 * ep.aggregateH ∧
    ep.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ ep.aggregateH ∧
    b.slots = ep.activeEndpoints + ep.extraEndpoints := by
  unfold provisionEndpoints at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  cases ok
  refine ⟨?_, ?_, rfl⟩ <;> omega

private theorem valid_provisionWith (h active extra : Nat) (q : Bounds)
    (rb : List (Nat × Nat))
    (hPubLeComp : q.publisher ≤ q.completion)
    (hNodup : (rb.map Prod.fst).Nodup)
    (hSum : rb.foldl (fun acc p => acc + p.2) 0 ≤ h) :
    valid (provisionWith h active extra q rb) = true := by
  have initCells : (List.replicate h ({} : Owner)).filterMap Owner.sample = [] := by
    induction h <;> simp_all [List.replicate_succ]
  have initEndsAct : (List.replicate active ({} : Endpoint)).flatMap
      (fun e => e.incoming ++ e.returned) = [] := by
    induction active <;> simp_all [List.replicate_succ]
  have initEndsVac : (List.replicate extra ({ membership := .vacant } : Endpoint)).flatMap
      (fun e => e.incoming ++ e.returned) = [] := by
    induction extra <;> simp_all [List.replicate_succ]
  have free : (List.replicate h ({} : Owner)).filter charged = [] := by
    induction h <;> simp_all [List.replicate_succ, charged]
  have routeZero : ∀ r : Nat,
      (List.replicate h ({} : Owner)).filter
        (fun c => charged c && c.route == some r) = [] := by
    intro r
    induction h <;> simp_all [List.replicate_succ, charged]
  have actFilter :
      (List.replicate active ({} : Endpoint)).filter (·.membership == .active) =
        List.replicate active ({} : Endpoint) := by
    induction active <;> simp_all [List.replicate_succ]
  have vacFilter :
      (List.replicate extra ({ membership := .vacant } : Endpoint)).filter
        (·.membership == .active) = [] := by
    induction extra <;> simp_all [List.replicate_succ]
  have noArmed : ∀ l : Lease,
      (List.replicate h ({} : Owner)).filter
        (fun c => c.lease == some l && c.sample.isSome) = [] := by
    intro l
    induction h <;> simp_all [List.replicate_succ]
  have retAct : (List.replicate active ({} : Endpoint)).filter (·.membership.retired) = [] := by
    induction active <;> simp_all [List.replicate_succ, Membership.retired]
  have retVac : (List.replicate extra ({ membership := .vacant } : Endpoint)).filter
      (·.membership.retired) = [] := by
    induction extra <;> simp_all [List.replicate_succ, Membership.retired]
  have attr : (List.replicate h ({} : Owner)).all
      (fun c => !charged c || c.route.any fun r => (rb.lookup r).isSome) = true := by
    induction h <;> simp_all [List.replicate_succ, charged]
  simp [valid, provisionWith, conserved, owners, used, free, initCells, List.flatMap_append,
    initEndsAct, initEndsVac, activeCount, List.filter_append, actFilter, vacFilter,
    routeBudgetOk, routeUsed, routeZero, disciplined, controls, producerView, endpointView,
    List.map_replicate, List.map_append, within, occupancyBound, occupied, noArmed,
    hPubLeComp, hNodup, hSum, retiredCount, retAct, retVac]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [routeAttributed]
    rw [attr]
    simp
  · intro c i mem
    have m := List.mem_zipIdx mem
    have f := m.2.2
    rw [List.getElem_replicate] at f
    subst c
    simp
  · intro e j mem
    have m := List.mem_zipIdx mem
    have f := m.2.2
    by_cases hj : j < active
    · rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate] at f
      subst e; simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at f
      subst e; simp
  · intro e j mem
    have m := List.mem_zipIdx mem
    have f := m.2.2
    by_cases hj : j < active
    · rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate] at f
      subst e; simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at f
      subst e; simp

/-- Every bank produced by `provisionEndpoints` satisfies `valid`, exact active/reserve
partitioning (`A` active, `E` vacant), and retained per-route owner budgets
-/
theorem provisionEndpoints_valid (ep : EndpointProvision) (b : Bank)
    (ok : provisionEndpoints ep = .ok b) :
    valid b = true ∧ b.activeLimit = ep.activeEndpoints ∧
    b.extraLimit = ep.extraEndpoints ∧ activeCount b = ep.activeEndpoints ∧
    b.routeBudgets = ep.routeBudgets := by
  unfold provisionEndpoints at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  cases hDup : firstDuplicate (ep.routeBudgets.map Prod.fst) with
  | some d => simp [hDup] at ok
  | none =>
    simp only [hDup] at ok
    split at ok; · contradiction
    split at ok
    · contradiction
    · rename_i hNotOver
      cases hDiag : diagnoseEnvelope ep.aggregateH (ep.activeEndpoints + ep.extraEndpoints)
          ep.bounds ep.subStorage ep.retStorage with
      | some why => simp [hDiag] at ok
      | none =>
        simp only [hDiag] at ok
        cases ok
        have hPubLeComp : ep.bounds.publisher ≤ ep.bounds.completion := by
          unfold diagnoseEnvelope at hDiag
          split at hDiag; · cases hDiag
          split at hDiag; · cases hDiag
          split at hDiag; · cases hDiag
          split at hDiag; · cases hDiag
          omega
        have hNodup := nodup_of_firstDuplicate_none _ hDup
        have hSum : ep.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ ep.aggregateH := by
          omega
        have actFilter :
            (List.replicate ep.activeEndpoints ({} : Endpoint)).filter
              (·.membership == .active) =
              List.replicate ep.activeEndpoints ({} : Endpoint) := by
          induction ep.activeEndpoints <;> simp_all [List.replicate_succ]
        have vacFilter :
            (List.replicate ep.extraEndpoints ({ membership := .vacant } : Endpoint)).filter
              (·.membership == .active) = [] := by
          induction ep.extraEndpoints <;> simp_all [List.replicate_succ]
        refine ⟨valid_provisionWith _ _ _ _ _ hPubLeComp hNodup hSum, rfl, rfl, ?_, rfl⟩
        simp [activeCount, provisionWith, List.filter_append, actFilter, vacFilter]

/--  empty removal rolls back credit, reservation and pin, with no completion. -/
theorem empty_pop :
    let es := [Action.debit, .reserve, .pin, .pop].map fun a =>
      ({ actor := .transport, action := a, cell := 0, endpoint := ⟨0, 0⟩ } : Event)
    let b := es.foldl step (initial 1 1)
    b.next = 1 ∧ b.debits = 0 ∧ pins b ⟨0, 0⟩ = 0 ∧ b.repayments = [] ∧
      b.cells[0]? = some ({} : Owner) := by decide +kernel

/-- Transport T cannot jump directly from physical FREE to RESERVED. -/
theorem reserve_requires_debit (b : Bank) (i : Nat) (c : Owner)
    (ok : (localStep b { actor := .transport, action := .reserve, cell := i } c).isSome) :
    c.phase = .debited := by
  cases c with
  | mk tenure phase lease sample route faults tally =>
    cases phase <;> simp_all [localStep, guard]

/-- The last H debit closes the gate even with an external physical cell reference. -/
theorem no_extra_debit (b : Bank) (i : Nat) (full : b.capacity ≤ used b) :
    localStep b { actor := .transport, action := .debit, cell := i } {} = none := by
  simp [localStep, guard, Nat.not_lt.mpr full]

/-- Per-route owner budget closes `.debit` once a configured route hits its limit
-/
theorem debit_enforces_route_budget (b : Bank) (i r lim : Nat)
    (hNonEmpty : b.routeBudgets.isEmpty = false)
    (hLook : b.routeBudgets.lookup r = some lim)
    (hFull : lim ≤ routeUsed b r) :
    localStep b { actor := .transport, action := .debit, cell := i, route := some r } {} =
      none := by
  simp [localStep, guard, hNonEmpty, hLook, Nat.not_lt.mpr hFull]

/-- `receiveHead` refuses to pop when a configured route is already at its individual owner
budget limit. -/
theorem receiveHead_enforces_route_budget (b : Bank) (i lim : Nat) (l : Lease)
    (h : Handle) (r : Limits) (fetch : Nat → Frame)
    (decode : Bytes → Option Metadata.Decoded) (c : Owner)
    (hCell : b.cells[i]? = some c) (hUnbound : c.route = none)
    (hNonEmpty : b.routeBudgets.isEmpty = false)
    (hLook : b.routeBudgets.lookup h.route.number = some lim)
    (hFull : lim ≤ routeUsed b h.route.number) :
    receiveHead b i l h r fetch decode = none := by
  simp [receiveHead, guard, hCell, hUnbound, hNonEmpty, hLook, Nat.not_lt.mpr hFull]

/-- A vacant reserve slot cannot accept arrivals until activated within ceiling `A`
-/
theorem vacant_cannot_arrive (b : Bank) (l : Lease) (e : Endpoint)
    (hEp : b.endpoints[l.endpoint]? = some e) (hVac : e.membership = .vacant) :
    propose b { actor := .transport, action := .arrive, endpoint := l } = none := by
  unfold propose
  have hLocal : b.cells[0]?.bind (localStep b
      { actor := .transport, action := .arrive, endpoint := l }) = none := by
    cases b.cells[0]? with
    | none => rfl
    | some c => cases c.phase <;> rfl
  dsimp only
  rw [hLocal]
  cases hInc : (e.incarnation == l.incarnation) <;>
    simp [hEp, hVac, guard]

/-- Activation of a vacant reserve slot is refused once active endpoints reach ceiling `A`
-/
theorem activate_blocked_at_ceiling (b : Bank) (l : Lease) (e : Endpoint)
    (hFull : b.activeLimit ≤ activeCount b) :
    lifecycle b { actor := .transport, action := .activate, endpoint := l } e = none := by
  cases hm : e.membership <;>
    simp [lifecycle, hm, guard, Nat.not_lt.mpr hFull]

/-- All H and S budgets start balanced, with occupancy 0 ≤ publisher. -/
theorem initial_valid (h s : Nat) : valid (initial h s) = true :=
  valid_provisionWith h s 0 ⟨1, h + 1, h + 1⟩ [] (Nat.le_refl _) List.nodup_nil (Nat.zero_le _)

/-- Rollback and worker/manager steps preserve the global ownership and repayment ledger. -/
theorem step_valid (b : Bank) (e : Event) (ok : valid b) : valid (step b e) = true := by
  unfold step
  split
  · exact ok
  · split <;> assumption

/-- Arbitrary interleavings preserve H, S, active ceiling A, per-route budgets, occupancy,
sample disjointness and repayment. -/
theorem history_valid (b : Bank) (es : List Event) (ok : valid b) :
    valid (es.foldl step b) = true := by
  induction es generalizing b with
  | nil => exact ok
  | cons e es ih => exact ih _ (step_valid b e ok)

/-- A tenure never repays twice over any history, even through repeated reclaim. -/
theorem repayment_unique (h s : Nat) (es : List Event) :
    (es.foldl step (initial h s)).repayments.Nodup := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.2

/-- The outstanding aggregate owner count never exceeds H. -/
theorem owner_budget (b : Bank) (ok : valid b) : used b ≤ b.capacity := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  omega

/-- Other cells remain unchanged during a local worker update. -/
theorem other_cell (b : Bank) (i j : Nat) (ne : i ≠ j) (c : Owner) :
    (setOwner b i c).cells[j]? = b.cells[j]? := by
  simp [setOwner, ne]

/-- The arbitrator selects only a requesting cell, never a private sample body. -/
theorem grant_requested (h : Nat) (e : Endpoint) (i : Nat) (ok : winner h e = some i) :
    i ∈ e.requests := by
  exact List.contains_iff_mem.mp (List.find?_eq_some_iff_append.mp ok).1

/-- A stale worker cannot perform any producer operation against a different tenure. -/
theorem stale_worker (b : Bank) (i old : Nat) (op : Action) (l : Lease)
    (c : Owner) (e : Endpoint) (stale : old ≠ c.tenure) :
    workerStep b { actor := .worker i old, action := op, cell := i, endpoint := l } c e =
      none := by
  simp [workerStep, guard, stale]

/-- A retired endpoint cannot seal while even a different cell's pin is outstanding. -/
theorem outstanding_pin_blocks_seal (b : Bank) (l : Lease) (e : Endpoint)
    (retired : e.membership = .retiredOpen) (held : 0 < pins b l) :
    lifecycle b { actor := .transport, endpoint := l, action := .seal } e = none := by
  simp [lifecycle, retired, guard, Nat.ne_of_gt held]

/-- No sample has duplicate custody across arrivals, workers and committed returns. -/
theorem custody_disjoint (h s : Nat) (es : List Event) :
    (owners (es.foldl step (initial h s))).Nodup := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.1.2

/-- After decrement, the matching worker records one new payment and advances the tally. -/
theorem terminal_payment (b : Bank) (i n : Nat) (c : Owner)
    (ready : c.phase = .decremented) (tenure : c.tenure = n)
    (fresh : n ∉ b.repayments) :
    localStep b { actor := .worker i n, action := .done, cell := i, endpoint := ⟨0, 0⟩ } c =
      some { setOwner b i { c with phase := .done, tally := c.tally + 1 } with
             repayments := n :: b.repayments, debits := b.debits - 1 } := by
  simp [localStep, guard, ready, tenure, fresh]

/-- A second accounting attempt for the same tenure is refused even after a tally wrap. -/
theorem no_second_payment (b : Bank) (i : Nat) (c : Owner)
    (ready : c.phase = .decremented) (paid : c.tenure ∈ b.repayments) :
    localStep b { actor := .worker i c.tenure, action := .done, cell := i, endpoint := ⟨0, 0⟩ } c =
      none := by
  simp [localStep, guard, ready, paid]

/-- A proved pre-commit rollback keeps custody and n but frees the producer. -/
theorem rollback_custody (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.lease = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncommittedQuiescent) i l none) c e =
      some (setEndpoint (setOwner b i
        { c with phase := .fault, faults := [.uncommittedQuiescent] })
        l.endpoint { e with producer := .free }) := by
  simp [workerStep, faultCoherent, guard, working, pin, grant, clean]

/-- An ambiguous fault preserves the producer grant and pending sample. -/
theorem uncertain_retains (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.lease = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncertain) i l none) c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  cases e
  dsimp at grant
  simp [workerStep, faultCoherent, guard, working, pin, grant, clean]

/-- Once a tenure enters `.fault`, contradictory or repeated fault evidence is rejected
-/
theorem second_fault_rejected (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (why : Fault) (faulted : c.phase = .fault) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault why) i l none) c e = none := by
  simp [workerStep, guard, faulted]

private theorem map_replace {α β : Type} (f : α → β) (xs : List α) (i : Nat) (x y : α)
    (atI : xs[i]? = some x) (same : f y = f x) :
    (xs.set i y).map f = xs.map f := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [same]
    | succ i => simp at atI; simp [ih i atI]

private theorem remove_sample (xs : List Owner) (i id : Nat) (x y : Owner)
    (atI : xs[i]? = some x) (held : x.sample = some id) (empty : y.sample = none) :
    (xs.filterMap Owner.sample).Perm (id :: (xs.set i y).filterMap Owner.sample) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [held, empty]
    | succ i =>
      simp at atI
      cases h : a.sample with
      | none => simpa [h] using ih i atI
      | some z =>
        simp only [List.set_cons_succ, List.filterMap_cons, h]
        exact ((ih i atI).cons z).trans (List.Perm.swap _ _ _)

private theorem append_return (xs : List Endpoint) (i id : Nat) (e : Endpoint)
    (atI : xs[i]? = some e) :
    let items := fun (a : Endpoint) => a.incoming ++ a.returned
    ((xs.set i { e with returned := e.returned ++ [id] }).flatMap items).Perm
      (id :: xs.flatMap items) := by
  dsimp only
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI
      subst a
      rw [List.set_cons_zero, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc,
        List.append_assoc]
      exact List.perm_middle
    | succ i =>
      simp at atI
      rw [List.set_cons_succ, List.flatMap_cons, List.flatMap_cons]
      exact ((ih i atI).append_left _).trans List.perm_middle

/-- A real commit moves the sample between disjoint custody sets without creating a copy. -/
theorem commit_permutation (b : Bank) (i j id : Nat) (c : Owner) (e : Endpoint)
    (cell : b.cells[i]? = some c) (endpoint : b.endpoints[j]? = some e)
    (body : c.sample = some id) : (owners (commit b i j id c e)).Perm (owners b) := by
  let c' := { c with phase := Phase.committed, sample := none }
  have drop := remove_sample b.cells i id c c' cell body rfl
  have add := append_return b.endpoints j id e endpoint
  simp only [owners, commit, setOwner, setEndpoint, List.append_assoc]
  apply List.Perm.append_left
  exact ((add.append_left _).trans List.perm_middle).trans (drop.symm.append_right _)

private theorem queue_update (xs : List Endpoint) (j : Nat) (q : Bounds) (e a : Endpoint)
    (atJ : xs[j]? = some e) (room : within q a) (ok : xs.all (within q)) :
    (xs.set j a).all (within q) := by
  induction xs generalizing j with
  | nil => simp at atJ
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases j with
    | zero => simp [room, ok.2]
    | succ j => simp at atJ; simp [ok.1, ih j atJ ok.2]

private theorem filter_set_dec {α : Type} (xs : List α) (i : Nat) (c c' : α) (p : α → Bool)
    (atI : xs[i]? = some c) (hc : p c = true) (hc' : p c' = false) :
    ((xs.set i c').filter p).length + 1 = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp [hc, hc']
    | succ i =>
      simp at atI
      by_cases ha : p a = true
      · simp only [List.set_cons_succ, List.filter_cons, ha, ite_true, List.length_cons]
        have := ih i atI
        omega
      · simp only [List.set_cons_succ, List.filter_cons, ha]
        exact ih i atI

private theorem filter_set_inc {α : Type} (xs : List α) (i : Nat) (c c' : α) (p : α → Bool)
    (atI : xs[i]? = some c) (hc : p c = false) (hc' : p c' = true) :
    ((xs.set i c').filter p).length = (xs.filter p).length + 1 := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp [hc, hc']
    | succ i =>
      simp at atI
      by_cases ha : p a = true
      · simp only [List.set_cons_succ, List.filter_cons, ha, ite_true, List.length_cons]
        rw [ih i atI]
      · simp only [List.set_cons_succ, List.filter_cons, ha]
        exact ih i atI

private theorem filter_set_same {α : Type} (xs : List α) (i : Nat) (c c' : α) (p : α → Bool)
    (atI : xs[i]? = some c) (same : p c' = p c) :
    ((xs.set i c').filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      cases h : p c <;> simp [same, h]
    | succ i =>
      simp at atI
      by_cases ha : p a = true
      · simp only [List.set_cons_succ, List.filter_cons, ha, ite_true, List.length_cons]
        rw [ih i atI]
      · simp only [List.set_cons_succ, List.filter_cons, ha]
        exact ih i atI

private theorem filter_set_le {α : Type} (xs : List α) (i : Nat) (c c' : α) (p : α → Bool)
    (atI : xs[i]? = some c) (hle : p c' = true → p c = true) :
    ((xs.set i c').filter p).length ≤ (xs.filter p).length := by
  cases hc' : p c' with
  | true =>
    have hc := hle hc'
    rw [filter_set_same xs i c c' p atI (by rw [hc, hc'])]
    exact Nat.le_refl _
  | false =>
    cases hc : p c with
    | true =>
      have := filter_set_dec xs i c c' p atI hc hc'
      omega
    | false =>
      rw [filter_set_same xs i c c' p atI (by rw [hc, hc'])]
      exact Nat.le_refl _

private theorem filter_pos_of_mem {α : Type} (xs : List α) (x : α) (p : α → Bool)
    (hmem : x ∈ xs) (hp : p x = true) : 1 ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp at hmem
  | cons a xs ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [hp]
    · by_cases ha : p a = true
      · simp [ha]
      · simp [ha]; exact ih htail

/-- Room for the producing worker's commit is DERIVED directly from `valid b` (carrying
`occupancyBound b` and `publisher ≤ completion`) with NO external room assumption
-/
theorem grantee_room_derived (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (ep : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (pin : c.lease = some l) (body : c.sample = some id) :
    e.returned.length < b.bounds.completion := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hPubLeComp : b.bounds.publisher ≤ b.bounds.completion := by
    have hd := ok.2.1.1
    simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd.1.2
  have hOccAll := ok.2.2
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOccAll
  have hPairMem : (e, l.endpoint) ∈ b.endpoints.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [ep]
  have hOcc := hOccAll (e, l.endpoint) hPairMem
  simp only [occupied] at hOcc
  have hLeaseEq : (⟨l.endpoint, e.incarnation⟩ : Lease) = l := by
    cases l; simp at inc; simp [inc]
  rw [hLeaseEq] at hOcc
  have hCMem : c ∈ b.cells := List.mem_iff_getElem?.mpr ⟨i, cell⟩
  have hArmedPos :
      1 ≤ (b.cells.filter fun x => x.lease == some l && x.sample.isSome).length :=
    filter_pos_of_mem b.cells c _ hCMem (by simp [pin, body])
  omega

/-- Publication preserves the full ledger including `occupancyBound`, `activeCount`, and
`routeBudgetOk`, deriving room from `valid b` and the pinned armed sample. -/
theorem commit_valid (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (endpoint : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (working : c.phase = .producing)
    (pin : c.lease = some l) (body : c.sample = some id) :
    valid (commit b i l.endpoint id c e) := by
  have room := grantee_room_derived b i id l c e ok cell endpoint inc pin body
  let j := l.endpoint
  let a := commit b i j id c e
  let c' := { c with phase := Phase.committed, sample := none }
  let e' := { e with returned := e.returned ++ [id] }
  have views : a.cells.map producerView = b.cells.map producerView :=
    map_replace _ _ _ c c' cell (by simp [producerView, c', working, body])
  have ends : a.endpoints.map endpointView = b.endpoints.map endpointView :=
    map_replace _ _ _ e e' endpoint rfl
  have eq : used a = used b := by
    have marks : a.cells.map charged = b.cells.map charged :=
      map_replace _ _ _ c c' cell (by simp [charged, c', working]; rfl)
    unfold used
    simpa [List.filter_map, Function.comp_def] using
      congrArg (fun bs : List Bool => (bs.filter (· == true)).length) marks
  have actEq : activeCount a = activeCount b :=
    filter_set_same b.endpoints j e e' (·.membership == .active) endpoint rfl
  have retEq : retiredCount a = retiredCount b :=
    filter_set_same b.endpoints j e e' (·.membership.retired) endpoint rfl
  have attrEq : routeAttributed a = routeAttributed b := by
    let f := fun x : Owner => !charged x || x.route.any fun r => (b.routeBudgets.lookup r).isSome
    have hm : a.cells.map f = b.cells.map f :=
      map_replace _ _ _ c c' cell (by simp [f, charged, c', working]; rfl)
    have all_map : ∀ l : List Owner, l.all f = (l.map f).all (fun x => x) := by
      intro l; induction l <;> simp_all
    have la := all_map a.cells
    have lb := all_map b.cells
    unfold routeAttributed
    change (b.routeBudgets.isEmpty || a.cells.all f) = (b.routeBudgets.isEmpty || b.cells.all f)
    rw [la, lb, hm]
  have routeEq : routeBudgetOk a = routeBudgetOk b := by
    have hRU : ∀ r, routeUsed a r = routeUsed b r := fun r =>
      filter_set_same b.cells i c c' (fun x => charged x && x.route == some r) cell
        (by simp [charged, c', working]; rfl)
    unfold routeBudgetOk
    simp only [hRU]
    rfl
  have roles : disciplined a = disciplined b := by
    unfold disciplined
    rw [views, ends]
    rfl
  have perm := commit_permutation b i j id c e cell endpoint body
  have same : (owners a).contains = (owners b).contains := funext fun _ => perm.contains_eq
  have balance : conserved a = conserved b := by
    unfold conserved
    rw [eq, same, perm.all_eq]
    rfl
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ledger, h⟩, s⟩, part⟩, actOk⟩, retOk⟩, rbOk⟩, attrOk⟩, limit⟩, unique⟩,
    paid⟩, ⟨ctrl, queues⟩, occ⟩ := ok
  have inside := List.all_eq_true.mp queues e (List.mem_iff_getElem?.mpr ⟨j, endpoint⟩)
  have new : within b.bounds e' := by
    simp [within, e'] at inside ⊢
    exact ⟨inside.1, room⟩
  have newOcc : occupancyBound a = true := by
    simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at occ ⊢
    intro ⟨ep', k⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    simp only [a, commit, setEndpoint, setOwner] at hmem
    by_cases hkj : k = j
    · subst hkj
      have hj : j < b.endpoints.length := (List.getElem?_eq_some_iff.mp endpoint).1
      rw [List.getElem?_set_self hj] at hmem
      cases hmem
      have hOldMem : (e, j) ∈ b.endpoints.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simpa using endpoint
      have hOld := occ (e, j) hOldMem
      have hLeaseEq : (⟨j, e.incarnation⟩ : Lease) = l := by
        cases l; simp [j] at inc ⊢; exact inc
      have hDec := filter_set_dec b.cells i c c'
        (fun x => x.lease == some l && x.sample.isSome) cell
        (by simp [pin, body]) (by simp [c'])
      simp only [occupied, a, commit, setOwner, setEndpoint, hLeaseEq] at hOld ⊢
      simp only [List.length_append, List.length_singleton]
      dsimp only [c'] at hDec
      omega
    · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
      have hOldMem : (ep', k) ∈ b.endpoints.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hmem]
      have hOld := occ (ep', k) hOldMem
      have hNeLease : (⟨k, ep'.incarnation⟩ : Lease) ≠ l := by
        intro heq; apply hkj; exact congrArg Lease.endpoint heq
      have hSame := filter_set_same b.cells i c c'
        (fun x => x.lease == some ⟨k, ep'.incarnation⟩ && x.sample.isSome) cell
        (by
          have hne : (some l == some (⟨k, ep'.incarnation⟩ : Lease)) = false :=
            beq_false_of_ne (fun h => hNeLease (Option.some.inj h).symm)
          simp [c', pin, hne])
      simp only [occupied, a, commit, setOwner, setEndpoint] at hOld ⊢
      rw [hSame]
      exact hOld
  change valid a = true
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, roles, balance, eq, actEq, retEq, routeEq,
    attrEq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ledger, ?_⟩, ?_⟩, part⟩, actOk⟩, retOk⟩, rbOk⟩, attrOk⟩, limit⟩,
    perm.symm.nodup unique⟩, paid⟩, ⟨ctrl, ?_⟩, newOcc⟩
  · simpa [a, commit, setOwner, setEndpoint] using h
  · simpa [a, commit, setOwner, setEndpoint] using s
  · exact queue_update _ _ _ _ e' endpoint new queues

/-- A scheduled live grantee commits on the checked transition without needing an external
room hypothesis — room is derived from `valid b`. -/
theorem grantee_commit_succeeds (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (ep : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (working : c.phase = .producing)
    (pin : c.lease = some l) (grant : e.producer = .granted i) (body : c.sample = some id) :
    let v : Event := { actor := .worker i c.tenure, action := .commit, cell := i, endpoint := l }
    let a := step b v
    outcome b v = .applied ∧
      a.cells[i]? = some { c with phase := .committed, sample := none } ∧
      a.endpoints[l.endpoint]? = some { e with returned := e.returned ++ [id] } := by
  have room := grantee_room_derived b i id l c e ok cell ep inc pin body
  let v : Event := { actor := .worker i c.tenure, action := .commit, cell := i, endpoint := l }
  have run : propose b v = some (commit b i l.endpoint id c e) := by
    simp [propose, v, localStep, lifecycle, acquireSample, workerStep, guard, cell, ep, inc,
      working, pin, grant, body, room]
  have pass := commit_valid b i id l c e ok cell ep inc working pin body
  have hi := (List.getElem?_eq_some_iff.mp cell).choose
  have hj := (List.getElem?_eq_some_iff.mp ep).choose
  change outcome b v = _ ∧ (step b v).cells[i]? = _ ∧ (step b v).endpoints[l.endpoint]? = _
  simp only [outcome, step, run, pass, ite_true]
  simp only [commit, setOwner, setEndpoint,
    List.getElem?_set_self hi, List.getElem?_set_self hj]
  simp

/-- A fresh debit increments the ledger before any queue action or pin. -/
theorem debit_first (b : Bank) (i : Nat) (credit : b.debits < b.capacity)
    (room : used b < b.capacity) (unbudgeted : b.routeBudgets = []) :
    localStep b { actor := .transport, action := .debit, cell := i, endpoint := ⟨0, 0⟩ } {} =
      some { setOwner b i { phase := .debited, tenure := b.next } with
             next := b.next + 1, debits := b.debits + 1 } := by
  simp [localStep, guard, credit, room, unbudgeted]

/-- Each arrival is still in custody or returned, even across endpoint replacement. -/
theorem arrivals_accounted (h s : Nat) (es : List Event) :
    let b := es.foldl step (initial h s)
    b.debits = used b ∧ ∀ id, id ∈ b.arrivals ↔ id ∈ owners b := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at inv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eq, forward⟩, back⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := inv
  exact ⟨eq, fun id => ⟨forward id, back id⟩⟩

/-- Every reachable step history from `initial` preserves per-incarnation occupancy ≤ N
-/
theorem occupancy_preserved_history (h s : Nat) (es : List Event) :
    occupancyBound (es.foldl step (initial h s)) = true := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true] at inv
  exact inv.2.2

private theorem local_payments (b q : Bank) (v : Event) (c : Owner)
    (ok : b.repayments.Nodup) (run : localStep b v c = some q) : q.repayments.Nodup := by
  simp only [localStep, guard, Bind.bind, Option.bind, pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run
  all_goals first | exact ok | simp_all

private theorem remote_payments (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    q.repayments = b.repayments := by
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop, Option.orElse_some, Option.some.injEq] at run
    subst a
    simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
    repeat' first | contradiction | (cases pop; rfl) | split at pop | dsimp at pop
  | none =>
    simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at run
    repeat' first | contradiction | (cases run; rfl) | split at run | dsimp at run

/-- Raw proposals, before global validation, never repay an already recorded tenure. -/
theorem raw_payment (b q : Bank) (v : Event) (ok : b.repayments.Nodup)
    (run : propose b v = some q) : q.repayments.Nodup := by
  unfold propose at run
  cases cell : b.cells[v.cell]? with
  | none =>
    cases ep : b.endpoints[v.endpoint.endpoint]? <;>
      simp only [cell, ep, Option.orElse_none, guard, Bind.bind, Option.bind, pure] at run
    all_goals repeat' first | contradiction | (cases run; exact ok) | split at run | dsimp at run
  | some c =>
    cases localRun : localStep b v c with
    | some x =>
      have eq : x = q := by simpa [cell, localRun, Option.orElse] using run
      subst x
      exact local_payments _ _ _ _ ok localRun
    | none =>
      cases ep : b.endpoints[v.endpoint.endpoint]? with
      | none => simp [cell, localRun, Option.orElse, ep] at run
      | some e =>
        simp only [cell, localRun, ep, Option.orElse_none, guard, Bind.bind, Option.bind,
          pure] at run
        repeat' first | contradiction | (cases run; exact ok) | split at run | dsimp at run
        rw [remote_payments b q v c e run]
        exact ok

/-- Even without the ledger guard, arbitrarily interleaved proposals pay at most once. -/
theorem raw_repayments (h s : Nat) (es : List Event) :
    (es.foldl (fun b v => (propose b v).getD b) (initial h s)).repayments.Nodup := by
  suffices ∀ b : Bank, b.repayments.Nodup →
      (es.foldl (fun a v => (propose a v).getD a) b).repayments.Nodup from
    this (initial h s) (by simp [initial, provision, provisionWith])
  induction es with
  | nil => exact fun _ ok => ok
  | cons e es ih =>
    intro b ok
    rw [List.foldl_cons]
    apply ih
    cases r : propose b e with
    | none => exact ok
    | some q => exact raw_payment b q e ok r

private theorem local_queues (b q : Bank) (v : Event) (c : Owner)
    (run : localStep b v c = some q) :
    q.endpoints = b.endpoints ∧ q.bounds = b.bounds ∧ q.activeLimit = b.activeLimit := by
  simp only [localStep, guard, Bind.bind, Option.bind, pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> exact ⟨rfl, rfl, rfl⟩

private theorem membership_queues (b : Bank) (v : Event) (e a : Endpoint)
    (ok : within b.bounds e) (run : lifecycle b v e = some a) : within b.bounds a := by
  simp only [lifecycle, guard, Bind.bind, Option.bind, pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> first | exact ok | simp [within]

private theorem transfer_queues (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ok : b.endpoints.all (within b.bounds)) (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    q.endpoints.all (within q.bounds) := by
  have inside := List.all_eq_true.mp ok e (List.mem_iff_getElem?.mpr ⟨_, ep⟩)
  have put := fun a room => queue_update _ _ _ e a ep room ok
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop, Option.orElse_some, Option.some.injEq] at run
    subst a
    simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
    repeat' first | contradiction | (cases pop; try exact ok) | split at pop | dsimp at pop
    apply put
    simp [within] at inside ⊢
    grind
  | none =>
    simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at run
    repeat' first | contradiction | (cases run; try exact ok) | split at run | dsimp at run
    all_goals apply put
    all_goals first | exact inside | (simp [within] at inside ⊢; simp only [failure] at *; grind)

/-- Raw proposals preserve both operating queue bounds, including collection and replacement. -/
theorem raw_queues (b q : Bank) (v : Event) (ok : b.endpoints.all (within b.bounds))
    (run : propose b v = some q) : q.endpoints.all (within q.bounds) := by
  unfold propose at run
  cases localRun : b.cells[v.cell]?.bind (localStep b v) with
  | some a =>
    simp only [localRun, Option.orElse_some, Option.some.injEq] at run
    subst a
    obtain ⟨c, _, update⟩ := Option.bind_eq_some_iff.mp localRun
    obtain ⟨same, cap, _⟩ := local_queues b q v c update
    rwa [same, cap]
  | none =>
    cases ep : b.endpoints[v.endpoint.endpoint]? with
    | none => simp [ep, localRun, Option.orElse] at run
    | some e =>
      have inside := List.all_eq_true.mp ok e (List.mem_iff_getElem?.mpr ⟨_, ep⟩)
      have put := fun a room => queue_update _ _ _ e a ep room ok
      simp only [localRun, Option.orElse_none] at run
      simp only [ep, guard, Bind.bind, Option.bind, pure] at run
      repeat' first | contradiction | (cases run; apply put) | split at run | dsimp at run
      all_goals first
        | exact transfer_queues _ _ _ _ _ ok ep run
        | exact membership_queues _ _ _ _ inside (by assumption)
        | (simp [within] at inside ⊢; simp only [failure] at *; grind)

/-- Dropping the final ledger guard still bounds every queue in every finite trace. -/
theorem raw_queue_history (b : Bank) (es : List Event) (ok : b.endpoints.all (within b.bounds)) :
    let q := es.foldl (fun a v => (propose a v).getD a) b
    q.endpoints.all (within q.bounds) := by
  induction es generalizing b with
  | nil => exact ok
  | cons v es ih =>
    apply ih
    dsimp only
    cases run : propose b v with
    | none => exact ok
    | some q => exact raw_queues _ _ _ ok run

private theorem transfer_activeCount (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    activeCount q = activeCount b ∧ q.activeLimit = b.activeLimit := by
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop, Option.orElse_some, Option.some.injEq] at run
    subst a
    simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
    repeat' first | contradiction | split at pop | dsimp at pop
    all_goals cases pop
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨filter_set_same b.endpoints _ e _ (·.membership == .active) ep rfl, rfl⟩
  | none =>
    simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at run
    repeat' first | contradiction | split at run | dsimp at run
    all_goals cases run
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨filter_set_same b.endpoints _ e _ (·.membership == .active) ep rfl, rfl⟩

private theorem propose_cases (b q : Bank) (v : Event) (run : propose b v = some q) :
    (∃ c, b.cells[v.cell]? = some c ∧ localStep b v c = some q) ∨
    (∃ e, b.endpoints[v.endpoint.endpoint]? = some e ∧
      e.incarnation = v.endpoint.incarnation ∧ (
      (v.action = .arrive ∧ v.actor = .transport ∧ e.membership = .active ∧
        e.incoming.length < b.bounds.submission ∧
        occupied b v.endpoint e < b.bounds.publisher ∧
        q = { setEndpoint b v.endpoint.endpoint
                { e with incoming := e.incoming ++ [b.next] } with
              next := b.next + 1, arrivals := b.next :: b.arrivals }) ∨
      (v.action = .collect ∧ v.actor = .transport ∧
        ∃ id tail, e.returned = id :: tail ∧
        q = { setEndpoint b v.endpoint.endpoint { e with returned := tail } with
              archived := id :: b.archived }) ∨
      (∃ updated, lifecycle b v e = some updated ∧
        q = if v.action == .replace then
              { setEndpoint b v.endpoint.endpoint updated with
                archived := e.returned ++ b.archived }
            else setEndpoint b v.endpoint.endpoint updated) ∨
      (∃ c, b.cells[v.cell]? = some c ∧
        (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q))) := by
  unfold propose at run
  cases localRun : b.cells[v.cell]?.bind (localStep b v) with
  | some a =>
    simp only [localRun, Option.orElse_some, Option.some.injEq] at run
    subst a
    exact Or.inl (Option.bind_eq_some_iff.mp localRun)
  | none =>
    simp only [localRun, Option.orElse_none] at run
    cases ep : b.endpoints[v.endpoint.endpoint]? with
    | none => simp [ep] at run
    | some e =>
      simp only [ep, Option.bind_eq_bind] at run
      change (do
        guard (e.incarnation == v.endpoint.incarnation)
        if v.action == .arrive then
          guard (v.actor == .transport && e.membership == .active)
          guard (e.incoming.length < b.bounds.submission)
          guard (occupied b v.endpoint e < b.bounds.publisher)
          let newer : Endpoint := { e with incoming := e.incoming ++ [b.next] }
          let a := setEndpoint b v.endpoint.endpoint newer
          return { a with next := b.next + 1, arrivals := b.next :: b.arrivals }
        if v.action == .collect then
          guard (v.actor == .transport)
          let id :: tail := e.returned | none
          let a := setEndpoint b v.endpoint.endpoint { e with returned := tail }
          return { a with archived := id :: b.archived }
        if let some updated := lifecycle b v e then
          let a := setEndpoint b v.endpoint.endpoint updated
          if v.action == .replace then return { a with archived := e.returned ++ b.archived }
          return a
        let c ← b.cells[v.cell]?
        (acquireSample b v c e).orElse fun _ => workerStep b v c e) = some q at run
      cases hInc : (e.incarnation == v.endpoint.incarnation) with
      | false =>
        simp only [hInc, guard, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at run
        cases run
      | true =>
        refine Or.inr ⟨e, rfl, beq_iff_eq.mp hInc, ?_⟩
        cases hArr : (v.action == .arrive) with
        | true =>
          simp only [hInc, hArr, guard, pure, Bind.bind, Option.bind, ↓reduceIte] at run
          by_cases h1 : (v.actor == .transport && e.membership == .active) = true
          · simp only [h1, ↓reduceIte] at run
            by_cases h2 : e.incoming.length < b.bounds.submission
            · simp only [h2, ↓reduceIte] at run
              by_cases h3 : occupied b v.endpoint e < b.bounds.publisher
              · simp only [h3, ↓reduceIte, Option.some.injEq] at run
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                exact Or.inl ⟨beq_iff_eq.mp hArr, h1.1, h1.2, h2, h3, run.symm⟩
              · simp [h3] at run
            · simp [h2] at run
          · simp [h1] at run
        | false =>
          cases hCol : (v.action == .collect) with
          | true =>
            simp only [hInc, hArr, hCol, guard, pure, Bind.bind, Option.bind,
              Bool.false_eq_true, ↓reduceIte] at run
            by_cases h1 : (v.actor == .transport) = true
            · simp only [h1, ↓reduceIte] at run
              cases hRet : e.returned with
              | nil => simp [hRet] at run
              | cons id tail =>
                simp only [hRet, Option.some.injEq] at run
                exact Or.inr (Or.inl ⟨beq_iff_eq.mp hCol, beq_iff_eq.mp h1, id, tail, rfl,
                  run.symm⟩)
            · simp [h1] at run
          | false =>
            cases hLife : lifecycle b v e with
            | some updated =>
              simp only [hInc, hArr, hCol, hLife, guard, pure, Bind.bind, Option.bind,
                Bool.false_eq_true, ↓reduceIte] at run
              cases hRep : (v.action == .replace) <;>
                simp only [hRep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at run
              · exact Or.inr (Or.inr (Or.inl ⟨updated, rfl, by simp [run.symm]⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨updated, rfl, by simp [run.symm]⟩))
            | none =>
              simp only [hInc, hArr, hCol, hLife, guard, pure, Bind.bind, Option.bind,
                Bool.false_eq_true, ↓reduceIte] at run
              cases hCell : b.cells[v.cell]? with
              | none => simp [hCell] at run
              | some c =>
                simp only [hCell] at run
                exact Or.inr (Or.inr (Or.inr ⟨c, rfl, run⟩))

private theorem lifecycle_activeCount (b : Bank) (v : Event) (e updated : Endpoint)
    (ok : activeCount b ≤ b.activeLimit) (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (hLife : lifecycle b v e = some updated) :
    activeCount (setEndpoint b v.endpoint.endpoint updated) ≤ b.activeLimit := by
  unfold lifecycle at hLife
  cases hA : v.action <;> cases hM : e.membership <;>
    simp only [hA, hM, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLife
  all_goals first | contradiction | skip
  · -- retire on.active
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hdec := filter_set_dec b.endpoints v.endpoint.endpoint e
        { e with membership := .retiredOpen } (·.membership == .active) ep (by simp [hM]) rfl
      simp only [activeCount, setEndpoint] at ok ⊢; omega
    · simp at h1
  · -- seal on.retiredOpen
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with membership := .sealed } (·.membership == .active) ep (by simp [hM]; rfl)
      simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- detach on.sealed
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with membership := .detached } (·.membership == .active) ep (by simp [hM]; rfl)
      simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- destroy on.detached
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with membership := .destroying } (·.membership == .active) ep (by simp [hM]; rfl)
      simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- failed on.destroying
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with membership := .failed } (·.membership == .active) ep (by simp [hM]; rfl)
      simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- acknowledge on.destroying
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with membership := .acknowledged } (·.membership == .active) ep (by simp [hM]; rfl)
      simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- replace on.acknowledged
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · cases h2
      by_cases hlt : activeCount b < b.activeLimit
      · have hinc := filter_set_inc b.endpoints v.endpoint.endpoint e
          { incarnation := e.incarnation + 1, membership := .active }
          (·.membership == .active) ep (by simp [hM]) rfl
        simp only [hlt, ↓reduceIte]
        simp only [activeCount, setEndpoint] at hlt ⊢; omega
      · have hs := filter_set_same b.endpoints v.endpoint.endpoint e
          { incarnation := e.incarnation + 1, membership := .vacant }
          (·.membership == .active) ep (by simp [hM]; rfl)
        simp only [hlt, ↓reduceIte]
        simpa [activeCount, setEndpoint, hs] using ok
    · simp at h1
  · -- activate on.vacant
    obtain ⟨_, h1, h2⟩ := hLife; split at h1
    · rename_i hg; cases h2
      have hlt : activeCount b < b.activeLimit := by simp_all
      have hinc := filter_set_inc b.endpoints v.endpoint.endpoint e
        { e with membership := .active } (·.membership == .active) ep (by simp [hM]) rfl
      simp only [activeCount, setEndpoint] at hlt ⊢; omega
    · simp at h1

/-- Raw proposals preserve the active endpoint ceiling `activeCount ≤ activeLimit`
-/
theorem raw_active_limit_preserved (b q : Bank) (v : Event)
    (ok : activeCount b ≤ b.activeLimit) (run : propose b v = some q) :
    activeCount q ≤ q.activeLimit ∧ q.activeLimit = b.activeLimit := by
  rcases propose_cases b q v run with ⟨c, _, hLoc⟩ | ⟨e, ep, _, hCase⟩
  · obtain ⟨same, _, lim⟩ := local_queues b q v c hLoc
    exact ⟨by simp [activeCount, same, lim]; exact ok, lim⟩
  · rcases hCase with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, id, tail, _, rfl⟩ |
        ⟨updated, hLife, rfl⟩ | ⟨c, _, hTrans⟩
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with incoming := e.incoming ++ [b.next] } (·.membership == .active) ep rfl
      simpa [activeCount, setEndpoint, hs] using ok
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with returned := tail } (·.membership == .active) ep rfl
      simpa [activeCount, setEndpoint, hs] using ok
    · have hStep := lifecycle_activeCount b v e updated ok ep hLife
      cases (v.action == .replace) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨hStep, rfl⟩
      · exact ⟨hStep, rfl⟩
    · obtain ⟨hAct, hLim⟩ := transfer_activeCount b q v c e ep hTrans
      exact ⟨by omega, hLim⟩

/-- Arbitrary raw proposal traces never exceed the active endpoint ceiling `A`
-/
theorem raw_active_limit_history (b : Bank) (es : List Event)
    (ok : activeCount b ≤ b.activeLimit) :
    let q := es.foldl (fun a v => (propose a v).getD a) b
    activeCount q ≤ q.activeLimit ∧ q.activeLimit = b.activeLimit := by
  induction es generalizing b with
  | nil => exact ⟨ok, rfl⟩
  | cons v es ih =>
    change let q := es.foldl (fun a v => (propose a v).getD a) ((propose b v).getD b)
      activeCount q ≤ q.activeLimit ∧ q.activeLimit = b.activeLimit
    cases run : propose b v with
    | none => exact ih b ok
    | some q =>
      obtain ⟨hq, hlim⟩ := raw_active_limit_preserved b q v ok run
      obtain ⟨hfin, hlim2⟩ := ih q hq
      exact ⟨hfin, hlim2.trans hlim⟩

private theorem lifecycle_retiredCount (b : Bank) (v : Event) (e updated : Endpoint)
    (ok : retiredCount b ≤ b.extraLimit) (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (hLife : lifecycle b v e = some updated) :
    retiredCount (setEndpoint b v.endpoint.endpoint updated) ≤ b.extraLimit := by
  unfold lifecycle at hLife
  cases hA : v.action <;> cases hM : e.membership <;>
    simp only [hA, hM, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLife
  all_goals first | contradiction | skip
  all_goals
    obtain ⟨_, h1, h2⟩ := hLife
    split at h1
    · rename_i hg
      cases h2
      first
        | (have hinc := filter_set_inc b.endpoints v.endpoint.endpoint e
              { e with membership := .retiredOpen } (·.membership.retired) ep
              (by simp [hM, Membership.retired]) rfl
           have hlt : retiredCount b < b.extraLimit := by simp_all
           simp only [retiredCount, setEndpoint] at hlt ⊢; omega)
        | (simp only [retiredCount, setEndpoint] at ok ⊢
           refine Nat.le_trans (filter_set_le b.endpoints _ e _ (·.membership.retired) ep ?_) ok
           first
             | (intro _; simp [hM, Membership.retired]; done)
             | (intro h; exfalso; revert h
                by_cases hlt : activeCount b < b.activeLimit <;>
                  simp [hlt, Membership.retired]))
    · simp at h1

private theorem local_extra (b q : Bank) (v : Event) (c : Owner)
    (run : localStep b v c = some q) : q.endpoints = b.endpoints ∧ q.extraLimit = b.extraLimit := by
  simp only [localStep, guard, Bind.bind, Option.bind, pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> exact ⟨rfl, rfl⟩

private theorem transfer_retiredCount (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    retiredCount q = retiredCount b ∧ q.extraLimit = b.extraLimit := by
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop, Option.orElse_some, Option.some.injEq] at run
    subst a
    simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
    repeat' first | contradiction | split at pop | dsimp at pop
    all_goals cases pop
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨filter_set_same b.endpoints _ e _ (·.membership.retired) ep rfl, rfl⟩
  | none =>
    simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at run
    repeat' first | contradiction | split at run | dsimp at run
    all_goals cases run
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨filter_set_same b.endpoints _ e _ (·.membership.retired) ep rfl, rfl⟩

/-- Raw proposals preserve the retired-membership bound `retiredCount ≤ E` (eval-02 T04):
retirement is refused at bounded preflight once retired membership reaches `E`, every other
lifecycle step keeps or reduces retired membership, and queue and worker steps never change
membership. -/
theorem raw_retired_limit_preserved (b q : Bank) (v : Event)
    (ok : retiredCount b ≤ b.extraLimit) (run : propose b v = some q) :
    retiredCount q ≤ q.extraLimit ∧ q.extraLimit = b.extraLimit := by
  rcases propose_cases b q v run with ⟨c, _, hLoc⟩ | ⟨e, ep, _, hCase⟩
  · obtain ⟨same, lim⟩ := local_extra b q v c hLoc
    exact ⟨by simp [retiredCount, same, lim]; exact ok, lim⟩
  · rcases hCase with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, id, tail, _, rfl⟩ |
        ⟨updated, hLife, rfl⟩ | ⟨c, _, hTrans⟩
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with incoming := e.incoming ++ [b.next] } (·.membership.retired) ep rfl
      simpa [retiredCount, setEndpoint, hs] using ok
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with returned := tail } (·.membership.retired) ep rfl
      simpa [retiredCount, setEndpoint, hs] using ok
    · have hStep := lifecycle_retiredCount b v e updated ok ep hLife
      cases (v.action == .replace) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨hStep, rfl⟩
      · exact ⟨hStep, rfl⟩
    · obtain ⟨hRet, hLim⟩ := transfer_retiredCount b q v c e ep hTrans
      exact ⟨by omega, hLim⟩

/-- Arbitrary raw proposal traces never exceed the retired-connection capacity `E`. -/
theorem raw_retired_limit_history (b : Bank) (es : List Event)
    (ok : retiredCount b ≤ b.extraLimit) :
    let q := es.foldl (fun a v => (propose a v).getD a) b
    retiredCount q ≤ q.extraLimit ∧ q.extraLimit = b.extraLimit := by
  induction es generalizing b with
  | nil => exact ⟨ok, rfl⟩
  | cons v es ih =>
    change let q := es.foldl (fun a v => (propose a v).getD a) ((propose b v).getD b)
      retiredCount q ≤ q.extraLimit ∧ q.extraLimit = b.extraLimit
    cases run : propose b v with
    | none => exact ih b ok
    | some q =>
      obtain ⟨hq, hlim⟩ := raw_retired_limit_preserved b q v ok run
      obtain ⟨hfin, hlim2⟩ := ih q hq
      exact ⟨hfin, hlim2.trans hlim⟩

/-- Bounded preflight stop: once retired membership reaches `E`, retirement is disabled and
nothing is retired (eval-02 T04). -/
theorem retire_blocked_at_capacity (b : Bank) (l : Lease) (e : Endpoint)
    (full : b.extraLimit ≤ retiredCount b) :
    lifecycle b { actor := .transport, action := .retire, endpoint := l } e = none := by
  cases hm : e.membership <;> simp [lifecycle, hm, guard, Nat.not_lt.mpr full]

private theorem lookup_of_mem_nodup (rb : List (Nat × Nat)) (r lim : Nat)
    (hNodup : (rb.map Prod.fst).Nodup) (hMem : (r, lim) ∈ rb) :
    rb.lookup r = some lim := by
  induction rb with
  | nil => simp at hMem
  | cons p tail ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with heq | htail
    · cases heq; simp [List.lookup]
    · have hne : (r == k) = false := by
        apply beq_false_of_ne
        intro hEq
        subst hEq
        exact hNodup.1 (List.mem_map.mpr ⟨(r, lim), htail, rfl⟩)
      simp only [List.lookup, hne]
      exact ih hNodup.2 htail

private theorem localStep_routeBudget (b q : Bank) (v : Event) (c : Owner)
    (ok : routeBudgetOk b = true) (hCell : b.cells[v.cell]? = some c)
    (hLoc : localStep b v c = some q) : routeBudgetOk q = true := by
  simp only [routeBudgetOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok ⊢
  obtain ⟨⟨hNodup, hSum⟩, hAll⟩ := ok
  have hLeStep : ∀ (c' : Owner) (b' : Bank),
      b'.cells = b.cells.set v.cell c' → b'.routeBudgets = b.routeBudgets →
      b'.capacity = b.capacity → (charged c' = true → charged c = true) →
      c'.route = c.route ∨ charged c' = false →
      ((b'.routeBudgets.map Prod.fst).Nodup ∧
        b'.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ b'.capacity) ∧
      ∀ x ∈ b'.routeBudgets, routeUsed b' x.1 ≤ x.2 := by
    intro c' b' hCs hRb hCap hCh hRt
    rw [hRb, hCap]
    refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
    have hle := filter_set_le b.cells v.cell c c'
      (fun x => charged x && x.route == some r) hCell (by
        intro h; simp only [Bool.and_eq_true] at h ⊢
        rcases hRt with hr | hnf
        · rw [← hr]; exact ⟨hCh h.1, h.2⟩
        · rw [hnf] at h; cases h.1)
    simpa [routeUsed, hCs] using Nat.le_trans hle (hAll (r, lim) hMem)
  unfold localStep at hLoc
  cases hAct : v.action <;> cases hPh : c.phase <;>
    simp only [hAct, hPh, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLoc
  all_goals first | contradiction | skip
  · -- debit on.free
    obtain ⟨_, _, hBody⟩ := hLoc
    cases hVR : v.route with
    | none =>
      cases hEmpty : b.routeBudgets.isEmpty with
      | false => simp [hVR, hEmpty, failure] at hBody
      | true =>
      simp only [hVR, hEmpty, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hBody
      obtain ⟨_, _, hBody⟩ := hBody
      cases hBody
      refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
      have hSame := filter_set_same b.cells v.cell c
        { c with phase := .debited, tenure := b.next, route := none }
        (fun x => charged x && x.route == some r) hCell (by simp [charged, hPh])
      simpa [routeUsed, setOwner, hSame] using hAll (r, lim) hMem
    | some vr =>
      simp only [hVR] at hBody
      cases hEmpty : b.routeBudgets.isEmpty with
      | true =>
        have hNil : b.routeBudgets = [] := List.isEmpty_iff.mp hEmpty
        simp only [hEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hBody
        cases hBody
        simp [setOwner, hNil]
      | false =>
        simp only [hEmpty, Bool.not_false, ↓reduceIte] at hBody
        cases hLook : b.routeBudgets.lookup vr with
        | none => rw [hLook] at hBody; simp at hBody
        | some vlim =>
          rw [hLook] at hBody
          simp only [Option.bind_eq_some_iff] at hBody
          obtain ⟨_, hLtG, hEq⟩ := hBody
          split at hLtG
          · rename_i hLt
            cases hEq
            refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
            by_cases hEqR : r = vr
            · subst hEqR
              have hLookEq := lookup_of_mem_nodup b.routeBudgets r lim hNodup hMem
              rw [hLookEq] at hLook; cases hLook
              have hInc := filter_set_inc b.cells v.cell c
                { c with phase := .debited, tenure := b.next, route := some r }
                (fun x => charged x && x.route == some r) hCell
                (by simp [charged, hPh]) (by simp [charged])
              simp only [routeUsed, setOwner] at hLt ⊢; omega
            · have hne : (some vr == some r) = false :=
                beq_false_of_ne (fun heq => hEqR (Option.some.inj heq).symm)
              have hSame := filter_set_same b.cells v.cell c
                { c with phase := .debited, tenure := b.next, route := some vr }
                (fun x => charged x && x.route == some r) hCell
                (by simp [charged, hPh, hne])
              simpa [routeUsed, setOwner, hSame] using hAll (r, lim) hMem
          · simp at hLtG
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (fun _ => by simp [charged, hPh]) (Or.inl rfl)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (by simp [charged]) (Or.inr rfl)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (by simp [charged]) (Or.inr rfl)
  · cases hSam : c.sample with
    | none => simp [hSam] at hLoc
    | some id =>
      simp only [hSam, Option.bind_eq_some_iff] at hLoc
      obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
      exact hLeStep _ _ rfl rfl rfl (fun _ => by simp [charged, hPh]) (Or.inl rfl)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (fun _ => by simp [charged, hPh]) (Or.inl rfl)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (by simp [charged]) (Or.inr rfl)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact hLeStep _ _ rfl rfl rfl (by simp [charged]) (Or.inr rfl)

private theorem transfer_routeBudget (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ok : routeBudgetOk b = true) (hCell : b.cells[v.cell]? = some c)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    routeBudgetOk q = true := by
  simp only [routeBudgetOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok ⊢
  obtain ⟨⟨hNodup, hSum⟩, hAll⟩ := ok
  have hPres : ∀ (c' : Owner) (e' : Endpoint),
      c'.route = c.route → (charged c' = true → charged c = true) →
      ((b.routeBudgets.map Prod.fst).Nodup ∧
        b.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ b.capacity) ∧
      ∀ x ∈ b.routeBudgets, routeUsed (setEndpoint (setOwner b v.cell c')
        v.endpoint.endpoint e') x.1 ≤ x.2 := by
    intro c' e' hR hCh
    refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
    have hle := filter_set_le b.cells v.cell c c'
      (fun x => charged x && x.route == some r) hCell
      (by intro h; simp only [Bool.and_eq_true, hR] at h ⊢; exact ⟨hCh h.1, h.2⟩)
    exact Nat.le_trans hle (hAll (r, lim) hMem)
  have hPresOwner : ∀ (c' : Owner),
      c'.route = c.route → (charged c' = true → charged c = true) →
      ((b.routeBudgets.map Prod.fst).Nodup ∧
        b.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ b.capacity) ∧
      ∀ x ∈ b.routeBudgets, routeUsed (setOwner b v.cell c') x.1 ≤ x.2 := by
    intro c' hR hCh
    refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
    have hle := filter_set_le b.cells v.cell c c'
      (fun x => charged x && x.route == some r) hCell
      (by intro h; simp only [Bool.and_eq_true, hR] at h ⊢; exact ⟨hCh h.1, h.2⟩)
    exact Nat.le_trans hle (hAll (r, lim) hMem)
  cases hAcq : acquireSample b v c e with
  | some a =>
    simp only [hAcq, Option.orElse_some, Option.some.injEq] at run
    subst a
    unfold acquireSample at hAcq
    simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at hAcq
    obtain ⟨_, _, _, _, hArm⟩ := hAcq
    cases hA : v.action <;> cases hP : c.phase <;> simp only [hA, hP] at hArm
    all_goals first | contradiction | skip
    · cases hArm
      exact hPresOwner _ rfl (fun _ => by simp [charged, hP])
    · simp only [Option.bind_eq_some_iff] at hArm
      obtain ⟨_, _, hPop⟩ := hArm
      cases hInc : e.incoming with
      | nil =>
        simp only [hInc, Option.some.injEq] at hPop; subst hPop
        refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
        have hle := filter_set_le b.cells v.cell c { tally := c.tally }
          (fun x => charged x && x.route == some r) hCell (by simp [charged])
        exact Nat.le_trans hle (hAll (r, lim) hMem)
      | cons id rest =>
        simp only [hInc, Option.some.injEq] at hPop; subst hPop
        exact hPres _ _ rfl (fun _ => by simp [charged, hP])
  | none =>
    simp only [hAcq, Option.orElse_none] at run
    unfold workerStep at run
    simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at run
    obtain ⟨_, _, hArm⟩ := run
    cases hA : v.action <;> cases hP : c.phase <;>
      simp only [hA, hP, Option.bind_eq_some_iff] at hArm
    all_goals first | contradiction | skip
    · cases hArm; exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
      exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, hW⟩ := hArm
      cases hWin : winner b.capacity e <;> simp only [hWin, Option.some.injEq] at hW
      · subst hW; exact hPres _ _ rfl (fun _ => by simp [charged, hP])
      · subst hW; exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
      exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, _, _, hS⟩ := hArm
      cases hSam : c.sample with
      | none => simp [hSam] at hS
      | some id =>
        simp only [hSam, Option.some.injEq] at hS; subst hS
        exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · cases hArm; exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
      exact hPres _ _ rfl (fun _ => by simp [charged, hP])
    · cases hArm; exact hPresOwner _ rfl (fun _ => by simp [charged, hP])
    · cases hArm; exact hPresOwner _ rfl (fun _ => by simp [charged, hP])
    · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
      exact hPres _ _ rfl (fun _ => by simp [charged, hP])

/-- Raw proposals preserve per-route owner budgets (`routeBudgetOk`) across every step
-/
theorem raw_route_budget_preserved (b q : Bank) (v : Event)
    (ok : routeBudgetOk b = true) (run : propose b v = some q) :
    routeBudgetOk q = true := by
  rcases propose_cases b q v run with ⟨c, hCell, hLoc⟩ | ⟨e, _, _, hCase⟩
  · exact localStep_routeBudget b q v c ok hCell hLoc
  · rcases hCase with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, id, tail, _, rfl⟩ |
        ⟨updated, _, rfl⟩ | ⟨c, hCell, hTrans⟩
    · exact ok
    · exact ok
    · cases (v.action == .replace) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ok
    · exact transfer_routeBudget b q v c e ok hCell hTrans

/-- Arbitrary raw proposal traces preserve per-route owner budgets. -/
theorem raw_route_budget_history (b : Bank) (es : List Event)
    (ok : routeBudgetOk b = true) :
    routeBudgetOk (es.foldl (fun a v => (propose a v).getD a) b) = true := by
  induction es generalizing b with
  | nil => exact ok
  | cons v es ih =>
    rw [List.foldl_cons]
    cases run : propose b v with
    | none => exact ih b ok
    | some q => exact ih q (raw_route_budget_preserved b q v ok run)

private theorem cell_sample_none_of_not_armed (b : Bank) (i : Nat) (c : Owner)
    (ok : valid b = true) (hCell : b.cells[i]? = some c)
    (hNotArmed : c.phase = .reserved ∨ c.phase = .pinned) : c.sample = none := by
  simp only [valid, Bool.and_eq_true] at ok
  have hDisc := ok.2.1.1
  simp only [disciplined, controls, Bool.and_eq_true, List.all_eq_true] at hDisc
  have hCellAll := hDisc.1.1.1.1.1.2
  have hMapMem : (producerView c, i) ∈ (b.cells.map producerView).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hCell]
  have hRow := hCellAll (producerView c, i) hMapMem
  rcases hNotArmed with hp | hp <;> simp [producerView, hp] at hRow
  · exact hRow.1.1.2
  · exact hRow.1.1.2

private theorem no_future_lease (b : Bank) (j : Nat) (e : Endpoint)
    (ok : valid b = true) (hEp : b.endpoints[j]? = some e) :
    (b.cells.filter fun c =>
      c.lease == some ⟨j, e.incarnation + 1⟩ && c.sample.isSome) = [] := by
  simp only [valid, Bool.and_eq_true] at ok
  have hDisc := ok.2.1.1
  simp only [disciplined, controls, Bool.and_eq_true, List.all_eq_true] at hDisc
  have hCellAll := hDisc.1.1.1.1.1.2
  rw [List.filter_eq_nil_iff]
  intro c hCMem
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hLease _
  obtain ⟨i, hGet⟩ := List.mem_iff_getElem?.mp hCMem
  have hMapMem : (producerView c, i) ∈ (b.cells.map producerView).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hGet]
  have hRow := hCellAll (producerView c, i) hMapMem
  have hLeaseSame : (producerView c).lease = some ⟨j, e.incarnation + 1⟩ := by
    unfold producerView; split <;> simpa using hLease
  have hCheck := hRow.2
  simp only [hLeaseSame, Option.all_some, List.getElem?_map, hEp, Option.map_some,
    Option.any_some, endpointView, Bool.and_eq_true, beq_iff_eq] at hCheck
  omega

private theorem occ_of_owner_le (b : Bank) (i : Nat) (c c' : Owner)
    (hOcc : occupancyBound b = true) (hCell : b.cells[i]? = some c)
    (hSub : ∀ l : Lease, (c'.lease == some l && c'.sample.isSome) = true →
      (c.lease == some l && c.sample.isSome) = true) :
    occupancyBound (setOwner b i c') = true := by
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
  intro ⟨ep', k⟩ hmem
  have hOld := hOcc (ep', k) hmem
  have hle := filter_set_le b.cells i c c'
    (fun x => x.lease == some ⟨k, ep'.incarnation⟩ && x.sample.isSome) hCell
    (hSub ⟨k, ep'.incarnation⟩)
  simp only [occupied, setOwner] at hOld ⊢
  omega

private theorem occ_of_ep_same (b : Bank) (i j : Nat) (c c' : Owner) (e e' : Endpoint)
    (hOcc : occupancyBound b = true) (hCell : b.cells[i]? = some c)
    (hEp : b.endpoints[j]? = some e)
    (hInc : e'.incarnation = e.incarnation)
    (hInLen : e'.incoming.length = e.incoming.length)
    (hRetLen : e'.returned.length = e.returned.length)
    (hSub : ∀ l : Lease, (c'.lease == some l && c'.sample.isSome) = true →
      (c.lease == some l && c.sample.isSome) = true) :
    occupancyBound (setEndpoint (setOwner b i c') j e') = true := by
  have hj : j < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
  intro ⟨ep', k⟩ hmem
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only [setEndpoint, setOwner] at hmem
  have hle : ∀ l : Lease,
      ((b.cells.set i c').filter fun x => x.lease == some l && x.sample.isSome).length ≤
      (b.cells.filter fun x => x.lease == some l && x.sample.isSome).length := fun l =>
    filter_set_le b.cells i c c' (fun x => x.lease == some l && x.sample.isSome) hCell (hSub l)
  by_cases hkj : k = j
  · subst k
    rw [List.getElem?_set_self hj] at hmem
    cases hmem
    have hOld := hOcc (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; simpa using hEp)
    have hL := hle ⟨j, e.incarnation⟩
    simp only [occupied, setEndpoint, setOwner, hInc, hInLen, hRetLen] at hOld ⊢
    omega
  · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
    have hOld := hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    have hL := hle ⟨k, ep'.incarnation⟩
    simp only [occupied, setEndpoint, setOwner] at hOld ⊢
    omega

private theorem localStep_occupancy (b q : Bank) (v : Event) (c : Owner)
    (hOcc : occupancyBound b = true) (hCell : b.cells[v.cell]? = some c)
    (hLoc : localStep b v c = some q) : occupancyBound q = true := by
  unfold localStep at hLoc
  cases hA : v.action <;> cases hP : c.phase <;>
    simp only [hA, hP, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLoc
  all_goals first | contradiction | skip
  · -- debit on.free
    obtain ⟨_, _, hBody⟩ := hLoc
    cases hVR : v.route with
    | none =>
      cases hEmpty : b.routeBudgets.isEmpty with
      | false => simp [hVR, hEmpty, failure] at hBody
      | true =>
      simp only [hVR, hEmpty, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hBody
      obtain ⟨_, _, hBody⟩ := hBody
      cases hBody
      exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
    | some vr =>
      simp only [hVR] at hBody
      cases hEmpty : b.routeBudgets.isEmpty with
      | true =>
        simp only [hEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hBody
        cases hBody
        exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
      | false =>
        simp only [hEmpty, Bool.not_false, ↓reduceIte] at hBody
        cases hLook : b.routeBudgets.lookup vr with
        | none => simp [hLook] at hBody
        | some vlim =>
          simp only [hLook, Option.bind_eq_some_iff] at hBody
          obtain ⟨_, _, hEq⟩ := hBody; cases hEq
          exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)
  · cases hSam : c.sample with
    | none => simp [hSam] at hLoc
    | some id =>
      simp only [hSam, Option.bind_eq_some_iff] at hLoc
      obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
      exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simpa [hSam] using h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
  · obtain ⟨_, _, hEq⟩ := hLoc; cases hEq
    exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)

private theorem lifecycle_occupancy (b : Bank) (v : Event) (e updated : Endpoint)
    (ok : valid b = true) (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hLife : lifecycle b v e = some updated) :
    occupancyBound (setEndpoint b v.endpoint.endpoint updated) = true := by
  have hOcc : occupancyBound b = true := by
    simp only [valid, Bool.and_eq_true] at ok; exact ok.2.2
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
  intro ⟨ep', k⟩ hmem
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only [setEndpoint] at hmem
  by_cases hkj : k = v.endpoint.endpoint
  · subst k
    rw [List.getElem?_set_self hj] at hmem
    cases hmem
    have hOld := hOcc (e, v.endpoint.endpoint)
      (by rw [List.mem_zipIdx_iff_getElem?]; simpa using hEp)
    unfold lifecycle at hLife
    cases hA : v.action <;> cases hM : e.membership <;>
      simp only [hA, hM, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLife
    all_goals first | contradiction | skip
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq
      have hNoF := no_future_lease b v.endpoint.endpoint e ok hEp
      dsimp only [occupied, setEndpoint]
      rw [hNoF]
      simp
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq; exact hOld
  · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
    exact hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])

/-- From any valid state, every raw `propose` transition preserves per-incarnation occupancy
`occupied ≤ publisher`. -/
theorem raw_occupancy_preserved (b q : Bank) (v : Event)
    (ok : valid b = true) (run : propose b v = some q) :
    occupancyBound q = true := by
  have hOcc : occupancyBound b = true := by
    simp only [valid, Bool.and_eq_true] at ok; exact ok.2.2
  rcases propose_cases b q v run with ⟨c, hCell, hLoc⟩ | ⟨e, ep, hIncEq, hCase⟩
  · exact localStep_occupancy b q v c hOcc hCell hLoc
  · have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp ep).1
    rcases hCase with ⟨_, _, _, _, hLt, rfl⟩ | ⟨_, _, id, tail, hRet, rfl⟩ |
        ⟨updated, hLife, rfl⟩ | ⟨c, hCell, hTrans⟩
    · simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
      intro ⟨ep', k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [setEndpoint] at hmem
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hmem; cases hmem
        have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
          cases hv : v.endpoint; simp [hv] at hIncEq; simp [hIncEq]
        dsimp only [occupied, setEndpoint] at hLt ⊢
        rw [hLeaseEq]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        exact hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
      intro ⟨ep', k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [setEndpoint] at hmem
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hmem; cases hmem
        have hOld := hOcc (e, v.endpoint.endpoint)
          (by rw [List.mem_zipIdx_iff_getElem?]; simpa using ep)
        dsimp only [occupied, setEndpoint] at hOld ⊢
        rw [hRet] at hOld
        simp only [List.length_cons] at hOld
        omega
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        exact hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · have hLO := lifecycle_occupancy b v e updated ok ep hLife
      cases (v.action == .replace) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hLO
      · exact hLO
    · cases hAcq : acquireSample b v c e with
      | some a =>
        simp only [hAcq, Option.orElse_some, Option.some.injEq] at hTrans
        subst a
        unfold acquireSample at hAcq
        simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at hAcq
        obtain ⟨_, _, _, _, hArm⟩ := hAcq
        cases hA : v.action <;> cases hP : c.phase <;> simp only [hA, hP] at hArm
        all_goals first | contradiction | skip
        · cases hArm
          have hNone := cell_sample_none_of_not_armed b v.cell c ok hCell (Or.inl hP)
          exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp [hNone] at h)
        · simp only [Option.bind_eq_some_iff] at hArm
          obtain ⟨_, hLeaseG, hPop⟩ := hArm
          split at hLeaseG
          · rename_i hLeaseB
            have hNone := cell_sample_none_of_not_armed b v.cell c ok hCell (Or.inr hP)
            cases hIncList : e.incoming with
            | nil =>
              simp only [hIncList, Option.some.injEq] at hPop; subst hPop
              exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)
            | cons id rest =>
              simp only [hIncList, Option.some.injEq] at hPop; subst hPop
              simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
              intro ⟨ep', k⟩ hmem
              rw [List.mem_zipIdx_iff_getElem?] at hmem
              simp only [setEndpoint, setOwner] at hmem
              by_cases hkj : k = v.endpoint.endpoint
              · subst k; rw [List.getElem?_set_self hj] at hmem; cases hmem
                have hOld := hOcc (e, v.endpoint.endpoint)
                  (by rw [List.mem_zipIdx_iff_getElem?]; simpa using ep)
                have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
                  cases hv : v.endpoint; simp [hv] at hIncEq; simp [hIncEq]
                have hIncF := filter_set_inc b.cells v.cell c
                  { c with phase := .live, sample := some id }
                  (fun x => x.lease == some v.endpoint && x.sample.isSome) hCell
                  (by simp [hNone]) (by simp [beq_iff_eq.mp hLeaseB])
                dsimp only [occupied, setEndpoint, setOwner] at hOld ⊢
                rw [hLeaseEq] at hOld ⊢
                rw [hIncList] at hOld
                simp only [List.length_cons] at hOld
                omega
              · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
                have hOld := hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
                have hNeLease : v.endpoint ≠ ⟨k, ep'.incarnation⟩ := by
                  intro heq; apply hkj; exact congrArg Lease.endpoint heq.symm
                have hSame := filter_set_same b.cells v.cell c
                  { c with phase := .live, sample := some id }
                  (fun x => x.lease == some ⟨k, ep'.incarnation⟩ && x.sample.isSome) hCell (by
                    have hne : (some v.endpoint == some (⟨k, ep'.incarnation⟩ : Lease)) = false :=
                      beq_false_of_ne (fun h => hNeLease (Option.some.inj h))
                    simp [hNone, beq_iff_eq.mp hLeaseB, hne])
                simpa [occupied, setEndpoint, setOwner, hSame] using hOld
          · simp at hLeaseG
      | none =>
        simp only [hAcq, Option.orElse_none] at hTrans
        unfold workerStep at hTrans
        simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at hTrans
        obtain ⟨_, hGuard, hArm⟩ := hTrans
        split at hGuard
        · rename_i hGuardB
          have hLeaseEqC : c.lease = some v.endpoint := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hGuardB; exact hGuardB.2
          cases hA : v.action <;> cases hP : c.phase <;>
            simp only [hA, hP, Option.bind_eq_some_iff] at hArm
          all_goals first | contradiction | skip
          · cases hArm
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
          · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
          · obtain ⟨_, _, hW⟩ := hArm
            cases hWin : winner b.capacity e <;> simp only [hWin, Option.some.injEq] at hW
            · subst hW
              exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
                rfl rfl rfl (fun _ h => h)
            · subst hW
              exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
                rfl rfl rfl (fun _ h => h)
          · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
          · obtain ⟨_, _, _, _, hS⟩ := hArm
            cases hSam : c.sample with
            | none => simp [hSam] at hS
            | some id =>
              simp only [hSam, Option.some.injEq] at hS; subst hS
              have hCv := commit_valid b v.cell id v.endpoint c e ok hCell ep
                hIncEq hP hLeaseEqC hSam
              simp only [valid, Bool.and_eq_true] at hCv
              exact hCv.2.2
          · cases hArm
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
          · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
          · cases hArm
            exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => h)
          · cases hArm
            exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)
          · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
        · simp at hGuard

/-- A budgeted receiver never acquires without a route charge: an unrouted debit is disabled
(eval-02 T10 / eval-05 E05-08). -/
theorem debit_requires_route (b : Bank) (i : Nat) (c : Owner)
    (budgeted : b.routeBudgets.isEmpty = false) :
    localStep b { actor := .transport, action := .debit, cell := i } c = none := by
  cases hp : c.phase <;> simp [localStep, guard, hp, budgeted, failure]

/-- A debit naming an unconfigured route on a budgeted receiver is disabled. -/
theorem debit_unknown_route_refused (b : Bank) (i r : Nat) (c : Owner)
    (budgeted : b.routeBudgets.isEmpty = false) (unknown : b.routeBudgets.lookup r = none) :
    localStep b { actor := .transport, action := .debit, cell := i, route := some r } c = none := by
  cases hp : c.phase <;> simp [localStep, guard, hp, budgeted, unknown]

/-- Every checked history keeps exact route attribution and the per-route partition of `H`. -/
theorem history_attributed (b : Bank) (es : List Event) (ok : valid b) :
    routeAttributed (es.foldl step b) = true := by
  have inv := history_valid b es ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.1.1.1.2

/-- Every checked history keeps retired membership within `E`. -/
theorem history_retired_bound (b : Bank) (es : List Event) (ok : valid b) :
    retiredCount (es.foldl step b) ≤ (es.foldl step b).extraLimit := by
  have inv := history_valid b es ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.1.1.1.1.1.2

private theorem lookup_isSome_mem (rb : List (Nat × Nat)) (r : Nat)
    (h : (rb.lookup r).isSome = true) : r ∈ rb.map Prod.fst := by
  induction rb with
  | nil => simp at h
  | cons p tail ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : r = k
    · simp [hk]
    · have hne : (r == k) = false := by simpa using hk
      simp only [List.lookup, hne] at h
      simp [ih h]

private theorem sum_map_add' {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_zero' {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sum_map_congr' {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

private theorem sum_indicator (keys : List Nat) (r : Nat) (nd : keys.Nodup) (mem : r ∈ keys) :
    (keys.map fun k => if k = r then 1 else 0).sum = 1 := by
  induction keys with
  | nil => simp at mem
  | cons k ks ih =>
    rw [List.nodup_cons] at nd
    by_cases hk : k = r
    · subst hk
      have zero : (ks.map fun k' => if k' = k then 1 else 0).sum = 0 :=
        sum_map_zero' ks _ (fun y hy => by
          have : y ≠ k := fun e => nd.1 (e ▸ hy)
          simp [this])
      simp [zero]
    · have m : r ∈ ks := by
        rcases List.mem_cons.mp mem with e | e
        · exact absurd e.symm hk
        · exact e
      simp [hk, ih nd.2 m]

private theorem partition (keys : List Nat) (nd : keys.Nodup) (cs : List Owner)
    (attr : ∀ c ∈ cs, charged c = true → ∃ r, c.route = some r ∧ r ∈ keys) :
    (keys.map fun r => (cs.filter fun c => charged c && c.route == some r).length).sum =
      (cs.filter charged).length := by
  induction cs with
  | nil => exact sum_map_zero' keys _ (fun _ _ => rfl)
  | cons c cs ih =>
    have ih' := ih (fun x hx => attr x (List.mem_cons_of_mem _ hx))
    have split : ∀ r, ((c :: cs).filter fun c => charged c && c.route == some r).length =
        (if (charged c && c.route == some r) = true then 1 else 0) +
          (cs.filter fun c => charged c && c.route == some r).length := by
      intro r
      by_cases h : (charged c && c.route == some r) = true
      · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons]; omega
      · have h' : (charged c && c.route == some r) = false := by simpa using h
        simp only [List.filter_cons, h', Bool.false_eq_true, ↓reduceIte]; simp
    rw [sum_map_congr' keys _ _ (fun r _ => split r), sum_map_add' keys _ _, ih']
    by_cases hc : charged c = true
    · obtain ⟨r, hr, mem⟩ := attr c (List.mem_cons_self) hc
      have ind : (keys.map fun k => if (charged c && c.route == some k) = true then 1 else 0).sum =
          1 := by
        refine (sum_map_congr' keys _ _ ?_).trans (sum_indicator keys r nd mem)
        intro k _
        by_cases e : k = r
        · subst e; simp [hc, hr]
        · have : (some r == some k) = false := by simp; exact fun h => e h.symm
          simp [hc, hr, e, this]
      rw [ind]
      simp only [List.filter_cons, hc, ↓reduceIte, List.length_cons]; omega
    · have hcf : charged c = false := by simpa using hc
      have zero : (keys.map fun k => if (charged c && c.route == some k) = true then 1 else 0).sum =
          0 := sum_map_zero' keys _ (fun k _ => by simp [hcf])
      rw [zero]
      simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte]; simp

/-- Exact attribution partitions aggregate use among configured routes (eval-02 T10, eval-05
E05-08): on a valid budgeted bank every charged owner, including refused, forgotten and faulted
ones, is counted against exactly one configured route, so the route charges sum to `used`. -/
theorem route_charges_partition (b : Bank) (ok : valid b) (budgeted : b.routeBudgets ≠ []) :
    (b.routeBudgets.map fun p => routeUsed b p.1).sum = used b := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have rbOk := ok.1.1.1.1.1.2
  have attrOk := ok.1.1.1.1.2
  simp only [routeBudgetOk, Bool.and_eq_true, decide_eq_true_eq] at rbOk
  have nd := rbOk.1.1
  have nonEmpty : b.routeBudgets.isEmpty = false := by
    cases h : b.routeBudgets with
    | nil => exact absurd h budgeted
    | cons _ _ => rfl
  simp only [routeAttributed, nonEmpty, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at attrOk
  have attr : ∀ c ∈ b.cells, charged c = true →
      ∃ r, c.route = some r ∧ r ∈ b.routeBudgets.map Prod.fst := by
    intro c mem hc
    rcases attrOk c mem with h | h
    · rw [hc] at h; cases h
    · cases hr : c.route with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        exact ⟨r, rfl, lookup_isSome_mem _ _ (by simpa using h)⟩
  have := partition (b.routeBudgets.map Prod.fst) nd b.cells attr
  simp only [List.map_map] at this
  exact this

private theorem commitStep_valid (b q : Bank) (v : Event) (run : commitStep b v = some q) :
    valid q = true := by
  unfold commitStep at run
  split at run
  · split at run
    · cases run; assumption
    · cases run
  · cases run

private theorem acquireOwner_valid (b q : Bank) (i : Nat) (l : Lease) (r : Nat)
    (run : acquireOwner b i l r = some q) : valid q = true := by
  simp only [acquireOwner, Bind.bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, _, _, _, h3⟩ := run
  exact commitStep_valid _ _ _ h3

private theorem guard_some_iff (c : Bool) (u : Unit) :
    ((if c = true then some () else failure) = some u) ↔ c = true := by
  cases c <;> simp [failure]

private theorem receiveHead_valid (b : Bank) (i : Nat) (l : Lease) (h : Handle) (r : Limits)
    (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) (res : Option Message)
    (q : Bank) (run : receiveHead b i l h r fetch decode = some (res, q)) : valid q = true := by
  unfold receiveHead at run
  simp only [guard, Bind.bind, pure] at run
  repeat' first
    | contradiction
    | (simp only [Option.bind_some] at run)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at run; obtain ⟨_, rfl⟩ := run; assumption)
    | (rw [Option.bind_eq_some_iff] at run; obtain ⟨_, _, run⟩ := run)
    | (split at run)
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    simp only [guard_some_iff] at *
    assumption

private theorem prepareCell_valid (b b0 : Bank) (i : Nat) (l : Lease)
    (ok : valid b = true) (run : prepareCell b l = some (i, b0)) : valid b0 = true := by
  unfold prepareCell at run
  cases hf : freeCell b with
  | some j =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at run
    exact run.2 ▸ ok
  | none =>
    simp only [hf] at run
    cases hd : doneCell b with
    | none => simp [hd] at run
    | some j =>
      simp only [hd, Option.map_eq_some_iff] at run
      obtain ⟨q, hStep, hEq⟩ := run
      have hq : q = b0 := (Prod.mk.inj hEq).2
      subst hq
      exact commitStep_valid _ _ _ hStep

/-- Every bank produced by the call-level pull loop is valid: each transition goes through the
checked commit boundary (`prepareCell` and `acquireOwner`) and `receiveHead` installs only
valid successors. -/
theorem pullCall_valid (b : Bank) (l : Lease) (h : Handle) (r : Limits) (fetch : Nat → Frame)
    (decode : Bytes → Option Metadata.Decoded) (n : Nat) (ok : valid b = true) :
    valid (pullCall b l h r fetch decode n).2 = true := by
  induction n generalizing b with
  | zero => exact ok
  | succ k ih =>
    simp only [pullCall]
    split; · exact ok
    split; · exact ok
    split; · exact ok
    rename_i i b0 hp
    have vb0 := prepareCell_valid b b0 i l ok hp
    split; · exact vb0
    rename_i b3 ha
    have vb3 := acquireOwner_valid b0 b3 i l h.route.number ha
    split
    · exact vb3
    · rename_i m a hr; exact receiveHead_valid _ _ _ _ _ _ _ _ _ hr
    · rename_i a hr
      have va := receiveHead_valid _ _ _ _ _ _ _ _ _ hr
      split
      · exact ih a va
      · exact va

/-- No extra peek: with the work budget spent, the call examines nothing and changes nothing. -/
theorem pullCall_no_peek (b : Bank) (l : Lease) (h : Handle) (r : Limits) (fetch : Nat → Frame)
    (decode : Bytes → Option Metadata.Decoded) :
    pullCall b l h r fetch decode 0 = (.workLimit, b) := rfl

/-- Genuine `H` exhaustion at call entry is refused before ownership of any sample is taken, as
an error carrying a `UCode` (`req~ssr-binding-iceoryx2-genuine-h-exhaustion-refused~2`). -/
theorem pullCall_entry_exhaustion (b : Bank) (l : Lease) (h : Handle) (r : Limits)
    (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) (n : Nat)
    (exhausted : hCredit b = false) :
    pullCall b l h r fetch decode (n + 1) = (.hExhausted, b) ∧
      PullOutcome.hExhausted.code = some .resourceExhausted := by
  simp [pullCall, exhausted, PullOutcome.code]

/-- A full route budget stops acquisition on that route even while `H` has credit
(`req~ssr-binding-iceoryx2-concurrent-receive-ordinary-path~2`). -/
theorem pullCall_route_exhaustion (b : Bank) (l : Lease) (h : Handle) (r : Limits)
    (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) (n : Nat)
    (credit : hCredit b = true) (full : routeCredit b h.route.number = false) :
    pullCall b l h r fetch decode (n + 1) = (.routeExhausted, b) := by
  simp [pullCall, credit, full]

/-- Progress after a refusal: while work and both credits remain, a refused sample keeps its
charge and the same call advances to the next queued sample with one less unit of work. -/
theorem pullCall_refusal_advances (b b3 a : Bank) (l : Lease) (h : Handle) (r : Limits)
    (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) (n i : Nat)
    (credit : hCredit b = true) (route : routeCredit b h.route.number = true)
    (cell : freeCell b = some i) (acq : acquireOwner b i l h.route.number = some b3)
    (refused : receiveHead b3 i l h r fetch decode = some (none, a))
    (ready : (a.cells[i]?.map (·.phase)) = some .ready) :
    pullCall b l h r fetch decode (n + 1) = pullCall a l h r fetch decode n := by
  simp [pullCall, prepareCell, credit, route, cell, acq, refused, ready]

/-- R04 soundness theorem: `pullCall` returns `.hExhausted` ONLY when the aggregate `H` credit
check actually fails (`hCredit = false`) at the acquisition in question — never because an
unreclaimed `DONE` cell hid available credit. -/
theorem pullCall_hExhausted_implies_no_credit (b : Bank) (l : Lease) (h : Handle)
    (r : Limits) (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) (n : Nat)
    (hEx : (pullCall b l h r fetch decode n).1 = .hExhausted) :
    hCredit (pullCall b l h r fetch decode n).2 = false := by
  induction n generalizing b with
  | zero => simp [pullCall] at hEx
  | succ k ih =>
    unfold pullCall at hEx ⊢
    cases hc : hCredit b with
    | false => simp [hc]
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEx ⊢
      cases hr : routeCredit b h.route.number with
      | false => simp [hr] at hEx
      | true =>
        simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEx ⊢
        cases hp : prepareCell b l with
        | none => simp [hp] at hEx
        | some ib =>
          obtain ⟨i, b0⟩ := ib
          simp only [hp] at hEx ⊢
          cases ha : acquireOwner b0 i l h.route.number with
          | none => simp [ha] at hEx
          | some b3 =>
            simp only [ha] at hEx ⊢
            cases hrh : receiveHead b3 i l h r fetch decode with
            | none => simp [hrh] at hEx
            | some res =>
              obtain ⟨optM, a⟩ := res
              simp only [hrh] at hEx ⊢
              cases optM with
              | some m => simp at hEx
              | none =>
                cases hRd : ((a.cells[i]?.map (·.phase)) == some .ready) with
                | false => simp [hRd] at hEx
                | true =>
                  simp only [hRd, ↓reduceIte] at hEx ⊢
                  exact ih a hEx

private theorem filter_lt_len_exists_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length < xs.length → ∃ x ∈ xs, p x = false := by
  intro xs hlt
  induction xs with
  | nil => simp at hlt
  | cons y ys ih =>
    cases hp : p y with
    | false => exact ⟨y, List.mem_cons_self, hp⟩
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at hlt
      obtain ⟨x, hx, hpx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- Pigeonhole lemma for reachable valid banks: whenever `valid b = true` and aggregate `H`
credit remains (`hCredit b = true`), at least one owner cell is in `.free` or `.done`, so
either `freeCell b` or `doneCell b` succeeds. -/
theorem valid_hCredit_has_free_or_done (b : Bank) (ok : valid b = true)
    (credit : hCredit b = true) :
    (freeCell b).isSome = true ∨ (doneCell b).isSome = true := by
  have hLen : b.cells.length = b.capacity := by
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1.1.1.1.1.1.1.1.1.1.2
  have hUsed : used b < b.cells.length := by
    simp only [hCredit, Bool.and_eq_true, decide_eq_true_eq] at credit
    rw [hLen]
    exact credit.2
  obtain ⟨c, hMem, hUncharged⟩ := filter_lt_len_exists_false charged b.cells hUsed
  have hPh : c.phase = .free ∨ c.phase = .done := by
    unfold charged at hUncharged
    cases hp : c.phase <;> simp [hp] at hUncharged ⊢
  rcases hPh with hFree | hDone
  · left
    unfold freeCell
    cases hf : b.cells.findIdx? (·.phase == .free) with
    | some _ => rfl
    | none =>
      have hNone := List.findIdx?_eq_none_iff.mp hf c hMem
      simp [hFree] at hNone
  · right
    unfold doneCell
    cases hd : b.cells.findIdx? (·.phase == .done) with
    | some _ => rfl
    | none =>
      have hNone := List.findIdx?_eq_none_iff.mp hd c hMem
      simp [hDone] at hNone

/-- When `prepareCell` reclaims a `DONE` cell (`freeCell b = none`, `doneCell b = some i`),
it preserves `valid`, never repays `debits` or `repayments` a second time, and leaves cell
`i` in `.free` ready for `acquireOwner`. -/
theorem prepareCell_reclaims_done_once (b b0 : Bank) (i : Nat) (l : Lease)
    (hNoFree : freeCell b = none) (hDone : doneCell b = some i)
    (hPrep : prepareCell b l = some (i, b0)) :
    valid b0 = true ∧ b0.debits = b.debits ∧ b0.repayments = b.repayments ∧
    b0.cells[i]?.map (·.phase) = some .free := by
  unfold prepareCell at hPrep
  simp only [hNoFree, hDone, Option.map_eq_some_iff] at hPrep
  obtain ⟨q, hStep, hEq⟩ := hPrep
  have hq : q = b0 := (Prod.mk.inj hEq).2
  subst hq
  have hVal := commitStep_valid _ _ _ hStep
  unfold commitStep at hStep
  cases hp : propose b { actor := .transport, action := .reclaim, cell := i, endpoint := l } with
  | none => simp [hp] at hStep
  | some q' =>
    simp only [hp] at hStep
    split at hStep
    · simp only [Option.some.injEq] at hStep
      subst hStep
      have hSpec := List.findIdx?_eq_some_iff_getElem.mp hDone
      have hLt : i < b.cells.length := hSpec.1
      let c := b.cells[i]'hLt
      have hGet : b.cells[i]? = some c := List.getElem?_eq_getElem hLt
      have hPh : c.phase = .done := beq_iff_eq.mp hSpec.2.1
      have hLoc : localStep b
          { actor := .transport, action := .reclaim, cell := i, endpoint := l } c =
          some (setOwner b i { tally := c.tally }) := by
        simp [localStep, hPh, guard, pure]
      unfold propose at hp
      simp only [hGet, Option.bind_some, hLoc, Option.orElse_some, Option.some.injEq] at hp
      subst hp
      refine ⟨hVal, rfl, rfl, ?_⟩
      simp [setOwner, List.getElem?_set_self hLt]
    · cases hStep

/-- R05 cross-module bridge: any `Routes.IntegratedSetupHandle` whose `envelope.queueBounds`
records uniform per-endpoint bounds `(q.submission, q.publisher, q.completion)` satisfies
`ReturnBank.fitsBank` at 64-bit width. -/
theorem admitted_envelope_fits_bank (ih : Routes.IntegratedSetupHandle) (q : Bounds)
    (hBounds : ih.envelope.queueBounds = some (q.submission, q.publisher, q.completion)) :
    fitsBank ih.envelope.aggregateH ih.envelope.endpointsS q = true := by
  have hFit := Routes.admitted_envelope_fits ih
  simp only [hBounds, Option.getD_some] at hFit
  have hArith := hFit.1
  unfold Routes.bankArithmeticOk at hArith
  unfold fitsBank Routes.bankArithmeticOk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hArith ⊢
  obtain ⟨h1, h2, _, h4, h5, h6, h7, _, h9, h10, h11, h12⟩ := hArith
  exact ⟨h1, h2, h2, h4, h5, h6, h7, h7, h9, h10, h11, h12⟩

/-- Exhaustion is never confused with an empty queue or a work-bound stop. -/
theorem exhaustion_distinct :
    PullOutcome.hExhausted.code = some .resourceExhausted ∧
      PullOutcome.routeExhausted.code = some .resourceExhausted ∧
      PullOutcome.empty.code = none ∧ PullOutcome.workLimit.code = none ∧
      PullOutcome.hExhausted ≠ .empty := by
  decide

/-- Checked provisioning establishes `Kc ≥ N` for every independent-return endpoint
(`req~ssr-binding-iceoryx2-completion-queue-bound~2`) and reserves separate completion capacity
`S * Kc_max` (`req~ssr-binding-iceoryx2-completion-queue-reserved~3`; the uniform envelope has
`Kc_max = Kc`), distinct from submission storage. -/
theorem provision_completion_queue (ep : EndpointProvision) (b : Bank)
    (ok : provisionEndpoints ep = .ok b) :
    b.bounds.publisher ≤ b.bounds.completion ∧
      b.reserved = (b.slots * b.bounds.submission, b.slots * b.bounds.completion) := by
  have v := (provisionEndpoints_valid ep b ok).1
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  have d := v.2.1.1
  simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at d
  exact ⟨d.1.2, d.2⟩

/-- Fixture route for the call-level pull checks (route number 7). -/
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 1, slots := 1, alignment := 1 }
/-- Fixture handle. -/
private def pullHandle : Handle := ⟨pullRoute, { storage := .zeroCopy }, by decide⟩
/-- Fixture limits matching the handle. -/
private def pullLimits : Limits := { metadata := 1, payload := 2, alignment := 1 }
/-- A frame refused by the binding's physical checks (zero metadata extent). -/
private def refusedFrame : Frame := ⟨8, header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
/-- A frame admitted by the physical and metadata checks. -/
private def admittedFrame : Frame := ⟨8, header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
/-- Decoded fixture attributes. -/
private def pullDecode : Bytes → Option Metadata.Decoded := fun _ =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
      kind := .publish, encoding := some 0 }
  some { attributes := m, present := some true }
/-- Samples with identity below `refusals` are refused, later ones admitted. -/
private def pullFetch (refusals : Nat) : Nat → Frame :=
  fun id => if id < refusals then refusedFrame else admittedFrame
/-- Fixture receiver: one active endpoint, `E = 2H`, the given route budgets and queued samples. -/
private def pullBank (h : Nat) (budgets : List (Nat × Nat)) (arrivals : Nat) : Option Bank := do
  let ep : EndpointProvision :=
    { activeEndpoints := 1, extraEndpoints := 2 * h, routeBudgets := budgets, aggregateH := h,
      bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
  let b ← (provisionEndpoints ep).toOption
  return (List.replicate arrivals ({ actor := .transport, action := .arrive } : Event)).foldl step b
/-- Outcome tag of a call. -/
private def pullTag (b : Bank) (refusals work : Nat) : String :=
  match (pullCall b ⟨0, 0⟩ pullHandle pullLimits (pullFetch refusals) pullDecode work).1 with
  | .delivered _ => "delivered" | .empty => "empty" | .workLimit => "workLimit"
  | .hExhausted => "hExhausted" | .routeExhausted => "routeExhausted" | .failed => "failed"

-- T11: a refused head keeps its charge and the same call advances to deliver the next sample.
#guard (pullBank 2 [(7, 2)] 2).map (pullTag · 1 2) = some "delivered"
-- T11: same-call genuine H exhaustion after a refusal took the last credit is an error, not empty.
#guard (pullBank 1 [(7, 1)] 2).map (pullTag · 1 3) = some "hExhausted"
-- T11: exhaustion already present at entry is refused before any ownership is taken.
#guard (pullBank 1 [(7, 1)] 2).map (fun b =>
  let (_, a) := pullCall b ⟨0, 0⟩ pullHandle pullLimits (pullFetch 2) pullDecode 1
  (pullCall a ⟨0, 0⟩ pullHandle pullLimits (pullFetch 2) pullDecode 1).1 == .hExhausted &&
    (pullCall a ⟨0, 0⟩ pullHandle pullLimits (pullFetch 2) pullDecode 1).2 == a) = some true
-- T11: a full route budget stops acquisition even while H still has credit.
#guard (pullBank 2 [(7, 1), (8, 1)] 2).map (pullTag · 1 3) = some "routeExhausted"
-- T11: the work bound stops after one examination and leaves the next sample queued.
#guard (pullBank 2 [(7, 2)] 2).map (fun b =>
  let (o, a) := pullCall b ⟨0, 0⟩ pullHandle pullLimits (pullFetch 1) pullDecode 1
  o == .workLimit && a.endpoints.map (fun e : Endpoint => e.incoming.length) == [1, 0, 0, 0, 0]) =
  some true
-- T11: an empty queue yields the empty outcome and releases the acquisition.
#guard (pullBank 2 [(7, 2)] 0).map (fun b =>
  let (o, a) := pullCall b ⟨0, 0⟩ pullHandle pullLimits (pullFetch 0) pullDecode 2
  o == .empty && used a == 0 && a.debits == 0) = some true

-- E05-08 C1 / T10 P05: an unrouted debit on a budgeted receiver is disabled, so no owner can be
-- live while every route charge stays zero.
#guard (pullBank 2 [(7, 1), (8, 1)] 1).map (fun b =>
  outcome b { actor := .transport, action := .debit, cell := 0 } == .disabled) = some true
#guard (pullBank 1 [(7, 1)] 1).map (fun b =>
  let q := [Action.debit, .reserve, .pin, .pop].foldl
    (fun a x => step a { actor := .transport, action := x, cell := 0, route := some 7 }) b
  valid q && routeUsed q 7 == 1 && used q == 1 && (q.cells[0]?.bind (·.route)) == some 7) =
  some true
-- T10: route charges partition aggregate use on the checked history.
#guard (pullBank 2 [(7, 1), (8, 1)] 2).map (fun b =>
  let q := [(7 : Nat), 8].foldl (fun a r =>
    [Action.debit, .reserve, .pin, .pop].foldl (fun a x =>
      step a { actor := .transport, action := x, cell := if r == 7 then 0 else 1,
               route := some r }) a) b
  routeUsed q 7 + routeUsed q 8 == used q && used q == 2) = some true

-- T04 P08: with A = 1, E = 2, H = 1, retired membership never exceeds E; the third retirement is
-- refused at bounded preflight and nothing is retired.
/-- P08 provisioning: `A = 1`, `E = 2`, `H = 1`. -/
private def p08 : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 2, routeBudgets := [], aggregateH := 1,
    bounds := ⟨1, 1, 1⟩, subStorage := 3, retStorage := 3 }
#guard (provisionEndpoints p08).toOption.map (fun b0 =>
  let ev := fun (a : Action) (j : Nat) =>
    ({ actor := .transport, action := a, endpoint := ⟨j, 0⟩ } : Event)
  let b4 := [ev .retire 0, ev .activate 1, ev .retire 1, ev .activate 2].foldl step b0
  retiredCount b4 == 2 && activeCount b4 == 1 && outcome b4 (ev .retire 2) == .disabled &&
    retiredCount (step b4 (ev .retire 2)) == 2) = some true

-- Completion queue (Stage 5): Kc = N is accepted, Kc = N - 1 and S * Kc - 1 storage are refused.
#guard (provisionEndpoints { p08 with bounds := ⟨1, 2, 2⟩, retStorage := 6 }).isOk
#guard match provisionEndpoints { p08 with bounds := ⟨1, 2, 1⟩, retStorage := 6 } with
  | .error (.queueEnvelopeInvalid (.completionBelowPublisher 1 2)) => true
  | _ => false
#guard match provisionEndpoints { p08 with bounds := ⟨1, 2, 2⟩, retStorage := 5 } with
  | .error (.queueEnvelopeInvalid (.insufficientCompletionStorage 5 6)) => true
  | _ => false

/-- R04 replay regression: with `H = 1`, route 7 budget 1, and two queued arrivals, the
first sample is refused and its worker executes checked transitions through `DONE` (one
repayment, both credits true, `freeCell = none`, `doneCell = some 0`). A fresh 1-unit
`pullCall` reclaims the `DONE` cell via checked transport `commitStep` without repaying
twice and delivers the second sample with a strictly newer tenure, while `K = 0` precedence
remains `.workLimit`. -/
theorem r04_done_reclaimed_delivers_second_sample :
    (pullBank 1 [(7, 1)] 2).any (fun b0 =>
      let (o1, bRef) := pullCall b0 ⟨0, 0⟩ pullHandle pullLimits (pullFetch 1) pullDecode 1
      match bRef.cells[0]? with
      | none => false
      | some cRef =>
        let ten1 := cRef.tenure
        let wEv (act : Action) : Event :=
          { actor := .worker 0 ten1, action := act, cell := 0, endpoint := ⟨0, 0⟩ }
        let workerSteps : List Event :=
          [wEv .claim, wEv .request, wEv .arbitrate, wEv .grant, wEv .acquire,
           wEv .commit, wEv .finish, wEv .release, wEv .disarm, wEv .decrement, wEv .done]
        let bDone := workerSteps.foldl step bRef
        let (oZero, bZero) := pullCall bDone ⟨0, 0⟩ pullHandle pullLimits (pullFetch 1) pullDecode 0
        let (o2, bAfter) := pullCall bDone ⟨0, 0⟩ pullHandle pullLimits (pullFetch 1) pullDecode 1
        let deliveredOk : Bool := match o2 with | .delivered _ => true | _ => false
        let ten2 := (bAfter.cells[0]?.map (·.tenure)).getD 0
        o1 == .workLimit &&
        valid bDone &&
        hCredit bDone &&
        routeCredit bDone 7 &&
        freeCell bDone == none &&
        doneCell bDone == some 0 &&
        bDone.repayments.length == 1 &&
        oZero == .workLimit && bZero == bDone &&
        deliveredOk &&
        valid bAfter &&
        bAfter.repayments.length == 1 &&
        ten1 < ten2 &&
        bAfter.debits == 1 &&
        used bAfter == 1 &&
        routeUsed bAfter 7 == 1) = true := by
  decide +kernel

end UPProtocol.Profile.Transport.ReturnBank
