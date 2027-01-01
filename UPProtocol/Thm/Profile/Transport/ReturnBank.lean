import UPProtocol.Spec.Profile.Transport.ReturnBank
import UPProtocol.Thm.Profile.Transport.Routes

/-!
# Profile iceoryx2 return bank, endpoint provisioning, occupancy and fault coherence

The checked transitions and raw proposals have separate preservation results.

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
  `route_charges_partition`.
* `retire_blocked_at_capacity`, `raw_retired_limit_preserved`, `raw_retired_limit_history`,
  `history_retired_bound`.
* `pullCall_valid`, `pullCall_entry_exhaustion`, `pullCall_route_exhaustion`,
  `pullCall_refusal_advances`, `exhaustion_distinct`.
* Not behavioural: `advance_repeat_zero` (formerly `pullCall_no_peek`), the `Nat.repeat`
  identity at zero iterations. It mentions neither `pullCall` nor `pullTrace`.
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
* `pullCall_work_bound`, `pullCall_empty`, `pullCall_setup_fixed`, `receiveHead_effect`,
  `sc8_public_results`, `populated_identity_fixed`, `uncertain_exact_grant`,
  `collect_authority`, `archive_once`, `replacement_lifetime`, `fault_grant_controls`.
* `wrong_route_pin_refused`, `pinned_miss_rolls_back`, `route_pin_forks`, `deployed_queue`,
  `provisionPull_settings`, `send_only_cannot_block`, `queue_settings_and_tail`,
  `smaller_depth_after_bound`, `lost_confirmation`, `published_fault_backed`,
  `fault_stops_worker`, `published_uncertainty`, `three_connection_rescan`,
  `two_reclaims`, `archive_suffix_once`, `setup_work_boundary`.
* `deployed_route_depth`, `full_route_refused`, `pullCall_queue_depth`,
  `publisher_turnover_depth`, `active_publishers_depth`.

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
  simp [provisionEndpoints, beq_false_of_ne hPosA, beq_false_of_ne hPosH,
    Routes.endpointsFit, Nat.not_le.mpr hSmall,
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
  simp [provisionEndpoints, beq_false_of_ne hPosA, beq_false_of_ne hPosH, hDup,
    Routes.endpointsFit, Nat.le_of_not_lt hExtra, Nat.pos_of_ne_zero hPosA,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Queue envelope diagnosis preserves the exact failed guarantee when `Kc < N`
-/
theorem diagnoseEnvelope_exact_completion (h s : Nat) (q : Bounds) (sub ret : Nat)
    (hFits : fitsBank h s q = true) (hSub : q.submission ≠ 0) (hPub : q.publisher ≠ 0)
    (hBad : q.completion < q.publisher) :
    diagnoseEnvelope h s q sub ret =
      some (.completionBelowPublisher q.completion q.publisher) := by
  simp [diagnoseEnvelope, Routes.queuesFit, hFits, beq_false_of_ne hSub,
    beq_false_of_ne hPub, hBad, Nat.not_le.mpr hBad]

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
  split at ok; · contradiction
  cases ok
  simp [Routes.endpointsFit] at *
  refine ⟨?_, ?_, rfl⟩ <;> omega

private theorem valid_provisionWith (h active extra : Nat) (q : Bounds)
    (rb : List (Nat × Nat))
    (hPubLeComp : q.publisher ≤ q.completion)
    (hNodup : (rb.map Prod.fst).Nodup)
    (hSum : rb.foldl (fun acc p => acc + p.2) 0 ≤ h) :
    valid (provisionWith h active extra q rb) = true := by
  have initCells : (List.replicate h ({} : Owner)).filterMap Owner.custody = [] := by
    induction h <;> simp_all [List.replicate_succ]
  have initEndsAct : (List.replicate active ({} : Endpoint)).flatMap
      (fun e => e.incoming.map Prod.fst ++ e.returned) = [] := by
    induction active <;> simp_all [List.replicate_succ]
  have initEndsVac : (List.replicate extra ({ membership := .vacant } : Endpoint)).flatMap
      (fun e => e.incoming.map Prod.fst ++ e.returned) = [] := by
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
        (fun c => c.pin == some l && c.custody.isSome) = [] := by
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
    ledgerClosed, custodyBacked,
    hPubLeComp, hNodup, hSum, retiredCount, retAct, retVac]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [routeAttributed, debitsAttributed]
    rw [attr]
    simp [originMatches, faultBacked, List.map_replicate]
    intro n xs i mem
    have f := (List.mem_zipIdx mem).2.2
    rw [List.getElem_replicate] at f
    cases f; simp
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
          split at hDiag; · contradiction
          split at hDiag
          · rename_i fit
            simp only [Routes.queuesFit, Bool.and_eq_true, decide_eq_true_eq] at fit
            exact fit.1.1.2
          repeat' first | contradiction | split at hDiag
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

/-- Read-only inspection of an unrelated nonempty FIFO cannot take n. -/
theorem wrong_route_pin_refused (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (phase : c.phase = .reserved) (nonempty : e.incoming ≠ [])
    (miss : e.incoming.any (·.2 == c.route) = false) :
    acquireSample b { actor := .transport, action := .pin, cell := i, endpoint := l } c e =
      none := by
  simp [acquireSample, phase, guard, nonempty, miss]

/-- A route that disappears after pinning has exactly the physical empty-pop rollback,
even if a different tag is now present. All queues, repayments and other cells survive. -/
theorem pinned_miss_rolls_back (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (phase : c.phase = .pinned) (pin : c.pin = some l)
    (attached : e.membership = .active ∨ e.membership = .retiredOpen)
    (empty : e.incoming.find? (·.2 == c.route) = none) :
    acquireSample b { actor := .transport, action := .pop, cell := i, endpoint := l } c e =
      some { setOwner b i { tally := c.tally } with debits := b.debits - 1 } := by
  simp [acquireSample, guard, phase, pin, attached, empty]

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
    (working : c.phase = .producing) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncommittedQuiescent) i l none) c e =
      some (setEndpoint (setOwner b i
        { c with phase := .fault, faults := [.uncommittedQuiescent] })
        l.endpoint { e with producer := .free }) := by
  simp [workerStep, noPriorFault, guard, working, pin, grant, clean]

/-- An ambiguous fault preserves the producer grant and pending sample. -/
theorem uncertain_retains (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncertain) i l none) c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  cases e
  dsimp at grant
  simp [workerStep, noPriorFault, guard, working, pin, grant, clean]

/-- A lost response after the physical store leaves the endpoint exactly as observed,
including any intervening collection. The worker keeps its live record and exact grant. -/
theorem lost_confirmation (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (stored : c.phase = .committed) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncertain) i l none) c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  simp [workerStep, noPriorFault, guard, stored, pin, grant, clean]

/-- A worker in FAULT_PENDING cannot retry, finish, release or reach terminal accounting. -/
theorem fault_stops_worker (b : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (pending : c.phase = .fault) :
    workerStep b v c e = none ∧ localStep b v c = none := by
  cases h : v.action <;> simp [workerStep, localStep, guard, pending, h]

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
    (atI : xs[i]? = some x) (held : x.custody = some id) (empty : y.custody = none) :
    (xs.filterMap Owner.custody).Perm (id :: (xs.set i y).filterMap Owner.custody) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [held, empty]
    | succ i =>
      simp at atI
      cases h : a.custody with
      | none => simpa [h] using ih i atI
      | some z =>
        simp only [List.set_cons_succ, List.filterMap_cons, h]
        exact ((ih i atI).cons z).trans (List.Perm.swap _ _ _)

private theorem append_return (xs : List Endpoint) (i id : Nat) (e : Endpoint)
    (atI : xs[i]? = some e) :
    let items := fun (a : Endpoint) => a.incoming.map Prod.fst ++ a.returned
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
    (body : c.custody = some id) : (owners (commit b i j id c e)).Perm (owners b) := by
  let c' := { c with phase := Phase.committed, custody := none }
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
    (inc : e.incarnation = l.incarnation) (pin : c.pin = some l) (body : c.custody = some id) :
    e.returned.length < b.bounds.completion := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hPubLeComp : b.bounds.publisher ≤ b.bounds.completion := by
    have hd := ok.2.1.1
    simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd.1.2
  have hOccAll := ok.2.2.1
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
      1 ≤ (b.cells.filter fun x => x.pin == some l && x.custody.isSome).length :=
    filter_pos_of_mem b.cells c _ hCMem (by simp [pin, body])
  omega

/-- Publication preserves the full ledger including `occupancyBound`, `activeCount`, and
`routeBudgetOk`, deriving room from `valid b` and the pinned armed sample. -/
theorem commit_valid (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (endpoint : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (working : c.phase = .producing)
    (pin : c.pin = some l) (body : c.custody = some id) :
    valid (commit b i l.endpoint id c e) := by
  have room := grantee_room_derived b i id l c e ok cell endpoint inc pin body
  let j := l.endpoint
  let a := commit b i j id c e
  let c' := { c with phase := Phase.committed, custody := none }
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
  have debitEq : debitsAttributed a = debitsAttributed b := by
    let f := fun x : Owner => !charged x || x.route.any fun r => (b.routeBudgets.lookup r).isSome
    have hm : a.cells.map f = b.cells.map f :=
      map_replace _ _ _ c c' cell (by simp [f, charged, c', working]; rfl)
    have all_map : ∀ l : List Owner, l.all f = (l.map f).all (fun x => x) := by
      intro l; induction l <;> simp_all
    have la := all_map a.cells
    have lb := all_map b.cells
    unfold debitsAttributed
    change (b.routeBudgets.isEmpty || a.cells.all f) = (b.routeBudgets.isEmpty || b.cells.all f)
    rw [la, lb, hm]
  have attrPres : routeAttributed b → routeAttributed a := by
    let tag := fun x : Endpoint => (x.incarnation, x.incoming)
    have same : a.endpoints.map tag = b.endpoints.map tag :=
      map_replace _ _ _ e e' endpoint rfl
    simp only [tag] at same
    simp only [routeAttributed, debitEq, Bool.and_eq_true]
    intro attr
    refine ⟨⟨attr.1.1, ?_⟩, ?_⟩
    · change (b.cells.set i c').all (fun x => originMatches b.origins x && faultBacked a x) = true
      simp only [List.all_eq_true, Bool.and_eq_true] at attr ⊢
      intro x mem
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
      by_cases he : k = i
      · subst k
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp cell).1] at hk
        cases hk
        have old := (attr.1.2 c (List.mem_iff_getElem?.mpr ⟨_, cell⟩)).1
        refine ⟨?_, by simp [faultBacked, c']⟩
        cases hi : c.identity <;> simp [originMatches, hi, c'] at old ⊢
        exact old.1
      · rw [List.getElem?_set_ne (Ne.symm he)] at hk
        obtain ⟨orig, back⟩ := attr.1.2 x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
        refine ⟨orig, ?_⟩
        cases hi : x.identity with
        | none => simpa [faultBacked, hi] using back
        | some p =>
          obtain ⟨id', l', tag'⟩ := p
          change faultBacked (commit b i j id c e) x = true
          simp only [faultBacked, hi, Option.any_some, commit, setEndpoint, setOwner] at back ⊢
          by_cases sameSlot : j = l'.endpoint
          · rw [← sameSlot] at back ⊢
            rw [endpoint] at back
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp endpoint).1]
            simp at back ⊢
            exact back.imp_right (fun h => h.imp_right Or.inl)
          · rw [List.getElem?_set_ne sameSlot]
            exact back
    · have counts : routeQueued a = routeQueued b := by
        funext r
        unfold routeQueued
        exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
          b.endpoints j e e' endpoint rfl)
      rw [same, counts]
      exact attr.2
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
    paid⟩, ⟨ctrl, queues⟩, occ, closed⟩ := ok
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
        (fun x => x.pin == some l && x.custody.isSome) cell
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
        (fun x => x.pin == some ⟨k, ep'.incarnation⟩ && x.custody.isSome) cell
        (by
          have hne : (some l == some (⟨k, ep'.incarnation⟩ : Lease)) = false :=
            beq_false_of_ne (fun h => hNeLease (Option.some.inj h).symm)
          simp [c', pin, hne])
      simp only [occupied, a, commit, setOwner, setEndpoint] at hOld ⊢
      rw [hSame]
      exact hOld
  have newClosed : ledgerClosed a = true := by
    simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true] at closed ⊢
    obtain ⟨⟨⟨⟨⟨⟨hArr, hOrig⟩, hRep⟩, hRef⟩, hCust⟩, hEnds⟩, hRefPop⟩ := closed
    refine ⟨⟨⟨⟨⟨⟨hArr, hOrig⟩, hRep⟩, hRef⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      simp only [a, commit, setEndpoint, setOwner] at hk
      by_cases hki : k = i
      · subst k
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp cell).1] at hk
        cases hk
        simp only [routeAttributed, Bool.and_eq_true, List.all_eq_true] at attrOk
        have hOM := (attrOk.1.2 c (List.mem_iff_getElem?.mpr ⟨_, cell⟩)).1
        simp only [custodyBacked, Bool.or_eq_true]
        right
        cases hi : c.identity with
        | none => rfl
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [originMatches, hi, Option.all_some, Bool.and_eq_true, beq_iff_eq,
            pin, body] at hOM
          have hid : id = id' := hOM.2
          have hl : l = l' := hOM.1.2
          subst hid; subst hl
          simp only [Option.all_some, Bool.or_eq_true]
          right
          change (b.endpoints.set j e')[j]?.any (·.returned.contains id) = true
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp endpoint).1]
          simp [e']
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        have hOld := hCust x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
        simp only [custodyBacked, Bool.or_eq_true] at hOld ⊢
        rcases hOld with hSome | hId
        · exact Or.inl hSome
        · right
          cases hi : x.identity with
          | none => rfl
          | some p =>
            rcases p with ⟨id', l', r'⟩
            simp only [hi, Option.all_some, Bool.or_eq_true] at hId ⊢
            rcases hId with hArch | hRet
            · exact Or.inl hArch
            · right
              change (b.endpoints.set j e')[l'.endpoint]?.any (·.returned.contains id') = true
              by_cases hlj : l'.endpoint = j
              · rw [hlj] at hRet ⊢
                rw [endpoint] at hRet
                rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp endpoint).1]
                simp [e'] at hRet ⊢
                exact Or.inl hRet
              · rw [List.getElem?_set_ne (Ne.symm hlj)]
                exact hRet
    · intro ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      simp only [a, commit, setEndpoint, setOwner] at hk
      by_cases hkj : k = j
      · subst k
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp endpoint).1] at hk
        cases hk
        have hOpen : e.membership = .active ∨ e.membership = .retiredOpen := by
          simp only [disciplined, controls, Bool.and_eq_true, List.all_eq_true] at ctrl
          have hMem : (producerView c, i) ∈ (b.cells.map producerView).zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp [cell]
          have hRow := ctrl.1.1.1.1.1.2 (producerView c, i) hMem
          have hCheck := hRow.2
          simp only [producerView, working, body, beq_self_eq_true, Option.isSome_some,
            Bool.and_self, ↓reduceIte, pin, Option.all_some, List.getElem?_map, endpoint,
            Option.map_some, Option.any_some, endpointView, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq] at hCheck
          exact hCheck.1.2
        rcases hOpen with hAct | hRet
        · simp [hAct]
        · simp [hRet]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hEnds ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · intro ref href ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      simp only [a, commit, setEndpoint, setOwner] at hk
      by_cases hkj : k = j
      · subst k
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp endpoint).1] at hk
        cases hk
        exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, endpoint⟩)
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  change valid a = true
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, roles, balance, eq, actEq, retEq, routeEq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ledger, ?_⟩, ?_⟩, part⟩, actOk⟩, retOk⟩, rbOk⟩, attrPres attrOk⟩, limit⟩,
    perm.symm.nodup unique⟩, paid⟩, ⟨ctrl, ?_⟩, newOcc, newClosed⟩
  · simpa [a, commit, setOwner, setEndpoint] using h
  · simpa [a, commit, setOwner, setEndpoint] using s
  · exact queue_update _ _ _ _ e' endpoint new queues

/-- A scheduled live grantee commits on the checked transition without needing an external
room hypothesis — room is derived from `valid b`. -/
theorem grantee_commit_succeeds (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (ep : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (working : c.phase = .producing)
    (pin : c.pin = some l) (grant : e.producer = .granted i) (body : c.custody = some id) :
    let v : Event := { actor := .worker i c.tenure, action := .commit, cell := i, endpoint := l }
    let a := step b v
    outcome b v = .applied ∧
      a.cells[i]? = some { c with phase := .committed, custody := none } ∧
      a.endpoints[l.endpoint]? = some { e with returned := e.returned ++ [id] } := by
  have room := grantee_room_derived b i id l c e ok cell ep inc pin body
  let v : Event := { actor := .worker i c.tenure, action := .commit, cell := i, endpoint := l }
  have run : propose b v = some (commit b i l.endpoint id c e) := by
    simp [propose, v, localStep, lifecycle, acquireSample, workerStep, guard, cell, ep, inc,
      working, pin, grant, body, room]
  have hi := (List.getElem?_eq_some_iff.mp cell).choose
  have hj := (List.getElem?_eq_some_iff.mp ep).choose
  change outcome b v = _ ∧ (step b v).cells[i]? = _ ∧ (step b v).endpoints[l.endpoint]? = _
  simp only [outcome, step, run, Option.getD_some]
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
  all_goals cases run <;> first | exact ok | simp [within] at ok ⊢
  exact ok.1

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
    simp only [within, Bool.and_eq_true, decide_eq_true_eq] at inside ⊢
    exact ⟨Nat.le_trans List.length_erase_le inside.1, inside.2⟩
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
      simp only [ep, guard, acceptsArrival, Bind.bind, Option.bind, pure] at run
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
        acceptsArrival b e v.route = true ∧
        occupied b v.endpoint e < b.bounds.publisher ∧
        q = { setEndpoint b v.endpoint.endpoint
                { e with incoming := e.incoming ++ [(b.next, v.route)] } with
              next := b.next + 1, arrivals := b.next :: b.arrivals,
              origins := (b.next, v.endpoint, v.route) :: b.origins }) ∨
      (v.action = .collect ∧ v.actor = .publisher ∧
        ∃ id tail, e.returned = id :: tail ∧
        q = { setEndpoint b v.endpoint.endpoint { e with returned := tail } with
              archived := id :: b.archived }) ∨
      (∃ updated, lifecycle b v e = some updated ∧
        q = if v.action == .acknowledge then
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
          guard (v.actor == .transport && e.membership == .active &&
            acceptsArrival b e v.route)
          guard (occupied b v.endpoint e < b.bounds.publisher)
          let newer : Endpoint := { e with incoming := e.incoming ++ [(b.next, v.route)] }
          let a := setEndpoint b v.endpoint.endpoint newer
          return { a with
            next := b.next + 1, arrivals := b.next :: b.arrivals,
            origins := (b.next, v.endpoint, v.route) :: b.origins }
        if v.action == .collect then
          guard (v.actor == .publisher &&
            (e.membership == .active || e.membership == .retiredOpen))
          let id :: tail := e.returned | none
          let a := setEndpoint b v.endpoint.endpoint { e with returned := tail }
          return { a with archived := id :: b.archived }
        if let some updated := lifecycle b v e then
          let a := setEndpoint b v.endpoint.endpoint updated
          if v.action == .acknowledge then return { a with archived := e.returned ++ b.archived }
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
          by_cases h1 : (v.actor == .transport && e.membership == .active &&
              acceptsArrival b e v.route) = true
          · simp only [h1, ↓reduceIte] at run
            by_cases room : occupied b v.endpoint e < b.bounds.publisher
            · simp only [room, ↓reduceIte, Option.some.injEq] at run
              have h1' := h1
              simp only [Bool.and_eq_true, beq_iff_eq] at h1'
              exact Or.inl ⟨beq_iff_eq.mp hArr, h1'.1.1, h1'.1.2, h1'.2, room, run.symm⟩
            · simp [room] at run
          · simp [h1] at run
        | false =>
          cases hCol : (v.action == .collect) with
          | true =>
            simp only [hInc, hArr, hCol, guard, pure, Bind.bind, Option.bind,
              Bool.false_eq_true, ↓reduceIte] at run
            by_cases h1 : (v.actor == .publisher &&
                (e.membership == .active || e.membership == .retiredOpen)) = true
            · simp only [h1, ↓reduceIte] at run
              cases hRet : e.returned with
              | nil => simp [hRet] at run
              | cons id tail =>
                simp only [hRet, Option.some.injEq] at run
                exact Or.inr (Or.inl ⟨beq_iff_eq.mp hCol,
                  beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h1).1, id, tail, rfl,
                  run.symm⟩)
            · simp [h1] at run
          | false =>
            cases hLife : lifecycle b v e with
            | some updated =>
              simp only [hInc, hArr, hCol, hLife, guard, pure, Bind.bind, Option.bind,
                Bool.false_eq_true, ↓reduceIte] at run
              cases hRep : (v.action == .acknowledge) <;>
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
        { e with membership := .acknowledged, returned := [] }
        (·.membership == .active) ep (by simp [hM]; rfl)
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
        { e with incoming := e.incoming ++ [(b.next, v.route)] } (·.membership == .active) ep rfl
      simpa [activeCount, setEndpoint, hs] using ok
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with returned := tail } (·.membership == .active) ep rfl
      simpa [activeCount, setEndpoint, hs] using ok
    · have hStep := lifecycle_activeCount b v e updated ok ep hLife
      cases (v.action == .acknowledge) <;> simp only [Bool.false_eq_true, ↓reduceIte]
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

/-- Raw proposals preserve the retired-membership bound `retiredCount ≤ E`:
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
        { e with incoming := e.incoming ++ [(b.next, v.route)] } (·.membership.retired) ep rfl
      simpa [retiredCount, setEndpoint, hs] using ok
    · refine ⟨?_, rfl⟩
      have hs := filter_set_same b.endpoints v.endpoint.endpoint e
        { e with returned := tail } (·.membership.retired) ep rfl
      simpa [retiredCount, setEndpoint, hs] using ok
    · have hStep := lifecycle_retiredCount b v e updated ok ep hLife
      cases (v.action == .acknowledge) <;> simp only [Bool.false_eq_true, ↓reduceIte]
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
nothing is retired. -/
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
  · cases hSam : c.custody with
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
    · simp only [Option.bind_eq_some_iff] at hArm
      obtain ⟨_, _, hEq⟩ := hArm; cases hEq
      exact hPresOwner _ rfl (fun _ => by simp [charged, hP])
    · simp only [Option.bind_eq_some_iff] at hArm
      obtain ⟨_, _, hPop⟩ := hArm
      cases hInc : e.incoming.find? (fun p => p.2 == c.route) with
      | none =>
        simp only [hInc] at hPop; cases hPop
        refine ⟨⟨hNodup, hSum⟩, fun ⟨r, lim⟩ hMem => ?_⟩
        have hle := filter_set_le b.cells v.cell c { tally := c.tally }
          (fun x => charged x && x.route == some r) hCell (by simp [charged])
        exact Nat.le_trans hle (hAll (r, lim) hMem)
      | some p =>
        simp only [hInc, Option.bind_eq_some_iff] at hPop
        obtain ⟨_, _, hPop⟩ := hPop; cases hPop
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
      cases hSam : c.custody with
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
    · cases (v.action == .acknowledge) <;>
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
    (hNotArmed : c.phase = .reserved ∨ c.phase = .pinned) : c.custody = none := by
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
      c.pin == some ⟨j, e.incarnation + 1⟩ && c.custody.isSome) = [] := by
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
  have hLeaseSame : (producerView c).pin = some ⟨j, e.incarnation + 1⟩ := by
    unfold producerView; split <;> simpa using hLease
  have hCheck := hRow.2
  simp only [hLeaseSame, Option.all_some, List.getElem?_map, hEp, Option.map_some,
    Option.any_some, endpointView, Bool.and_eq_true, beq_iff_eq] at hCheck
  omega

private theorem occ_of_owner_le (b : Bank) (i : Nat) (c c' : Owner)
    (hOcc : occupancyBound b = true) (hCell : b.cells[i]? = some c)
    (hSub : ∀ l : Lease, (c'.pin == some l && c'.custody.isSome) = true →
      (c.pin == some l && c.custody.isSome) = true) :
    occupancyBound (setOwner b i c') = true := by
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
  intro ⟨ep', k⟩ hmem
  have hOld := hOcc (ep', k) hmem
  have hle := filter_set_le b.cells i c c'
    (fun x => x.pin == some ⟨k, ep'.incarnation⟩ && x.custody.isSome) hCell
    (hSub ⟨k, ep'.incarnation⟩)
  simp only [occupied, setOwner] at hOld ⊢
  omega

private theorem occ_of_ep_same (b : Bank) (i j : Nat) (c c' : Owner) (e e' : Endpoint)
    (hOcc : occupancyBound b = true) (hCell : b.cells[i]? = some c)
    (hEp : b.endpoints[j]? = some e)
    (hInc : e'.incarnation = e.incarnation)
    (hInLen : e'.incoming.length = e.incoming.length)
    (hRetLen : e'.returned.length = e.returned.length)
    (hSub : ∀ l : Lease, (c'.pin == some l && c'.custody.isSome) = true →
      (c.pin == some l && c.custody.isSome) = true) :
    occupancyBound (setEndpoint (setOwner b i c') j e') = true := by
  have hj : j < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  simp only [occupancyBound, List.all_eq_true, decide_eq_true_eq] at hOcc ⊢
  intro ⟨ep', k⟩ hmem
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only [setEndpoint, setOwner] at hmem
  have hle : ∀ l : Lease,
      ((b.cells.set i c').filter fun x => x.pin == some l && x.custody.isSome).length ≤
      (b.cells.filter fun x => x.pin == some l && x.custody.isSome).length := fun l =>
    filter_set_le b.cells i c c' (fun x => x.pin == some l && x.custody.isSome) hCell (hSub l)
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
  · cases hSam : c.custody with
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
    simp only [valid, Bool.and_eq_true] at ok; exact ok.2.2.1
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
    · obtain ⟨_, _, hEq⟩ := hLife; cases hEq
      dsimp only [occupied, setEndpoint] at hOld ⊢
      simp only [List.length_nil]
      omega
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
    simp only [valid, Bool.and_eq_true] at ok; exact ok.2.2.1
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
      cases (v.action == .acknowledge) <;> simp only [Bool.false_eq_true, ↓reduceIte]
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
        · simp only [Option.bind_eq_some_iff] at hArm
          obtain ⟨_, _, hEq⟩ := hArm; cases hEq
          have hNone := cell_sample_none_of_not_armed b v.cell c ok hCell (Or.inl hP)
          exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp [hNone] at h)
        · simp only [Option.bind_eq_some_iff] at hArm
          obtain ⟨_, hLeaseG, hPop⟩ := hArm
          split at hLeaseG
          · rename_i hLeaseB
            have hNone := cell_sample_none_of_not_armed b v.cell c ok hCell (Or.inr hP)
            cases hIncList : e.incoming.find? (fun p => p.2 == c.route) with
            | none =>
              simp only [hIncList] at hPop; cases hPop
              exact occ_of_owner_le b v.cell c _ hOcc hCell (fun _ h => by simp at h)
            | some p =>
              simp only [hIncList, Option.bind_eq_some_iff] at hPop
              obtain ⟨_, _, hPop⟩ := hPop; cases hPop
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
                  { c with
                    phase := .live, custody := some p.1,
                    identity := some (p.1, v.endpoint, p.2) }
                  (fun x => x.pin == some v.endpoint && x.custody.isSome) hCell
                  (by simp [hNone]) (by simp [beq_iff_eq.mp hLeaseB])
                dsimp only [occupied, setEndpoint, setOwner] at hOld ⊢
                rw [hLeaseEq] at hOld ⊢
                have hm := List.mem_of_find?_eq_some hIncList
                have he := List.length_erase_of_mem hm
                have hp := List.length_pos_of_mem hm
                omega
              · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
                have hOld := hOcc (ep', k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
                have hNeLease : v.endpoint ≠ ⟨k, ep'.incarnation⟩ := by
                  intro heq; apply hkj; exact congrArg Lease.endpoint heq.symm
                have hSame := filter_set_same b.cells v.cell c
                  { c with
                    phase := .live, custody := some p.1,
                    identity := some (p.1, v.endpoint, p.2) }
                  (fun x => x.pin == some ⟨k, ep'.incarnation⟩ && x.custody.isSome) hCell (by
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
          have hLeaseEqC : c.pin = some v.endpoint := by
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
            cases hSam : c.custody with
            | none => simp [hSam] at hS
            | some id =>
              simp only [hSam, Option.some.injEq] at hS; subst hS
              have hCv := commit_valid b v.cell id v.endpoint c e ok hCell ep
                hIncEq hP hLeaseEqC hSam
              simp only [valid, Bool.and_eq_true] at hCv
              exact hCv.2.2.1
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
          · obtain ⟨_, _, hEq⟩ := hArm; cases hEq
            exact occ_of_ep_same b v.cell v.endpoint.endpoint c _ e _ hOcc hCell ep
              rfl rfl rfl (fun _ h => h)
        · simp at hGuard

/-! ### Raw proposal preservation (`propose_valid`) -/

private theorem valid_of_core (b q : Bank) (v : Event) (ok : valid b = true)
    (run : propose b v = some q)
    (hCons : conserved q = true)
    (hLenC : q.cells.length = q.capacity)
    (hLenE : q.endpoints.length = q.slots)
    (hPart : q.activeLimit + q.extraLimit = q.slots)
    (hAttr : routeAttributed q = true)
    (hUsed : used q ≤ q.capacity)
    (hOwnNd : (owners q).Nodup)
    (hDisc : disciplined q = true)
    (hClosed : ledgerClosed q = true) : valid q = true := by
  have ok' := ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAct⟩, hRet⟩, hRb⟩, _⟩, _⟩, _⟩, hPay⟩,
    ⟨_, hWithin⟩, _, _⟩ := ok'
  have hAct' := (raw_active_limit_preserved b q v hAct run).1
  have hRet' := (raw_retired_limit_preserved b q v hRet run).1
  have hRb' := raw_route_budget_preserved b q v hRb run
  have hPay' := raw_payment b q v hPay run
  have hWithin' := raw_queues b q v hWithin run
  have hOcc' := raw_occupancy_preserved b q v ok run
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCons, hLenC⟩, hLenE⟩, hPart⟩, hAct'⟩, hRet'⟩, hRb'⟩, hAttr⟩,
    hUsed⟩, hOwnNd⟩, hPay'⟩, ⟨hDisc, hWithin'⟩, hOcc', hClosed⟩

private theorem producerView_charged (c : Owner) : charged (producerView c) = charged c := by
  unfold producerView
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [charged, h.1]; decide
  · rfl

private theorem producerView_tenure (c : Owner) : (producerView c).tenure = c.tenure := by
  unfold producerView; split <;> rfl

private theorem producerView_pin (c : Owner) : (producerView c).pin = c.pin := by
  unfold producerView; split <;> rfl

private theorem producerView_identity (c : Owner) : (producerView c).identity = c.identity := by
  unfold producerView; split <;> rfl

private theorem producerView_phase_of_ne (c : Owner) (h : c.phase ≠ .producing) :
    producerView c = c := by
  unfold producerView
  simp [beq_false_of_ne h]

private theorem active_tenures_eq (cs : List Owner) :
    ((cs.map producerView).filter charged).map Owner.tenure =
      (cs.filter charged).map Owner.tenure := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.filter_cons, producerView_charged]
    split
    · simp only [List.map_cons, producerView_tenure, ih]
    · exact ih

private theorem filter_map_set_same_pred {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (p : α → Bool) (f : α → β) (atI : xs[i]? = some x) (hp : p y = p x) (hf : f y = f x) :
    ((xs.set i y).filter p).map f = (xs.filter p).map f := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp only [List.set_cons_zero, List.filter_cons, hp]
      split <;> simp [hf]
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.filter_cons]
      split
      · simp only [List.map_cons, ih i atI]
      · exact ih i atI

private theorem filter_map_set_drop {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (p : α → Bool) (f : α → β) (atI : xs[i]? = some x) (hy : p y = false) :
    (((xs.set i y).filter p).map f).Sublist ((xs.filter p).map f) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp only [List.set_cons_zero, List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte]
      split
      · exact List.Sublist.cons _ (List.Sublist.refl _)
      · exact List.Sublist.refl _
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.filter_cons]
      split
      · exact (ih i atI).cons_cons _
      · exact ih i atI

private theorem filter_map_set_insert {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (p : α → Bool) (f : α → β) (atI : xs[i]? = some x) (hx : p x = false) (hy : p y = true) :
    (((xs.set i y).filter p).map f).Perm (f y :: (xs.filter p).map f) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp [hx, hy]
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.filter_cons]
      split
      · simp only [List.map_cons]
        exact ((ih i atI).cons _).trans (List.Perm.swap _ _ _)
      · exact ih i atI

private theorem nodup_filter_distinct {α β : Type} (xs : List α) (p : α → Bool) (f : α → β)
    (nd : ((xs.filter p).map f).Nodup) {i k : Nat} {x y : α}
    (hi : xs[i]? = some x) (hk : xs[k]? = some y) (hpx : p x = true) (hpy : p y = true)
    (hne : i ≠ k) : f x ≠ f y := by
  induction xs generalizing i k with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ k =>
        simp at hi hk; subst a
        simp only [List.filter_cons, hpx, ↓reduceIte, List.map_cons, List.nodup_cons] at nd
        intro heq
        apply nd.1
        rw [heq]
        exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨k, hk⟩, hpy⟩, rfl⟩
    | succ i =>
      cases k with
      | zero =>
        simp at hi hk; subst a
        simp only [List.filter_cons, hpy, ↓reduceIte, List.map_cons, List.nodup_cons] at nd
        intro heq
        apply nd.1
        rw [← heq]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨i, hi⟩, hpx⟩, rfl⟩
      | succ k =>
        simp at hi hk
        simp only [List.filter_cons] at nd
        have nd' : ((xs.filter p).map f).Nodup := by
          split at nd
          · exact (List.nodup_cons.mp nd).2
          · exact nd
        exact ih nd' hi hk (fun h => hne (congrArg Nat.succ h))

private theorem filterMap_set_eq {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (f : α → Option β) (atI : xs[i]? = some x) (hf : f y = f x) :
    (xs.set i y).filterMap f = xs.filterMap f := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp only [List.set_cons_zero, List.filterMap_cons, hf]
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.filterMap_cons]
      cases f a <;> simp [ih i atI]

private theorem flatMap_set_eq {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (f : α → List β) (atI : xs[i]? = some x) (hf : f y = f x) :
    (xs.set i y).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp only [List.set_cons_zero, List.flatMap_cons, hf]
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.flatMap_cons, ih i atI]

private theorem flatMap_set_cons {α β : Type} (xs : List α) (i : Nat) (x y : α) (z : β)
    (f : α → List β) (atI : xs[i]? = some x) (hPerm : (f y).Perm (z :: f x)) :
    ((xs.set i y).flatMap f).Perm (z :: xs.flatMap f) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp only [List.set_cons_zero, List.flatMap_cons]
      exact hPerm.append_right _
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.flatMap_cons]
      exact ((ih i atI).append_left _).trans List.perm_middle

private theorem flatMap_set_drop_prefix {α β : Type} (xs : List α) (i : Nat) (x y : α)
    (zs : List β) (f : α → List β) (atI : xs[i]? = some x)
    (hPerm : (zs ++ f y).Perm (f x)) :
    (zs ++ (xs.set i y).flatMap f).Perm (xs.flatMap f) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp only [List.set_cons_zero, List.flatMap_cons, ← List.append_assoc]
      exact hPerm.append_right _
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.flatMap_cons]
      have h1 : (zs ++ (f a ++ (xs.set i y).flatMap f)).Perm
          (f a ++ (zs ++ (xs.set i y).flatMap f)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      exact h1.trans ((ih i atI).append_left _)

private theorem insert_sample (xs : List Owner) (i id : Nat) (x y : Owner)
    (atI : xs[i]? = some x) (empty : x.custody = none) (held : y.custody = some id) :
    ((xs.set i y).filterMap Owner.custody).Perm (id :: xs.filterMap Owner.custody) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [empty, held]
    | succ i =>
      simp at atI
      cases h : a.custody with
      | none => simpa [h] using ih i atI
      | some z =>
        simp only [List.set_cons_succ, List.filterMap_cons, h]
        exact ((ih i atI).cons z).trans (List.Perm.swap _ _ _)

private theorem queueAllows_mono (bs : List PullBinding) (q : Nat) (tag : Option Nat)
    {n m : Nat} (ok : queueAllows bs q tag n = true) (hle : m ≤ n) :
    queueAllows bs q tag m = true := by
  simp only [queueAllows, Bool.or_eq_true] at ok ⊢
  rcases ok with hEmpty | hTag
  · exact Or.inl hEmpty
  · right
    cases tag with
    | none => simp at hTag
    | some r =>
      simp only [Option.any_some] at hTag ⊢
      cases hf : bs.find? (·.channel.handle.route.number == r) with
      | none => simp [hf] at hTag
      | some x =>
        simp only [hf, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hTag ⊢
        exact ⟨hTag.1, Nat.le_trans hle hTag.2⟩

private theorem sum_map_set {α : Type} (xs : List α) (i : Nat) (x y : α) (f : α → Nat)
    (atI : xs[i]? = some x) :
    ((xs.set i y).map f).sum + f x = (xs.map f).sum + f y := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI; subst a
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp at atI
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have h := ih i atI
      omega

private theorem lookup_cons_ne {α : Type} (k id : Nat) (v : α) (xs : List (Nat × α))
    (hne : id ≠ k) : ((k, v) :: xs).lookup id = xs.lookup id := by
  simp [List.lookup, beq_false_of_ne hne]

private theorem lookup_some_lt {α : Type} (xs : List (Nat × α)) (id n : Nat) (v : α)
    (hall : xs.all (·.1 < n) = true) (hLook : xs.lookup id = some v) : id < n := by
  induction xs with
  | nil => simp at hLook
  | cons p xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    by_cases heq : id = p.1
    · exact heq ▸ hall.1
    · simp only [List.lookup, beq_false_of_ne heq] at hLook
      exact ih hall.2 hLook

private theorem list_set_getElem?_eq {α : Type} (xs : List α) (i : Nat) (x : α)
    (h : xs[i]? = some x) : xs.set i x = xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ i => simp at h; simp [ih i h]

private theorem controls_cell_get (cs : List Owner) (es : List Endpoint) (next i : Nat) (c : Owner)
    (hCtrl : controls cs es next = true) (hGet : cs[i]? = some c) :
    let check := fun (l : Lease) => es[l.endpoint]?.any fun e =>
      e.incarnation == l.incarnation && (e.membership == .active ||
        e.membership == .retiredOpen) && match c.phase with
        | .requested => e.requests.contains i
        | .fault =>
          if c.faults == [.uncertain] then e.producer == .granted i
          else c.faults == [.uncommittedQuiescent] && e.producer != .granted i
        | .producing => false
        | .committed | .finished => e.producer == .granted i
        | _ => true
    let pinned := ![Phase.free, .debited, .reserved, .decremented, .done].contains c.phase
    let custodyOK := if c.phase == .fault then c.custody.isSome || c.faults == [.uncertain]
      else c.custody.isSome == [Phase.live, .ready, .claimed, .requested].contains c.phase
    let faultOK := if c.phase == .fault then c.faults.length == 1 else c.faults.isEmpty
    let populated := ![Phase.free, .debited, .reserved, .pinned].contains c.phase
    c.pin.isSome = pinned ∧ custodyOK = true ∧ faultOK = true ∧
      c.identity.isSome = populated ∧ c.pin.all check = true := by
  simp only [controls, Bool.and_eq_true, List.all_eq_true] at hCtrl
  have hRow := hCtrl.1.2 (c, i) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hGet])
  simp only at hRow
  exact ⟨beq_iff_eq.mp hRow.1.1.1, hRow.1.1.2, hRow.1.2.1, beq_iff_eq.mp hRow.1.2.2, hRow.2⟩

private theorem controls_ep_get (cs : List Owner) (es : List Endpoint) (next j : Nat)
    (e : Endpoint) (hCtrl : controls cs es next = true) (hGet : es[j]? = some e) :
    e.requests.Nodup ∧
      (∀ i ∈ e.requests, workerAt cs ⟨j, e.incarnation⟩ i [.requested] = true) ∧
      (match e.producer with
        | .free => true
        | .arbitrating i => workerAt cs ⟨j, e.incarnation⟩ i [.requested]
        | .granted i =>
          workerAt cs ⟨j, e.incarnation⟩ i [.requested, .committed, .finished] ||
            (workerAt cs ⟨j, e.incarnation⟩ i [.fault] &&
              cs[i]?.any (·.faults == [.uncertain]))) = true := by
  simp only [controls, Bool.and_eq_true, List.all_eq_true] at hCtrl
  have hRow := hCtrl.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hGet])
  simp only [decide_eq_true_eq] at hRow
  exact ⟨hRow.1.1, hRow.1.2, hRow.2⟩

private theorem controls_cell_not_in_ep (cs : List Owner) (es : List Endpoint) (next i : Nat)
    (c : Owner) (hCtrl : controls cs es next = true) (hGet : cs[i]? = some c)
    (hNo : c.phase ∉ [Phase.requested, .committed, .finished, .fault]) :
    ∀ (j : Nat) (e : Endpoint), es[j]? = some e →
      i ∉ e.requests ∧ e.producer ≠ .arbitrating i ∧ e.producer ≠ .granted i := by
  intro j e hEp
  obtain ⟨_, hReq, hProd⟩ := controls_ep_get cs es next j e hCtrl hEp
  refine ⟨fun hm => ?_, fun heq => ?_, fun heq => ?_⟩
  · have hw := hReq i hm
    simp [workerAt, hGet] at hw
    exact hNo (by simp [hw.2])
  · rw [heq] at hProd
    simp [workerAt, hGet] at hProd
    exact hNo (by simp [hProd.2])
  · rw [heq] at hProd
    simp [workerAt, hGet] at hProd
    rcases hProd with ⟨_, hp⟩ | ⟨⟨_, hp⟩, _⟩
    · exact hNo (by rcases hp with h1 | h1 | h1 <;> simp [h1])
    · exact hNo (by simp [hp])

private theorem valid_closed_ep (b : Bank) (j : Nat) (e : Endpoint)
    (ok : valid b = true) (hEp : b.endpoints[j]? = some e)
    (hClosedM : e.membership ≠ .active ∧ e.membership ≠ .retiredOpen) :
    (∀ (k : Nat) (c : Owner), b.cells[k]? = some c → c.pin ≠ some ⟨j, e.incarnation⟩) ∧
      e.requests = [] ∧ e.producer = .free ∧ e.incoming = [] ∧
      ((e.membership = .vacant ∨ e.membership = .acknowledged) → e.returned = []) := by
  have ok' := ok
  simp only [valid, Bool.and_eq_true] at ok'
  have hCtrl : controls (b.cells.map producerView) (b.endpoints.map endpointView) b.next = true := by
    have hD := ok'.2.1.1
    simp only [disciplined, Bool.and_eq_true] at hD
    exact hD.1.1.1.1
  have hNoPin : ∀ (k : Nat) (c : Owner), b.cells[k]? = some c → c.pin ≠ some ⟨j, e.incarnation⟩ := by
    intro k c hk hPin
    have hRow := controls_cell_get _ _ _ k (producerView c) hCtrl (by simp [hk])
    have hChk := hRow.2.2.2.2
    rw [producerView_pin, hPin] at hChk
    simp only [Option.all_some, List.getElem?_map, hEp, Option.map_some, Option.any_some,
      endpointView, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hChk
    rcases hChk.1.2 with h1 | h2
    · exact hClosedM.1 h1
    · exact hClosedM.2 h2
  have hEpCtrl := controls_ep_get _ _ _ j (endpointView e) hCtrl (by simp [hEp])
  have hNoWork : ∀ i ps, workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ i ps = false := by
    intro i ps
    unfold workerAt
    cases hGet : b.cells[i]? with
    | none => simp [hGet]
    | some c =>
      simp only [List.getElem?_map, hGet, Option.map_some, Option.any_some, producerView_pin,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact Or.inl (hNoPin i c hGet)
  have hReqNil : e.requests = [] := by
    cases hr : e.requests with
    | nil => rfl
    | cons i _ =>
      have hw := hEpCtrl.2.1 i (by simp [endpointView, hr])
      rw [show (endpointView e).incarnation = e.incarnation from rfl, hNoWork] at hw
      cases hw
  have hProdFree : e.producer = .free := by
    have hp := hEpCtrl.2.2
    simp only [endpointView] at hp
    cases hpr : e.producer with
    | free => rfl
    | arbitrating i => simp [hpr, hNoWork] at hp
    | granted i => simp [hpr, hNoWork] at hp
  have hLc := ok'.2.2.2
  simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true] at hLc
  have hE := hLc.1.2 e (List.mem_iff_getElem?.mpr ⟨j, hEp⟩)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hE
  refine ⟨hNoPin, hReqNil, hProdFree, ?_, ?_⟩
  · rcases hE.1 with (h1 | h2) | hNil
    · exact absurd h1 hClosedM.1
    · exact absurd h2 hClosedM.2
    · exact hNil
  · intro hVA
    rcases hE.2 with ⟨hv, ha⟩ | hNil
    · rcases hVA with h1 | h2
      · exact absurd h1 hv
      · exact absurd h2 ha
    · exact hNil

private theorem controls_congr_ep (cs : List Owner) (es es' : List Endpoint) (next : Nat)
    (hLen : es'.length = es.length)
    (hSame : ∀ (j : Nat) (e e' : Endpoint), es[j]? = some e → es'[j]? = some e' →
      e'.incarnation = e.incarnation ∧ e'.membership = e.membership ∧
      e'.requests = e.requests ∧ e'.producer = e.producer) :
    controls cs es' next = controls cs es next := by
  have hOpt : ∀ (c : Owner) (i : Nat) (l : Lease),
      (es'[l.endpoint]?.any fun e =>
        e.incarnation == l.incarnation && (e.membership == .active ||
          e.membership == .retiredOpen) && match c.phase with
          | .requested => e.requests.contains i
          | .fault =>
            if c.faults == [.uncertain] then e.producer == .granted i
            else c.faults == [.uncommittedQuiescent] && e.producer != .granted i
          | .producing => false
          | .committed | .finished => e.producer == .granted i
          | _ => true) =
      (es[l.endpoint]?.any fun e =>
        e.incarnation == l.incarnation && (e.membership == .active ||
          e.membership == .retiredOpen) && match c.phase with
          | .requested => e.requests.contains i
          | .fault =>
            if c.faults == [.uncertain] then e.producer == .granted i
            else c.faults == [.uncommittedQuiescent] && e.producer != .granted i
          | .producing => false
          | .committed | .finished => e.producer == .granted i
          | _ => true) := by
    intro c i l
    by_cases hj : l.endpoint < es.length
    · have hj' : l.endpoint < es'.length := hLen ▸ hj
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
      obtain ⟨h1, h2, h3, h4⟩ := hSame l.endpoint _ _
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hj')
      simp [h1, h2, h3, h4]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  apply Bool.eq_iff_iff.mpr
  unfold controls
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hTen, hCells⟩, hEps⟩
    refine ⟨⟨hTen, fun ⟨c, i⟩ hmem => ?_⟩, fun ⟨e, j⟩ hmem => ?_⟩
    · have hOld := hCells (c, i) hmem
      simp only at hOld ⊢
      refine ⟨hOld.1, ?_⟩
      cases hp : c.pin with
      | none => rfl
      | some l =>
        have hc := hOld.2
        rw [hp] at hc
        simp only [Option.all_some] at hc ⊢
        exact (hOpt c i l).symm.trans hc
    · rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hj : j < es.length := (List.getElem?_eq_some_iff.mp hmem).1
      have hj' : j < es'.length := hLen ▸ hj
      have hOld := hEps (es'[j]'hj', j)
        (by rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hj'])
      obtain ⟨h1, _, h3, h4⟩ := hSame j e (es'[j]'hj') hmem (List.getElem?_eq_getElem hj')
      dsimp only at hOld ⊢
      rw [← h1, ← h3, ← h4]; exact hOld
  · rintro ⟨⟨hTen, hCells⟩, hEps⟩
    refine ⟨⟨hTen, fun ⟨c, i⟩ hmem => ?_⟩, fun ⟨e, j⟩ hmem => ?_⟩
    · have hOld := hCells (c, i) hmem
      simp only at hOld ⊢
      refine ⟨hOld.1, ?_⟩
      cases hp : c.pin with
      | none => rfl
      | some l =>
        have hc := hOld.2
        rw [hp] at hc
        simp only [Option.all_some] at hc ⊢
        exact (hOpt c i l).trans hc
    · rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hj' : j < es'.length := (List.getElem?_eq_some_iff.mp hmem).1
      have hj : j < es.length := hLen ▸ hj'
      have hOld := hEps (es[j]'hj, j)
        (by rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hj])
      obtain ⟨h1, _, h3, h4⟩ := hSame j (es[j]'hj) e (List.getElem?_eq_getElem hj) hmem
      dsimp only at hOld ⊢
      rw [h1, h3, h4]; exact hOld

private theorem debitsAttributed_setOwner (b : Bank) (i : Nat) (c c' : Owner)
    (hDeb : debitsAttributed b = true) (hCell : b.cells[i]? = some c)
    (hNew : !charged c' = true ∨ (c'.route.any (fun r => (b.routeBudgets.lookup r).isSome)) = true ∨
      (charged c' = charged c ∧ c'.route = c.route)) :
    debitsAttributed (setOwner b i c') = true := by
  have hi : i < b.cells.length := (List.getElem?_eq_some_iff.mp hCell).1
  simp only [debitsAttributed, setOwner, Bool.or_eq_true, List.all_eq_true] at hDeb ⊢
  rcases hDeb with hE | hAll
  · exact Or.inl hE
  · right
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    by_cases hki : k = i
    · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
      rcases hNew with hUn | hRt | ⟨hCh, hRt⟩
      · exact Or.inl hUn
      · exact Or.inr hRt
      · have hOld := hAll c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
        simpa [hCh, hRt] using hOld
    · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
      exact hAll x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)

private theorem controls_mono_next (cs : List Owner) (es : List Endpoint) {n m : Nat}
    (hCtrl : controls cs es n = true) (hle : n ≤ m) : controls cs es m = true := by
  simp only [controls, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hCtrl ⊢
  exact ⟨⟨⟨hCtrl.1.1.1, fun c hc => Nat.lt_of_lt_of_le (hCtrl.1.1.2 c hc) hle⟩, hCtrl.1.2⟩, hCtrl.2⟩

private theorem localStep_valid (b q : Bank) (v : Event) (c : Owner)
    (ok : valid b = true) (hCell : b.cells[v.cell]? = some c)
    (hLoc : localStep b v c = some q) (run : propose b v = some q) : valid q = true := by
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hi : v.cell < b.cells.length := (List.getElem?_eq_some_iff.mp hCell).1
  have hCtrlCell := controls_cell_get _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
  have hCtrlS := hCtrl
  simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCtrlS
  -- Helper for simple same-owner/same-used/same-custody/same-charged/same-pin local transitions
  have hSimple : ∀ (c' : Owner),
      c'.tenure = c.tenure → c'.pin = c.pin → c'.custody = c.custody →
      c'.identity = c.identity → c'.route = c.route → c'.faults = c.faults →
      charged c' = charged c → c.phase ≠ .producing → c'.phase ≠ .producing →
      c.phase ∉ [Phase.requested, .committed, .finished, .fault] →
      c'.phase ∉ [Phase.requested, .committed, .finished, .fault] →
      ((![Phase.free, .debited, .reserved, .decremented, .done].contains c'.phase) =
        (![Phase.free, .debited, .reserved, .decremented, .done].contains c.phase)) →
      (([Phase.live, .ready, .claimed, .requested].contains c'.phase) =
        ([Phase.live, .ready, .claimed, .requested].contains c.phase)) →
      ((![Phase.free, .debited, .reserved, .pinned].contains c'.phase) =
        (![Phase.free, .debited, .reserved, .pinned].contains c.phase)) →
      q = setOwner b v.cell c' → valid q = true := by
    intro c' hTen hPin hCus hId hRt hFlt hCh hNP hNP' hNo hNo' hP1 hP2 hP3 hq
    subst hq
    have hUsedEq : used (setOwner b v.cell c') = used b :=
      filter_set_same b.cells v.cell c c' charged hCell hCh
    have hOwnEq : owners (setOwner b v.cell c') = owners b := by
      simp only [owners, setOwner, filterMap_set_eq b.cells v.cell c c' Owner.custody hCell hCus]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c hNP]; exact hNo)
    refine valid_of_core b (setOwner b v.cell c') v ok run ?_ (by simp [setOwner, hLenC]) hLenE
      hPart ?_ (by rw [hUsedEq]; exact hUsedLe) (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
        hUsedEq, hOwnEq]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c c' hDebAttr hCell (Or.inr (Or.inr ⟨hCh, hRt⟩)),
        ?_⟩, hEndAttr⟩
      intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        have hOld := hCellAttr c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
        refine ⟨?_, ?_⟩
        · simpa [originMatches, hId, hRt, hPin, hCus] using hOld.1
        · have hNF' : c'.phase ≠ .fault := fun h => hNo' (by simp [h])
          simp [faultBacked, hNF']
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hTenEq : (((b.cells.set v.cell c').map producerView).filter charged).map Owner.tenure =
          ((b.cells.map producerView).filter charged).map Owner.tenure := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_same_pred b.cells v.cell c c' charged Owner.tenure hCell hCh hTen
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩, beq_iff_eq.mpr hResEq⟩
      · rw [hTenEq]; exact hCtrlS.1.1.1
      · intro x hx
        simp only [List.mem_filter, List.mem_map] at hx
        obtain ⟨⟨y, hy, rfl⟩, hcy⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          rw [producerView_tenure, hTen, ← producerView_tenure c]
          exact hCtrlS.1.1.2 (producerView c) (List.mem_filter.mpr
            ⟨List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩), by
              rw [producerView_charged, ← hCh]; simpa [producerView_charged] using hcy⟩)
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hCtrlS.1.1.2 (producerView y) (List.mem_filter.mpr
            ⟨List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩), hcy⟩)
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          have hpv : producerView c = c := producerView_phase_of_ne c hNP
          have hpv' : producerView c' = c' := producerView_phase_of_ne c' hNP'
          rw [hpv] at hCtrlCell; rw [hpv']
          have hNF : c.phase ≠ .fault := fun h => hNo (by simp [h])
          have hNF' : c'.phase ≠ .fault := fun h => hNo' (by simp [h])
          simp only
          refine ⟨⟨⟨beq_iff_eq.mpr (by rw [hPin, hP1]; exact hCtrlCell.1), ?_⟩, ?_,
            beq_iff_eq.mpr (by rw [hId, hP3]; exact hCtrlCell.2.2.2.1)⟩, ?_⟩
          · simp only [beq_false_of_ne hNF', Bool.false_eq_true, ↓reduceIte, hCus, hP2]
            have hc1 := hCtrlCell.2.1
            simp only [beq_false_of_ne hNF, Bool.false_eq_true, ↓reduceIte] at hc1
            exact hc1
          · simp only [beq_false_of_ne hNF', Bool.false_eq_true, ↓reduceIte, hFlt]
            have hc2 := hCtrlCell.2.2.1
            simp only [beq_false_of_ne hNF, Bool.false_eq_true, ↓reduceIte] at hc2
            exact hc2
          · rw [hPin]
            have hChk := hCtrlCell.2.2.2.2
            cases hcp : c.pin with
            | none => rfl
            | some l =>
              rw [hcp] at hChk
              simp only [Option.all_some] at hChk ⊢
              cases he : (b.endpoints.map endpointView)[l.endpoint]? with
              | none => simp [he] at hChk
              | some e =>
                simp only [he, Option.any_some, Bool.and_eq_true] at hChk ⊢
                refine ⟨hChk.1, ?_⟩
                cases hp' : c'.phase <;> simp only
                all_goals first | rfl | exact absurd hp' hNP' | exact absurd hp' hNF' | (rw [hp'] at hNo'; simp at hNo')
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨e, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp := hmem
        have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell c').map producerView) ⟨j, e.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
          intro k ps hne
          simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          have hOld := hNoRep (producerView c) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩))
          simpa [producerView_charged, producerView_tenure, hCh, hTen] using hOld
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        have hOld := hCustB c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
        simpa [custodyBacked, hCus, hId] using hOld
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  unfold localStep at hLoc
  cases hA : v.action <;> cases hP : c.phase <;>
    simp only [hA, hP, Bind.bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at hLoc
  all_goals first | contradiction | skip
  · -- debit on .free
    obtain ⟨_, hGuard, hBody⟩ := hLoc
    split at hGuard; rotate_left; · simp at hGuard
    rename_i hG
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hG
    have hClear : c.pin = none ∧ c.custody = none ∧ c.identity = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hRouteOk : ∀ (c' : Owner),
        c' = { c with phase := .debited, tenure := b.next, route := v.route } →
        q = { setOwner b v.cell c' with next := b.next + 1, debits := b.debits + 1 } →
        (b.routeBudgets.isEmpty = true ∨ v.route.any (fun r => (b.routeBudgets.lookup r).isSome) = true) →
        valid q = true := by
      intro c' hc' hq hRtOk
      subst hq; subst hc'
      have hUsedInc : used (setOwner b v.cell
          { c with phase := .debited, tenure := b.next, route := v.route }) = used b + 1 :=
        filter_set_inc b.cells v.cell c _ charged hCell (by simp [charged, hP]) (by simp [charged] <;> decide)
      have hOwnEq : owners { setOwner b v.cell
          { c with phase := .debited, tenure := b.next, route := v.route } with
          next := b.next + 1, debits := b.debits + 1 } = owners b := by
        dsimp only [owners, setOwner]
        rw [filterMap_set_eq b.cells v.cell c
          { c with phase := .debited, tenure := b.next, route := v.route } Owner.custody hCell rfl]
      have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
        (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
      refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
        (by change used (setOwner b v.cell _) ≤ b.capacity; rw [hUsedInc]; omega)
        (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
      · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          hOwnEq]
        refine ⟨⟨?_, hArrSub⟩, hOwnSub⟩
        change b.debits + 1 = used (setOwner b v.cell _)
        rw [hUsedInc, hDebEq]
      · dsimp only [setOwner]
        simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        refine ⟨⟨?_, ?_⟩, hEndAttr⟩
        · rcases hRtOk with hEmpty | hLook
          · simp [debitsAttributed, hEmpty]
          · exact debitsAttributed_setOwner b v.cell c _ hDebAttr hCell (Or.inr (Or.inl hLook))
        · intro x hx
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            simp [originMatches, faultBacked, hClear.2.2.1]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · have hPermTen : (((b.cells.set v.cell
            { c with phase := .debited, tenure := b.next, route := v.route }).map producerView).filter charged).map Owner.tenure
            |>.Perm (b.next :: ((b.cells.map producerView).filter charged).map Owner.tenure) := by
          rw [active_tenures_eq, active_tenures_eq]
          exact filter_map_set_insert b.cells v.cell c _ charged Owner.tenure hCell
            (by simp [charged, hP]) (by simp [charged] <;> decide)
        have hNotMem : b.next ∉ ((b.cells.map producerView).filter charged).map Owner.tenure := by
          intro hm
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
          have hlt := hCtrlS.1.1.2 x hx
          omega
        dsimp only [setOwner]
        simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨hPermTen.nodup_iff.mpr (List.nodup_cons.mpr ⟨hNotMem, hCtrlS.1.1.1⟩), ?_⟩,
          ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩, beq_iff_eq.mpr hResEq⟩
        · intro x hx
          have hMem : x.tenure ∈ (((b.cells.set v.cell
              { c with phase := .debited, tenure := b.next, route := v.route }).map producerView).filter charged).map Owner.tenure :=
            List.mem_map_of_mem hx
          rcases List.mem_cons.mp (hPermTen.subset hMem) with heq | hOld
          · omega
          · obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hOld
            have hlt := hCtrlS.1.1.2 y hy
            omega
        · intro ⟨x, k⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          simp only [List.getElem?_map] at hmem
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hmem
            simp only [Option.map_some, Option.some.injEq] at hmem; subst x
            simp [producerView, hClear.1, hClear.2.1, hClear.2.2.1, hClear.2.2.2]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
            exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        · intro ⟨e, j⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          have hEp := hmem
          have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
          obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
          have hWorkEq : ∀ k ps, k ≠ v.cell →
              workerAt ((b.cells.set v.cell
                { c with tenure := b.next, phase := .debited, route := v.route }).map producerView)
                ⟨j, e.incarnation⟩ k ps =
              workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
            intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
          simp only at hOld ⊢
          refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
          · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
            rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
          · cases hpr : e.producer with
            | free => rfl
            | arbitrating k =>
              have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
              dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
            | granted k =>
              have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
              have h2 := hOld.2; rw [hpr] at h2
              dsimp only
              rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
                List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
              exact h2
        · intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            simp only [producerView_charged, producerView_tenure, Bool.or_eq_true,
              Bool.not_eq_true']
            right
            rw [Bool.eq_false_iff]
            intro hm
            have hlt := hRepLt b.next (List.contains_iff_mem.mp hm)
            omega
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
      · dsimp only [setOwner]
        simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨⟨fun x hx => Nat.lt_succ_of_lt (hArrLt x hx),
          fun x hx => Nat.lt_succ_of_lt (hOrigLt x hx)⟩,
          fun x hx => Nat.lt_succ_of_lt (hRepLt x hx)⟩,
          fun x hx => Nat.lt_succ_of_lt (hRefLt x hx)⟩, ?_⟩, hEndClean⟩, hRefPop⟩
        intro x hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [custodyBacked, hClear.2.2.1]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    cases hVR : v.route with
    | none =>
      cases hEmpty : b.routeBudgets.isEmpty with
      | false => simp [hVR, hEmpty, failure] at hBody
      | true =>
        simp only [hVR, hEmpty, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hBody
        obtain ⟨_, _, hEq⟩ := hBody
        exact hRouteOk _ (by simp [hVR]) hEq.symm (Or.inl hEmpty)
    | some r =>
      cases hEmpty : b.routeBudgets.isEmpty with
      | true =>
        simp only [hVR, hEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hBody
        exact hRouteOk _ (by simp [hVR]) hBody.symm (Or.inl hEmpty)
      | false =>
        simp only [hVR, hEmpty, Bool.not_false, ↓reduceIte] at hBody
        cases hLook : b.routeBudgets.lookup r with
        | none => simp [hLook] at hBody
        | some lim =>
          simp only [hLook, Option.bind_eq_some_iff, Option.some.injEq] at hBody
          obtain ⟨_, _, hEq⟩ := hBody
          exact hRouteOk _ (by simp [hVR]) hEq.symm (Or.inr (by simp [hVR, hLook]))
  · -- reserve on .debited
    obtain ⟨_, _, hEq⟩ := hLoc
    exact hSimple { c with phase := .reserved } rfl rfl rfl rfl rfl rfl
      (by simp [charged, hP] <;> decide) (by simp [hP]) (by simp) (by simp [hP]) (by simp)
      (by simp [hP]) (by simp [hP]) (by simp [hP]) hEq.symm
  · -- cancel on .debited
    obtain ⟨_, _, hEq⟩ := hLoc
    subst hEq
    have hClear : c.pin = none ∧ c.custody = none ∧ c.identity = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hUsedDec := filter_set_dec b.cells v.cell c { tally := c.tally } charged hCell
      (by simp [charged, hP] <;> decide) (by simp [charged] <;> decide)
    have hOwnEq : owners { setOwner b v.cell { tally := c.tally } with debits := b.debits - 1 } =
        owners b := by
      dsimp only [owners, setOwner]
      rw [filterMap_set_eq b.cells v.cell c _ Owner.custody hCell (by simp [hClear.2.1])]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
      (by simp only [used, setOwner] at hUsedLe ⊢; omega)
      (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hOwnEq]
      refine ⟨⟨by simp only [used, setOwner] at hDebEq ⊢; omega, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c _ hDebAttr hCell (Or.inl (by simp [charged])),
        ?_⟩, hEndAttr⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        simp [originMatches, faultBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hSubTen : (((b.cells.set v.cell { tally := c.tally }).map producerView).filter charged).map Owner.tenure
          |>.Sublist (((b.cells.map producerView).filter charged).map Owner.tenure) := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_drop b.cells v.cell c _ charged Owner.tenure hCell (by simp [charged])
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1.sublist hSubTen, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro x hx
        have hm := hSubTen.subset (List.mem_map_of_mem hx)
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
        exact hyEq ▸ hCtrlS.1.1.2 y hy
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          simp [producerView]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨e, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp := hmem
        have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell { tally := c.tally }).map producerView) ⟨j, e.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
          intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [producerView, charged]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk; simp [custodyBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- cancel on .reserved
    obtain ⟨_, _, hEq⟩ := hLoc
    subst hEq
    have hClear : c.pin = none ∧ c.custody = none ∧ c.identity = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hUsedDec := filter_set_dec b.cells v.cell c { tally := c.tally } charged hCell
      (by simp [charged, hP] <;> decide) (by simp [charged] <;> decide)
    have hOwnEq : owners { setOwner b v.cell { tally := c.tally } with debits := b.debits - 1 } =
        owners b := by
      dsimp only [owners, setOwner]
      rw [filterMap_set_eq b.cells v.cell c _ Owner.custody hCell (by simp [hClear.2.1])]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
      (by simp only [used, setOwner] at hUsedLe ⊢; omega)
      (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hOwnEq]
      refine ⟨⟨by simp only [used, setOwner] at hDebEq ⊢; omega, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c _ hDebAttr hCell (Or.inl (by simp [charged])),
        ?_⟩, hEndAttr⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        simp [originMatches, faultBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hSubTen : (((b.cells.set v.cell { tally := c.tally }).map producerView).filter charged).map Owner.tenure
          |>.Sublist (((b.cells.map producerView).filter charged).map Owner.tenure) := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_drop b.cells v.cell c _ charged Owner.tenure hCell (by simp [charged])
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1.sublist hSubTen, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro x hx
        have hm := hSubTen.subset (List.mem_map_of_mem hx)
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
        exact hyEq ▸ hCtrlS.1.1.2 y hy
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          simp [producerView]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨e, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp := hmem
        have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell { tally := c.tally }).map producerView) ⟨j, e.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
          intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [producerView, charged]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk; simp [custodyBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- drop on .live
    cases hCus : c.custody with
    | none => simp [hCus] at hLoc
    | some id =>
      simp only [hCus, Option.bind_eq_some_iff, Option.some.injEq] at hLoc
      obtain ⟨_, _, hEq⟩ := hLoc
      exact hSimple { c with phase := .ready } rfl rfl rfl rfl rfl rfl
        (by simp [charged, hP] <;> decide) (by simp [hP]) (by simp) (by simp [hP]) (by simp)
        (by simp [hP]) (by simp [hP]) (by simp [hP]) (by rw [← hEq]; simp [hCus])
  · -- claim on .ready
    obtain ⟨_, _, hEq⟩ := hLoc
    exact hSimple { c with phase := .claimed } rfl rfl rfl rfl rfl rfl
      (by simp [charged, hP] <;> decide) (by simp [hP]) (by simp) (by simp [hP]) (by simp)
      (by simp [hP]) (by simp [hP]) (by simp [hP]) hEq.symm
  · -- done on .decremented
    obtain ⟨_, _, hEq⟩ := hLoc
    subst hEq
    let term : Owner := { c with phase := .done, tally := c.tally + 1 }
    have hClear : c.pin = none ∧ c.custody = none ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hUsedDec := filter_set_dec b.cells v.cell c term charged hCell
      (by simp [charged, hP] <;> decide) (by simp [charged, term])
    have hOwnEq : owners { setOwner b v.cell term with
        repayments := c.tenure :: b.repayments, debits := b.debits - 1 } = owners b := by
      dsimp only [owners, setOwner]
      rw [filterMap_set_eq b.cells v.cell c term Owner.custody hCell rfl]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    have hTenLt : c.tenure < b.next := by
      have hm : producerView c ∈ (b.cells.map producerView).filter charged :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩), by
          rw [producerView_charged]; simp [charged, hP] <;> decide⟩
      simpa [producerView_tenure] using hCtrlS.1.1.2 (producerView c) hm
    have hNdActive : ((b.cells.filter charged).map Owner.tenure).Nodup := by
      rw [← active_tenures_eq]; exact hCtrlS.1.1.1
    refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
      (by dsimp only [term] at hUsedDec; simp only [used, setOwner] at hUsedLe ⊢; omega)
      (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hOwnEq]
      refine ⟨⟨by dsimp only [term] at hUsedDec; simp only [used, setOwner] at hDebEq ⊢; omega, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c term hDebAttr hCell (Or.inl (by simp [charged, term])),
        ?_⟩, hEndAttr⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        have hOld := hCellAttr c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
        exact ⟨hOld.1, by simp [faultBacked]⟩
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hSubTen : (((b.cells.set v.cell term).map producerView).filter charged).map Owner.tenure
          |>.Sublist (((b.cells.map producerView).filter charged).map Owner.tenure) := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_drop b.cells v.cell c term charged Owner.tenure hCell
          (by simp [charged, term])
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1.sublist hSubTen, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro x hx
        have hm := hSubTen.subset (List.mem_map_of_mem hx)
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
        exact hyEq ▸ hCtrlS.1.1.2 y hy
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          simp [producerView, hClear.1, hClear.2.1, hClear.2.2.1, hClear.2.2.2]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨e, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp := hmem
        have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell term).map producerView) ⟨j, e.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
          intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [producerView, charged]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          simp only [producerView_charged, producerView_tenure, Bool.or_eq_true,
            Bool.not_eq_true']
          cases hcy : charged y with
          | false => exact Or.inl rfl
          | true =>
            right
            have hOld := hNoRep (producerView y)
              (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
            simp only [producerView_charged, producerView_tenure, hcy, Bool.not_true,
              Bool.false_or, Bool.not_eq_true'] at hOld
            rw [Bool.eq_false_iff]
            intro hmem
            rcases List.mem_cons.mp (List.contains_iff_mem.mp hmem) with heq | hm
            · exact nodup_filter_distinct b.cells charged Owner.tenure hNdActive hCell hk
                (by simp [charged, hP] <;> decide) hcy (Ne.symm hki) heq.symm
            · exact Bool.eq_false_iff.mp hOld (List.contains_iff_mem.mpr hm)
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true, List.all_cons, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, ⟨hTenLt, hRepLt⟩⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        exact hCustB c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- reclaim on .done
    obtain ⟨_, _, hEq⟩ := hLoc
    subst hEq
    have hClear : c.pin = none ∧ c.custody = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.1⟩
    have hUsedEq : used (setOwner b v.cell { tally := c.tally }) = used b :=
      filter_set_same b.cells v.cell c { tally := c.tally } charged hCell (by simp [charged, hP])
    have hOwnEq : owners (setOwner b v.cell { tally := c.tally }) = owners b := by
      dsimp only [owners, setOwner]
      rw [filterMap_set_eq b.cells v.cell c _ Owner.custody hCell (by simp [hClear.2.1])]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
      (by rw [hUsedEq]; exact hUsedLe) (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hUsedEq, hOwnEq]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c _ hDebAttr hCell (Or.inl (by simp [charged])),
        ?_⟩, hEndAttr⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        simp [originMatches, faultBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hSubTen : (((b.cells.set v.cell { tally := c.tally }).map producerView).filter charged).map Owner.tenure
          |>.Sublist (((b.cells.map producerView).filter charged).map Owner.tenure) := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_drop b.cells v.cell c _ charged Owner.tenure hCell (by simp [charged])
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1.sublist hSubTen, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro x hx
        have hm := hSubTen.subset (List.mem_map_of_mem hx)
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
        exact hyEq ▸ hCtrlS.1.1.2 y hy
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          simp [producerView]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨e, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp := hmem
        have hOld := hCtrlS.2 (e, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j e hEp
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell { tally := c.tally }).map producerView) ⟨j, e.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, e.incarnation⟩ k ps := by
          intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [producerView, charged]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk; simp [custodyBacked]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)

private theorem arrive_valid (b q : Bank) (v : Event) (e : Endpoint)
    (ok : valid b = true) (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hInc : e.incarnation = v.endpoint.incarnation)
    (hAct : e.membership = .active)
    (hAcc : acceptsArrival b e v.route = true)
    (hq : q = { setEndpoint b v.endpoint.endpoint
                  { e with incoming := e.incoming ++ [(b.next, v.route)] } with
                next := b.next + 1, arrivals := b.next :: b.arrivals,
                origins := (b.next, v.endpoint, v.route) :: b.origins })
    (run : propose b v = some q) : valid q = true := by
  subst hq
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  let e' : Endpoint := { e with incoming := e.incoming ++ [(b.next, v.route)] }
  have hAcc' := hAcc
  simp only [acceptsArrival, Bool.and_eq_true, decide_eq_true_eq] at hAcc'
  have hOwnPerm : (owners { setEndpoint b v.endpoint.endpoint e' with
      next := b.next + 1, arrivals := b.next :: b.arrivals,
      origins := (b.next, v.endpoint, v.route) :: b.origins }).Perm (b.next :: owners b) := by
    simp only [owners, setEndpoint]
    have hFlat : ((b.endpoints.set v.endpoint.endpoint e').flatMap
        (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
        (b.next :: b.endpoints.flatMap (fun x => x.incoming.map Prod.fst ++ x.returned)) := by
      refine flatMap_set_cons b.endpoints v.endpoint.endpoint e e' b.next _ hEp ?_
      simp only [e', List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      exact List.perm_middle
    exact ((hFlat.append_left _).trans List.perm_middle)
  have hFreshOwn : b.next ∉ owners b := fun hm => Nat.lt_irrefl _ (hArrLt _ (hOwnSub _ hm))
  have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
    cases hv : v.endpoint; simp [hv] at hInc; simp [hInc]
  have hRQ : ∀ r, routeQueued { setEndpoint b v.endpoint.endpoint e' with
      next := b.next + 1, arrivals := b.next :: b.arrivals,
      origins := (b.next, v.endpoint, v.route) :: b.origins } r =
      routeQueued b r + (if v.route == r then 1 else 0) := by
    intro r
    unfold routeQueued
    have hs := sum_map_set b.endpoints v.endpoint.endpoint e e' (fun x => queuedCount x.incoming r) hEp
    have hqc : queuedCount e'.incoming r = queuedCount e.incoming r + (if v.route == r then 1 else 0) := by
      simp only [queuedCount, e', List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      split <;> simp
    dsimp only [setEndpoint] at hs ⊢
    omega
  refine valid_of_core b _ v ok run ?_ hLenC (by simp [setEndpoint, hLenE]) hPart ?_
    hUsedLe (hOwnPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFreshOwn, hOwnNd⟩)) ?_ ?_
  · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
    refine ⟨⟨hDebEq, fun x hx => hOwnPerm.mem_iff.mpr ?_⟩, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hOld
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hArrSub x hOld)
    · rcases List.mem_cons.mp (hOwnPerm.mem_iff.mp hx) with rfl | hOld
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hOwnSub x hOld)
  · simp only [routeAttributed, debitsAttributed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hDebAttr, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hOM, hFB⟩ := hCellAttr x hx
      refine ⟨?_, ?_⟩
      · cases hi : x.identity with
        | none => simp [originMatches, hi]
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [originMatches, hi, Option.all_some, Bool.and_eq_true, beq_iff_eq] at hOM ⊢
          have hlt := lookup_some_lt b.origins id' b.next (l', r')
            (List.all_eq_true.mpr fun p hp => decide_eq_true (hOrigLt p hp)) hOM.1.1.1
          rw [lookup_cons_ne b.next id' _ _ (Nat.ne_of_lt hlt)]
          exact hOM
      · cases hi : x.identity with
        | none => simpa [faultBacked, hi] using hFB
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [faultBacked, hi, Option.any_some, setEndpoint] at hFB ⊢
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hFB ⊢; rw [hEp] at hFB
            rw [List.getElem?_set_self hj]; simpa [e'] using hFB
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hFB
    · intro ⟨row, j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [List.getElem?_map, setEndpoint] at hmem
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst row
        intro ⟨id', r'⟩ hin
        rw [hRQ r']
        rcases List.mem_append.mp hin with hOld | hNew
        · have hRow := hEndAttr ((e.incarnation, e.incoming), v.endpoint.endpoint)
            (by rw [List.mem_zipIdx_iff_getElem?]; simp [hEp]) (id', r') hOld
          simp only [setEndpoint, beq_iff_eq] at hRow ⊢
          have hlt := lookup_some_lt b.origins id' b.next _
            (List.all_eq_true.mpr fun p hp => decide_eq_true (hOrigLt p hp)) hRow.1.2
          rw [lookup_cons_ne b.next id' _ _ (Nat.ne_of_lt hlt)]
          refine ⟨⟨hRow.1.1, hRow.1.2⟩, ?_⟩
          by_cases heq : v.route = r'
          · rw [← heq]; simp [hAcc'.2]
          · simp [heq, hRow.2]
        · simp only [List.mem_singleton, Prod.mk.injEq] at hNew
          obtain ⟨rfl, rfl⟩ := hNew
          simp [setEndpoint, hAcc'.1.2, hAcc'.2, hLeaseEq]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        have hRow := hEndAttr (row, j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        intro ⟨id', r'⟩ hin
        have hEntry := hRow (id', r') hin
        rw [hRQ r']
        simp only [setEndpoint, beq_iff_eq] at hEntry ⊢
        have hlt := lookup_some_lt b.origins id' b.next _
          (List.all_eq_true.mpr fun p hp => decide_eq_true (hOrigLt p hp)) hEntry.1.2
        rw [lookup_cons_ne b.next id' _ _ (Nat.ne_of_lt hlt)]
        refine ⟨⟨hEntry.1.1, hEntry.1.2⟩, ?_⟩
        by_cases heq : v.route = r'
        · rw [← heq]; simp [hAcc'.2]
        · simp [heq, hEntry.2]
  · have hCtrlEq : controls (b.cells.map producerView)
        ((b.endpoints.set v.endpoint.endpoint e').map endpointView) b.next =
        controls (b.cells.map producerView) (b.endpoints.map endpointView) b.next := by
      refine controls_congr_ep _ _ _ _ (by simp) fun j x y hx hy => ?_
      simp only [List.getElem?_map] at hx hy
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [hEp] at hx; rw [List.getElem?_set_self hj] at hy
        simp at hx hy; subst x; subst y; simp [endpointView, e']
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hy; rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [setEndpoint]
    simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨controls_mono_next _ _ (hCtrlEq.trans hCtrl) (Nat.le_succ _), hNoRep⟩, hRefNd⟩,
      hPubComp⟩, hResEq⟩
  · simp only [ledgerClosed, setEndpoint, Bool.and_eq_true, List.all_eq_true, List.all_cons, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨Nat.lt_succ_self _, fun x hx => Nat.lt_succ_of_lt (hArrLt x hx)⟩,
      ⟨Nat.lt_succ_self _, fun x hx => Nat.lt_succ_of_lt (hOrigLt x hx)⟩⟩,
      fun x hx => Nat.lt_succ_of_lt (hRepLt x hx)⟩,
      fun x hx => Nat.lt_succ_of_lt (hRefLt x hx)⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      have hOld := hCustB x hx
      cases hi : x.identity with
      | none => simp [custodyBacked, hi]
      | some p =>
        rcases p with ⟨id', l', r'⟩
        simp only [custodyBacked, hi, Option.all_some] at hOld ⊢
        by_cases hlj : l'.endpoint = v.endpoint.endpoint
        · rw [hlj] at hOld ⊢; rw [hEp] at hOld
          rw [List.getElem?_set_self hj]; simpa [e'] using hOld
        · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hOld
    · intro ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
        simp [hAct]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · intro ref href ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
        intro p hp
        rcases List.mem_append.mp hp with hOld | hNew
        · exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩) p hOld
        · simp only [List.mem_singleton] at hNew; subst p
          have hlt := hRefLt ref href
          exact bne_iff_ne.mpr (Nat.ne_of_gt hlt)
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)

private theorem collect_valid (b q : Bank) (v : Event) (e : Endpoint) (id : Nat)
    (tail : List Nat) (ok : valid b = true) (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hRet : e.returned = id :: tail)
    (hq : q = { setEndpoint b v.endpoint.endpoint { e with returned := tail } with
                archived := id :: b.archived })
    (run : propose b v = some q) : valid q = true := by
  subst hq
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  let e' : Endpoint := { e with returned := tail }
  have hOwnPerm : (owners { setEndpoint b v.endpoint.endpoint e' with
      archived := id :: b.archived }).Perm (owners b) := by
    simp only [owners, setEndpoint]
    have hFlat : ([id] ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
        (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
        (b.endpoints.flatMap (fun x => x.incoming.map Prod.fst ++ x.returned)) := by
      refine flatMap_set_drop_prefix b.endpoints v.endpoint.endpoint e e' [id] _ hEp ?_
      simp only [e', hRet, List.singleton_append]
      exact List.perm_middle.symm
    have hStep : ((id :: b.archived) ++ b.cells.filterMap Owner.custody ++
        (b.endpoints.set v.endpoint.endpoint e').flatMap
          (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
        (b.archived ++ b.cells.filterMap Owner.custody ++
          ([id] ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
            (fun x => x.incoming.map Prod.fst ++ x.returned))) := by
      simp only [List.cons_append]
      exact List.perm_middle.symm
    exact hStep.trans (hFlat.append_left _)
  have hEndViewEq : (b.endpoints.set v.endpoint.endpoint e').map endpointView =
      b.endpoints.map endpointView :=
    map_replace endpointView b.endpoints v.endpoint.endpoint e e' hEp rfl
  have hInMapEq : (b.endpoints.set v.endpoint.endpoint e').map (fun x => (x.incarnation, x.incoming)) =
      b.endpoints.map (fun x => (x.incarnation, x.incoming)) :=
    map_replace (fun x => (x.incarnation, x.incoming)) b.endpoints v.endpoint.endpoint e e' hEp rfl
  have hRQEq : ∀ r, routeQueued { setEndpoint b v.endpoint.endpoint e' with
      archived := id :: b.archived } r = routeQueued b r := by
    intro r
    unfold routeQueued
    exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
      b.endpoints v.endpoint.endpoint e e' hEp rfl)
  have hBackedPres : ∀ id' (l' : Lease),
      (b.archived.contains id' || b.endpoints[l'.endpoint]?.any (·.returned.contains id')) = true →
      ((id :: b.archived).contains id' ||
        (b.endpoints.set v.endpoint.endpoint e')[l'.endpoint]?.any (·.returned.contains id')) = true := by
    intro id' l' hB
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons] at hB ⊢
    rcases hB with hArch | hInRet
    · exact Or.inl (Or.inr hArch)
    · by_cases hlj : l'.endpoint = v.endpoint.endpoint
      · rw [hlj] at hInRet ⊢; rw [hEp] at hInRet
        rw [List.getElem?_set_self hj]
        simp only [Option.any_some, List.contains_iff_mem, hRet, List.mem_cons] at hInRet ⊢
        rcases hInRet with rfl | hTail
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hTail
      · rw [List.getElem?_set_ne (Ne.symm hlj)]
        exact Or.inr hInRet
  refine valid_of_core b _ v ok run ?_ hLenC (by simp [setEndpoint, hLenE]) hPart ?_
    hUsedLe (hOwnPerm.nodup_iff.mpr hOwnNd) ?_ ?_
  · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
    exact ⟨⟨hDebEq, fun x hx => hOwnPerm.mem_iff.mpr (hArrSub x hx)⟩,
      fun x hx => hOwnSub x (hOwnPerm.mem_iff.mp hx)⟩
  · simp only [routeAttributed, debitsAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨hDebAttr, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨hOM, hFB⟩ := hCellAttr x hx
      refine ⟨hOM, ?_⟩
      cases hi : x.identity with
      | none => simpa [faultBacked, hi] using hFB
      | some p =>
        rcases p with ⟨id', l', r'⟩
        simp only [faultBacked, hi, Option.any_some, setEndpoint] at hFB ⊢
        rcases Bool.or_eq_true _ _ |>.mp hFB with h1 | h2
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inl h1)
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hBackedPres id' l' h2))
    · intro ⟨row, j⟩ hmem ⟨id', r'⟩ hin
      rw [hRQEq r']
      dsimp only [setEndpoint] at hmem ⊢
      rw [hInMapEq] at hmem
      exact hEndAttr (row, j) hmem (id', r') hin
  · dsimp only [setEndpoint]
    simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    rw [hEndViewEq]
    exact ⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩
  · dsimp only [setEndpoint]
    simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      have hOld := hCustB x hx
      cases hi : x.identity with
      | none => simp [custodyBacked, hi]
      | some p =>
        rcases p with ⟨id', l', r'⟩
        simp only [custodyBacked, hi, Option.all_some] at hOld ⊢
        rcases Bool.or_eq_true _ _ |>.mp hOld with h1 | h2
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inl h1)
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hBackedPres id' l' h2))
    · intro ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
        have hOld := hEndClean e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩)
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        rcases hOld.2 with h1 | h2
        · exact Or.inl h1
        · rw [hRet] at h2; cases h2
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · intro ref href ep' hep'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
      by_cases hkj : k = v.endpoint.endpoint
      · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
        exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩)
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
        exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)

private theorem lifecycle_valid (b q : Bank) (v : Event) (e updated : Endpoint)
    (ok : valid b = true) (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hInc : e.incarnation = v.endpoint.incarnation)
    (hLife : lifecycle b v e = some updated)
    (hq : q = if v.action == .acknowledge then
                { setEndpoint b v.endpoint.endpoint updated with
                  archived := e.returned ++ b.archived }
              else setEndpoint b v.endpoint.endpoint updated)
    (run : propose b v = some q) : valid q = true := by
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  have hCtrlS := hCtrl
  simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCtrlS
  have hStep : ∀ (e' : Endpoint),
      q = setEndpoint b v.endpoint.endpoint e' →
      e'.incoming = e.incoming → e'.returned = e.returned →
      e'.incarnation = e.incarnation →
      (∀ (k : Nat) (c : Owner), b.cells[k]? = some c → c.pin = some ⟨v.endpoint.endpoint, e.incarnation⟩ →
        (e'.membership == .active || e'.membership == .retiredOpen) = true) →
      e'.requests = e.requests → e'.producer = e.producer →
      ((e'.membership == .active || e'.membership == .retiredOpen) || e'.incoming.isEmpty) = true →
      ((e'.membership != .vacant && e'.membership != .acknowledged) || e'.returned.isEmpty) = true →
      valid q = true := by
    intro e' hq' hInEq hRetEq hIncEq hPinOk hReqEq hProdEq hClean1 hClean2
    subst hq'
    have hOwnEq : owners (setEndpoint b v.endpoint.endpoint e') = owners b := by
      dsimp only [owners, setEndpoint]
      rw [flatMap_set_eq b.endpoints v.endpoint.endpoint e e'
        (fun x => x.incoming.map Prod.fst ++ x.returned) hEp (by rw [hInEq, hRetEq])]
    have hInMapEq : (b.endpoints.set v.endpoint.endpoint e').map (fun x => (x.incarnation, x.incoming)) =
        b.endpoints.map (fun x => (x.incarnation, x.incoming)) :=
      map_replace (fun x => (x.incarnation, x.incoming)) b.endpoints v.endpoint.endpoint e e' hEp
        (by rw [hIncEq, hInEq])
    have hRQEq : ∀ r, routeQueued (setEndpoint b v.endpoint.endpoint e') r = routeQueued b r := by
      intro r; unfold routeQueued
      exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
        b.endpoints v.endpoint.endpoint e e' hEp (by rw [hInEq]))
    refine valid_of_core b _ v ok run ?_ hLenC (by simp [setEndpoint, hLenE]) hPart ?_
      hUsedLe (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hOwnEq]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · simp only [routeAttributed, debitsAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨hDebAttr, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨hOM, hFB⟩ := hCellAttr x hx
        refine ⟨hOM, ?_⟩
        cases hi : x.identity with
        | none => simpa [faultBacked, hi] using hFB
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [faultBacked, hi, Option.any_some, setEndpoint] at hFB ⊢
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hFB ⊢; rw [hEp] at hFB
            rw [List.getElem?_set_self hj]; simpa [hRetEq] using hFB
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hFB
      · intro ⟨row, j⟩ hmem ⟨id', r'⟩ hin
        rw [hRQEq r']
        dsimp only [setEndpoint] at hmem ⊢
        rw [hInMapEq] at hmem
        exact hEndAttr (row, j) hmem (id', r') hin
    · dsimp only [setEndpoint]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩, hNoRep⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro ⟨x, k⟩ hmem
        have hOld := hCtrlS.1.2 (x, k) hmem
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2
          rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk
            rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, Bool.and_eq_true,
              beq_iff_eq] at hChk ⊢
            have hGetX : (b.cells.map producerView)[k]? = some x :=
              (List.mem_zipIdx_iff_getElem?.mp hmem)
            simp only [List.getElem?_map] at hGetX
            cases hc0 : b.cells[k]? with
            | none => simp [hc0] at hGetX
            | some c0 =>
              simp only [hc0, Option.map_some, Option.some.injEq] at hGetX
              have hPin0 : c0.pin = some ⟨v.endpoint.endpoint, e.incarnation⟩ := by
                rw [← producerView_pin c0, hGetX, hcp]
                cases l; simp at hlj; subst hlj; simp [hChk.1.1]
              refine ⟨⟨hIncEq.trans hChk.1.1, hPinOk k c0 hc0 hPin0⟩, ?_⟩
              simpa [hReqEq, hProdEq] using hChk.2
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
          have hOld := hCtrlS.2 (endpointView e, v.endpoint.endpoint)
            (by rw [List.mem_zipIdx_iff_getElem?]; simp [hEp])
          simpa only [endpointView, hIncEq, hReqEq, hProdEq, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] using hOld
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · dsimp only [setEndpoint]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        have hOld := hCustB x hx
        cases hi : x.identity with
        | none => simp [custodyBacked, hi]
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [custodyBacked, hi, Option.all_some] at hOld ⊢
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hOld ⊢; rw [hEp] at hOld
            rw [List.getElem?_set_self hj]; simpa [hRetEq] using hOld
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hOld
      · intro ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          exact ⟨hClean1, hClean2⟩
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · intro ref href ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          intro p hp; rw [hInEq] at hp
          exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩) p hp
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  unfold lifecycle at hLife
  cases hA : v.action <;> cases hM : e.membership <;>
    simp only [hA, hM, Bind.bind, Option.bind_eq_some_iff, guard, pure] at hLife
  all_goals first | contradiction | skip
  · -- retire on .active
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    exact hStep _ hq rfl rfl rfl (fun _ _ _ _ => by simp) rfl rfl (by simp) (by simp)
  · -- seal on .retiredOpen
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    rename_i hg; cases h2; simp [hA] at hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    have hNoPin : ∀ (k : Nat) (c : Owner), b.cells[k]? = some c →
        c.pin ≠ some ⟨v.endpoint.endpoint, e.incarnation⟩ := by
      intro k c hk hPin
      have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
        cases hv : v.endpoint; simp [hv] at hInc; simp [hInc]
      have hPos := filter_pos_of_mem b.cells c (·.pin == some v.endpoint)
        (List.mem_iff_getElem?.mpr ⟨k, hk⟩) (by simp [hPin, hLeaseEq])
      have hZero : pins b v.endpoint = 0 := hg.1.2
      unfold pins at hZero; omega
    exact hStep _ hq rfl rfl rfl (fun k c hk hp => absurd hp (hNoPin k c hk)) rfl rfl
      (by simp [hg.1.1.2]) (by simp)
  · -- detach on .sealed
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    have hCl := valid_closed_ep b v.endpoint.endpoint e ok hEp (by simp [hM])
    exact hStep _ hq rfl rfl rfl (fun k c hk hp => absurd hp (hCl.1 k c hk)) rfl rfl
      (by simp [hCl.2.2.2.1]) (by simp)
  · -- destroy on .detached
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    have hCl := valid_closed_ep b v.endpoint.endpoint e ok hEp (by simp [hM])
    exact hStep _ hq rfl rfl rfl (fun k c hk hp => absurd hp (hCl.1 k c hk)) rfl rfl
      (by simp [hCl.2.2.2.1]) (by simp)
  · -- failed on .destroying
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    have hCl := valid_closed_ep b v.endpoint.endpoint e ok hEp (by simp [hM])
    exact hStep _ hq rfl rfl rfl (fun k c hk hp => absurd hp (hCl.1 k c hk)) rfl rfl
      (by simp [hCl.2.2.2.1]) (by simp)
  · -- acknowledge on .destroying
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    subst hq
    have hCl := valid_closed_ep b v.endpoint.endpoint e ok hEp (by simp [hM])
    let e' : Endpoint := { e with membership := .acknowledged, returned := [] }
    have hOwnPerm : (owners { setEndpoint b v.endpoint.endpoint e' with
        archived := e.returned ++ b.archived }).Perm (owners b) := by
      simp only [owners, setEndpoint]
      have hFlat : (e.returned ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
          (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
          (b.endpoints.flatMap (fun x => x.incoming.map Prod.fst ++ x.returned)) := by
        refine flatMap_set_drop_prefix b.endpoints v.endpoint.endpoint e e' e.returned _ hEp ?_
        simp only [e', hCl.2.2.2.1, List.map_nil, List.nil_append, List.append_nil]
        exact List.Perm.refl _
      have hMove : ((e.returned ++ b.archived) ++ b.cells.filterMap Owner.custody ++
          (b.endpoints.set v.endpoint.endpoint e').flatMap
            (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
          (b.archived ++ b.cells.filterMap Owner.custody ++
            (e.returned ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
              (fun x => x.incoming.map Prod.fst ++ x.returned))) := by
        simp only [List.append_assoc]
        have h1 : (e.returned ++ (b.archived ++ (b.cells.filterMap Owner.custody ++
            (b.endpoints.set v.endpoint.endpoint e').flatMap
              (fun x => x.incoming.map Prod.fst ++ x.returned)))).Perm
            ((b.archived ++ b.cells.filterMap Owner.custody) ++
              (e.returned ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
                (fun x => x.incoming.map Prod.fst ++ x.returned))) := by
          rw [← List.append_assoc b.archived, ← List.append_assoc e.returned]
          have hc := List.perm_append_comm (l₁ := e.returned)
            (l₂ := b.archived ++ b.cells.filterMap Owner.custody)
          simpa only [List.append_assoc] using hc.append_right _
        simpa only [List.append_assoc] using h1
      exact hMove.trans (hFlat.append_left _)
    have hInMapEq : (b.endpoints.set v.endpoint.endpoint e').map (fun x => (x.incarnation, x.incoming)) =
        b.endpoints.map (fun x => (x.incarnation, x.incoming)) :=
      map_replace (fun x => (x.incarnation, x.incoming)) b.endpoints v.endpoint.endpoint e e' hEp rfl
    have hRQEq : ∀ r, routeQueued { setEndpoint b v.endpoint.endpoint e' with
        archived := e.returned ++ b.archived } r = routeQueued b r := by
      intro r; unfold routeQueued
      exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
        b.endpoints v.endpoint.endpoint e e' hEp rfl)
    have hBackedPres : ∀ id' (l' : Lease),
        (b.archived.contains id' || b.endpoints[l'.endpoint]?.any (·.returned.contains id')) = true →
        ((e.returned ++ b.archived).contains id' ||
          (b.endpoints.set v.endpoint.endpoint e')[l'.endpoint]?.any (·.returned.contains id')) = true := by
      intro id' l' hB
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at hB ⊢
      rcases hB with hArch | hInRet
      · exact Or.inl (Or.inr hArch)
      · by_cases hlj : l'.endpoint = v.endpoint.endpoint
        · rw [hlj] at hInRet ⊢; rw [hEp] at hInRet
          simp only [Option.any_some, List.contains_iff_mem] at hInRet
          exact Or.inl (Or.inl hInRet)
        · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact Or.inr hInRet
    refine valid_of_core b _ v ok run ?_ hLenC (by simp [setEndpoint, hLenE]) hPart ?_
      hUsedLe (hOwnPerm.nodup_iff.mpr hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      exact ⟨⟨hDebEq, fun x hx => hOwnPerm.mem_iff.mpr (hArrSub x hx)⟩,
        fun x hx => hOwnSub x (hOwnPerm.mem_iff.mp hx)⟩
    · simp only [routeAttributed, debitsAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨hDebAttr, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨hOM, hFB⟩ := hCellAttr x hx
        refine ⟨hOM, ?_⟩
        cases hi : x.identity with
        | none => simpa [faultBacked, hi] using hFB
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [faultBacked, hi, Option.any_some, setEndpoint] at hFB ⊢
          rcases (Bool.or_eq_true _ _).mp hFB with h1 | h2
          · exact (Bool.or_eq_true _ _).mpr (Or.inl h1)
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (hBackedPres id' l' h2))
      · intro ⟨row, j⟩ hmem ⟨id', r'⟩ hin
        rw [hRQEq r']
        dsimp only [setEndpoint] at hmem ⊢
        rw [hInMapEq] at hmem
        exact hEndAttr (row, j) hmem (id', r') hin
    · dsimp only [setEndpoint]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩, hNoRep⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro ⟨x, k⟩ hmem
        have hOld := hCtrlS.1.2 (x, k) hmem
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk
            simp only [Option.map_some, Option.any_some, endpointView, Bool.and_eq_true,
              beq_iff_eq] at hChk
            have hGetX : (b.cells.map producerView)[k]? = some x :=
              (List.mem_zipIdx_iff_getElem?.mp hmem)
            simp only [List.getElem?_map] at hGetX
            cases hc0 : b.cells[k]? with
            | none => simp [hc0] at hGetX
            | some c0 =>
              simp only [hc0, Option.map_some, Option.some.injEq] at hGetX
              have hPin0 : c0.pin = some ⟨v.endpoint.endpoint, e.incarnation⟩ := by
                rw [← producerView_pin c0, hGetX, hcp]
                cases l; simp at hlj; subst hlj; simp [hChk.1.1]
              exact absurd hPin0 (hCl.1 k c0 hc0)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
          simp [endpointView, hCl.2.1, hCl.2.2.1]
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · dsimp only [setEndpoint]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        have hOld := hCustB x hx
        cases hi : x.identity with
        | none => simp [custodyBacked, hi]
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [custodyBacked, hi, Option.all_some] at hOld ⊢
          rcases (Bool.or_eq_true _ _).mp hOld with h1 | h2
          · exact (Bool.or_eq_true _ _).mpr (Or.inl h1)
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (hBackedPres id' l' h2))
      · intro ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          simp [hCl.2.2.2.1]
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · intro ref href ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩)
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- replace on .acknowledged
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    subst hq
    have hCl := valid_closed_ep b v.endpoint.endpoint e ok hEp (by simp [hM])
    have hRetNil : e.returned = [] := hCl.2.2.2.2 (Or.inr hM)
    let e' : Endpoint := {
      incarnation := e.incarnation + 1,
      membership := if activeCount b < b.activeLimit then Membership.active else .vacant }
    have hOwnEq : owners (setEndpoint b v.endpoint.endpoint e') = owners b := by
      dsimp only [owners, setEndpoint]
      rw [flatMap_set_eq b.endpoints v.endpoint.endpoint e e'
        (fun x => x.incoming.map Prod.fst ++ x.returned) hEp
        (by simp [e', hCl.2.2.2.1, hRetNil])]
    have hRQEq : ∀ r, routeQueued (setEndpoint b v.endpoint.endpoint e') r = routeQueued b r := by
      intro r; unfold routeQueued
      exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
        b.endpoints v.endpoint.endpoint e e' hEp (by simp [e', hCl.2.2.2.1]))
    refine valid_of_core b _ v ok run ?_ hLenC (by simp [setEndpoint, hLenE]) hPart ?_
      hUsedLe (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hOwnEq]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · simp only [routeAttributed, debitsAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨hDebAttr, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨hOM, hFB⟩ := hCellAttr x hx
        refine ⟨hOM, ?_⟩
        cases hi : x.identity with
        | none => simpa [faultBacked, hi] using hFB
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [faultBacked, hi, Option.any_some, setEndpoint] at hFB ⊢
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hFB ⊢; rw [hEp] at hFB
            rw [List.getElem?_set_self hj]; simpa [e', hRetNil] using hFB
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hFB
      · intro ⟨row, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map, setEndpoint] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst row
          simp
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          intro ⟨id', r'⟩ hin
          rw [hRQEq r']
          dsimp only [setEndpoint]
          exact hEndAttr (row, j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem]) (id', r') hin
    · dsimp only [setEndpoint]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩, hNoRep⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro ⟨x, k⟩ hmem
        have hOld := hCtrlS.1.2 (x, k) hmem
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk
            simp only [Option.map_some, Option.any_some, endpointView, Bool.and_eq_true,
              beq_iff_eq] at hChk
            have hGetX : (b.cells.map producerView)[k]? = some x :=
              (List.mem_zipIdx_iff_getElem?.mp hmem)
            simp only [List.getElem?_map] at hGetX
            cases hc0 : b.cells[k]? with
            | none => simp [hc0] at hGetX
            | some c0 =>
              simp only [hc0, Option.map_some, Option.some.injEq] at hGetX
              have hPin0 : c0.pin = some ⟨v.endpoint.endpoint, e.incarnation⟩ := by
                rw [← producerView_pin c0, hGetX, hcp]
                cases l; simp at hlj; subst hlj; simp [hChk.1.1]
              exact absurd hPin0 (hCl.1 k c0 hc0)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
          simp [endpointView]
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · dsimp only [setEndpoint]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        have hOld := hCustB x hx
        cases hi : x.identity with
        | none => simp [custodyBacked, hi]
        | some p =>
          rcases p with ⟨id', l', r'⟩
          simp only [custodyBacked, hi, Option.all_some] at hOld ⊢
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hOld ⊢; rw [hEp] at hOld
            rw [List.getElem?_set_self hj]; simpa [e', hRetNil] using hOld
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hOld
      · intro ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          simp
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · intro ref href ep' hep'
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          simp
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- activate on .vacant
    obtain ⟨_, h1, h2⟩ := hLife; split at h1; rotate_left; · simp at h1
    cases h2; simp [hA] at hq
    exact hStep _ hq rfl rfl rfl (fun _ _ _ _ => by simp) rfl rfl (by simp) (by simp)

private theorem acquireSample_valid (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ok : valid b = true) (hCell : b.cells[v.cell]? = some c)
    (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hInc : e.incarnation = v.endpoint.incarnation)
    (hAcq : acquireSample b v c e = some q) (run : propose b v = some q) : valid q = true := by
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hi : v.cell < b.cells.length := (List.getElem?_eq_some_iff.mp hCell).1
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  have hCtrlCell := controls_cell_get _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
  have hCtrlS := hCtrl
  simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCtrlS
  unfold acquireSample at hAcq
  simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at hAcq
  obtain ⟨_, hActG, _, hMemG, hArm⟩ := hAcq
  split at hMemG; rotate_left; · simp at hMemG
  rename_i hOpenM
  cases hA : v.action <;> cases hP : c.phase <;> simp only [hA, hP] at hArm
  all_goals first | contradiction | skip
  · -- pin on .reserved
    simp only [Option.bind_eq_some_iff] at hArm
    obtain ⟨_, _, hEq⟩ := hArm; cases hEq
    have hClear : c.pin = none ∧ c.custody = none ∧ c.identity = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.1, hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    let c' : Owner := { c with phase := .pinned, pin := some v.endpoint }
    have hUsedEq : used (setOwner b v.cell c') = used b :=
      filter_set_same b.cells v.cell c c' charged hCell (by simp [charged, hP, c'] <;> decide)
    have hOwnEq : owners (setOwner b v.cell c') = owners b := by
      simp only [owners, setOwner, filterMap_set_eq b.cells v.cell c c' Owner.custody hCell rfl]
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
      (by rw [hUsedEq]; exact hUsedLe) (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
      rw [hUsedEq, hOwnEq]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · dsimp only [setOwner]
      simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c c' hDebAttr hCell
        (Or.inr (Or.inr ⟨by simp [charged, hP, c'] <;> decide, rfl⟩)), ?_⟩, hEndAttr⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        simp [originMatches, faultBacked, hClear.2.2.1]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    · have hTenEq : (((b.cells.set v.cell c').map producerView).filter charged).map Owner.tenure =
          ((b.cells.map producerView).filter charged).map Owner.tenure := by
        rw [active_tenures_eq, active_tenures_eq]
        exact filter_map_set_same_pred b.cells v.cell c c' charged Owner.tenure hCell
          (by simp [charged, hP, c'] <;> decide) rfl
      dsimp only [setOwner]
      simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨by rw [hTenEq]; exact hCtrlS.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
        beq_iff_eq.mpr hResEq⟩
      · intro x hx
        have hm : x.tenure ∈ ((b.cells.map producerView).filter charged).map Owner.tenure := by
          rw [← hTenEq]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
        exact hyEq ▸ hCtrlS.1.1.2 y hy
      · intro ⟨x, k⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        simp only [List.getElem?_map] at hmem
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst x
          simp [producerView, hClear.2.1, hClear.2.2.1, hClear.2.2.2, hEp, endpointView,
            hInc, hOpenM]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
          exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        have hEp0 := hmem
        have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp0)
        obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j ep' hEp0
        have hWorkEq : ∀ k ps, k ≠ v.cell →
            workerAt ((b.cells.set v.cell c').map producerView) ⟨j, ep'.incarnation⟩ k ps =
            workerAt (b.cells.map producerView) ⟨j, ep'.incarnation⟩ k ps := by
          intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
          rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
        · cases hpr : ep'.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
            have h2 := hOld.2; rw [hpr] at h2
            dsimp only
            rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
              List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
            exact h2
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          have hOld := hNoRep (producerView c)
            (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩))
          have hCh : charged c' = charged c := by simp [charged, hP, c'] <;> decide
          rw [producerView_charged, producerView_tenure, hCh]
          simpa [producerView_charged, producerView_tenure] using hOld
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
      intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        simp [custodyBacked, hClear.2.2.1]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  · -- pop on .pinned
    simp only [Option.bind_eq_some_iff] at hArm
    obtain ⟨_, hPinG, hPop⟩ := hArm
    split at hPinG; rotate_left; · simp at hPinG
    rename_i hPinB
    have hPinEq : c.pin = some v.endpoint := beq_iff_eq.mp hPinB
    have hClear : c.custody = none ∧ c.identity = none ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    cases hFind : e.incoming.find? (fun p => p.2 == c.route) with
    | none =>
      simp only [hFind, Option.some.injEq] at hPop; subst hPop
      have hUsedDec := filter_set_dec b.cells v.cell c { tally := c.tally } charged hCell
        (by simp [charged, hP] <;> decide) (by simp [charged] <;> decide)
      have hOwnEq : owners { setOwner b v.cell { tally := c.tally } with debits := b.debits - 1 } =
          owners b := by
        dsimp only [owners, setOwner]
        rw [filterMap_set_eq b.cells v.cell c _ Owner.custody hCell (by simp [hClear.1])]
      refine valid_of_core b _ v ok run ?_ (by simp [setOwner, hLenC]) hLenE hPart ?_
        (by unfold used at hUsedLe ⊢; dsimp only [setOwner] at ⊢; omega)
        (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
      · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          hOwnEq]
        dsimp only [setOwner]
        refine ⟨⟨?_, hArrSub⟩, hOwnSub⟩
        unfold used at hDebEq ⊢; dsimp only [setOwner] at ⊢; omega
      · dsimp only [setOwner]
        simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        refine ⟨⟨debitsAttributed_setOwner b v.cell c _ hDebAttr hCell (Or.inl (by simp [charged])),
          ?_⟩, hEndAttr⟩
        intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          simp [originMatches, faultBacked]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · have hSubTen : (((b.cells.set v.cell { tally := c.tally }).map producerView).filter charged).map Owner.tenure
            |>.Sublist (((b.cells.map producerView).filter charged).map Owner.tenure) := by
          rw [active_tenures_eq, active_tenures_eq]
          exact filter_map_set_drop b.cells v.cell c _ charged Owner.tenure hCell (by simp [charged])
        dsimp only [setOwner]
        simp only [disciplined, controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨hCtrlS.1.1.1.sublist hSubTen, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hRefNd⟩, hPubComp⟩,
          beq_iff_eq.mpr hResEq⟩
        · intro x hx
          have hm := hSubTen.subset (List.mem_map_of_mem hx)
          obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
          exact hyEq ▸ hCtrlS.1.1.2 y hy
        · intro ⟨x, k⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          simp only [List.getElem?_map] at hmem
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hmem
            simp only [Option.map_some, Option.some.injEq] at hmem; subst x; simp [producerView]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
            exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        · intro ⟨ep', j⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          have hEp0 := hmem
          have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp0)
          obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j ep' hEp0
          have hWorkEq : ∀ k ps, k ≠ v.cell →
              workerAt ((b.cells.set v.cell { tally := c.tally }).map producerView) ⟨j, ep'.incarnation⟩ k ps =
              workerAt (b.cells.map producerView) ⟨j, ep'.incarnation⟩ k ps := by
            intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
          simp only at hOld ⊢
          refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
          · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
            rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
          · cases hpr : ep'.producer with
            | free => rfl
            | arbitrating k =>
              have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
              dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
            | granted k =>
              have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
              have h2 := hOld.2; rw [hpr] at h2
              dsimp only
              rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
                List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
              exact h2
        · intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk; simp [producerView, charged]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
      · dsimp only [setOwner]
        simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, hEndClean⟩, hRefPop⟩
        intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk; simp [custodyBacked]
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
    | some p =>
      simp only [hFind, Option.bind_eq_some_iff, Option.some.injEq] at hPop
      obtain ⟨_, hCfgG, hEq⟩ := hPop
      split at hCfgG; rotate_left; · simp at hCfgG
      rename_i hCfgB; subst hEq
      have hpMem : p ∈ e.incoming := List.mem_of_find?_eq_some hFind
      have hpRt : p.2 = c.route := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hCfgB).2
      let c' : Owner := { c with
        phase := .live, custody := some p.1,
        identity := some (p.1, v.endpoint, p.2) }
      let e' : Endpoint := { e with incoming := e.incoming.erase p }
      have hUsedEq : used (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e') = used b :=
        filter_set_same b.cells v.cell c c' charged hCell (by simp [charged, hP, c'] <;> decide)
      have hOwnPerm : (owners (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e')).Perm
          (owners b) := by
        simp only [owners, setEndpoint, setOwner]
        have hIns := insert_sample b.cells v.cell p.1 c c' hCell hClear.1 rfl
        have hMapErase : (p.1 :: (e.incoming.erase p).map Prod.fst).Perm (e.incoming.map Prod.fst) :=
          ((List.perm_cons_erase hpMem).map Prod.fst).symm
        have hFlat : ([p.1] ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
            (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
            (b.endpoints.flatMap (fun x => x.incoming.map Prod.fst ++ x.returned)) := by
          refine flatMap_set_drop_prefix b.endpoints v.endpoint.endpoint e e' [p.1] _ hEp ?_
          simp only [e', List.cons_append]
          exact hMapErase.append_right _
        have hStep1 : (b.archived ++ (b.cells.set v.cell c').filterMap Owner.custody ++
            (b.endpoints.set v.endpoint.endpoint e').flatMap
              (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
            (b.archived ++ (p.1 :: b.cells.filterMap Owner.custody) ++
            (b.endpoints.set v.endpoint.endpoint e').flatMap
              (fun x => x.incoming.map Prod.fst ++ x.returned)) :=
          (hIns.append_left _).append_right _
        have hStep2 : (b.archived ++ (p.1 :: b.cells.filterMap Owner.custody) ++
            (b.endpoints.set v.endpoint.endpoint e').flatMap
              (fun x => x.incoming.map Prod.fst ++ x.returned)).Perm
            (b.archived ++ b.cells.filterMap Owner.custody ++
              ([p.1] ++ (b.endpoints.set v.endpoint.endpoint e').flatMap
                (fun x => x.incoming.map Prod.fst ++ x.returned))) := by
          simp only [List.append_assoc, List.singleton_append]
          exact List.perm_middle.symm.append_left _
        exact hStep1.trans (hStep2.trans (hFlat.append_left _))
      have hRQLe : ∀ r, routeQueued (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e') r ≤
          routeQueued b r := by
        intro r; unfold routeQueued
        have hs := sum_map_set b.endpoints v.endpoint.endpoint e e'
          (fun x => queuedCount x.incoming r) hEp
        have hle : queuedCount e'.incoming r ≤ queuedCount e.incoming r :=
          ((List.erase_sublist (l := e.incoming) (a := p)).filter _).length_le
        dsimp only [setEndpoint, setOwner] at hs ⊢
        omega
      have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
        cases hv : v.endpoint; simp [hv] at hInc; simp [hInc]
      refine valid_of_core b _ v ok run ?_ (by simp [setEndpoint, setOwner, hLenC])
        (by simp [setEndpoint, setOwner, hLenE]) hPart ?_
        (by rw [hUsedEq]; exact hUsedLe) (hOwnPerm.nodup_iff.mpr hOwnNd) ?_ ?_
      · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
        rw [hUsedEq]
        exact ⟨⟨hDebEq, fun x hx => hOwnPerm.mem_iff.mpr (hArrSub x hx)⟩,
          fun x hx => hOwnSub x (hOwnPerm.mem_iff.mp hx)⟩
      · dsimp only [setEndpoint, setOwner]
        simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        refine ⟨⟨debitsAttributed_setOwner b v.cell c c' hDebAttr hCell
          (Or.inr (Or.inr ⟨by simp [charged, hP, c'] <;> decide, rfl⟩)), ?_⟩, ?_⟩
        · intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            have hOrig := hEndAttr ((e.incarnation, e.incoming), v.endpoint.endpoint)
              (by rw [List.mem_zipIdx_iff_getElem?]; simp [hEp]) p hpMem
            simp only at hOrig
            refine ⟨?_, by simp [faultBacked]⟩
            simp [originMatches, hOrig.1.2, hLeaseEq, hpRt, hPinEq]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            obtain ⟨hOM, hFB⟩ := hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
            refine ⟨hOM, ?_⟩
            cases hi0 : x.identity with
            | none => simpa [faultBacked, hi0] using hFB
            | some q0 =>
              rcases q0 with ⟨id', l', r'⟩
              simp only [faultBacked, hi0, Option.any_some] at hFB ⊢
              by_cases hlj : l'.endpoint = v.endpoint.endpoint
              · rw [hlj] at hFB ⊢; rw [hEp] at hFB
                rw [List.getElem?_set_self hj]; simpa [e'] using hFB
              · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hFB
        · intro ⟨row, j⟩ hmem
          rw [List.mem_zipIdx_iff_getElem?] at hmem
          simp only [List.getElem?_map] at hmem
          by_cases hkj : j = v.endpoint.endpoint
          · subst j; rw [List.getElem?_set_self hj] at hmem
            simp only [Option.map_some, Option.some.injEq] at hmem; subst row
            intro ⟨id', r'⟩ hin
            have hOld := hEndAttr ((e.incarnation, e.incoming), v.endpoint.endpoint)
              (by rw [List.mem_zipIdx_iff_getElem?]; simp [hEp]) (id', r')
              (List.mem_of_mem_erase hin)
            simp only at hOld ⊢
            exact ⟨hOld.1, queueAllows_mono _ _ _ hOld.2 (hRQLe r')⟩
          · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
            intro ⟨id', r'⟩ hin
            have hOld := hEndAttr (row, j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
              (id', r') hin
            simp only at hOld ⊢
            exact ⟨hOld.1, queueAllows_mono _ _ _ hOld.2 (hRQLe r')⟩
      · have hCtrlEpEq : controls ((b.cells.set v.cell c').map producerView)
            ((b.endpoints.set v.endpoint.endpoint e').map endpointView) b.next =
            controls ((b.cells.set v.cell c').map producerView) (b.endpoints.map endpointView) b.next := by
          refine controls_congr_ep _ _ _ _ (by simp) fun j x y hx hy => ?_
          simp only [List.getElem?_map] at hx hy
          by_cases hkj : j = v.endpoint.endpoint
          · subst j; rw [hEp] at hx; rw [List.getElem?_set_self hj] at hy
            simp at hx hy; subst x; subst y; simp [endpointView, e']
          · rw [List.getElem?_set_ne (Ne.symm hkj)] at hy; rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl, rfl⟩
        have hTenEq : (((b.cells.set v.cell c').map producerView).filter charged).map Owner.tenure =
            ((b.cells.map producerView).filter charged).map Owner.tenure := by
          rw [active_tenures_eq, active_tenures_eq]
          exact filter_map_set_same_pred b.cells v.cell c c' charged Owner.tenure hCell
            (by simp [charged, hP, c'] <;> decide) rfl
        dsimp only [setEndpoint, setOwner]
        simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨?_, ?_⟩, hRefNd⟩, hPubComp⟩, beq_iff_eq.mpr hResEq⟩
        · rw [hCtrlEpEq]
          simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨⟨⟨by rw [hTenEq]; exact hCtrlS.1.1.1, ?_⟩, ?_⟩, ?_⟩
          · intro x hx
            have hm : x.tenure ∈ ((b.cells.map producerView).filter charged).map Owner.tenure := by
              rw [← hTenEq]; exact List.mem_map_of_mem hx
            obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
            exact hyEq ▸ hCtrlS.1.1.2 y hy
          · intro ⟨x, k⟩ hmem
            rw [List.mem_zipIdx_iff_getElem?] at hmem
            simp only [List.getElem?_map] at hmem
            by_cases hki : k = v.cell
            · subst k; rw [List.getElem?_set_self hi] at hmem
              simp only [Option.map_some, Option.some.injEq] at hmem; subst x
              simp [producerView, c', hPinEq, hClear.2.2, hEp, endpointView, hInc, hOpenM]
            · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
              exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
          · intro ⟨ep', j⟩ hmem
            rw [List.mem_zipIdx_iff_getElem?] at hmem
            have hEp0 := hmem
            have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hEp0)
            obtain ⟨hNeReq, hNeArb, hNeGr⟩ := hNoEp' j ep' hEp0
            have hWorkEq : ∀ k ps, k ≠ v.cell →
                workerAt ((b.cells.set v.cell c').map producerView) ⟨j, ep'.incarnation⟩ k ps =
                workerAt (b.cells.map producerView) ⟨j, ep'.incarnation⟩ k ps := by
              intro k ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
            simp only at hOld ⊢
            refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
            · have hne : k ≠ v.cell := fun he => hNeReq (he ▸ hk)
              rw [hWorkEq k _ hne]; exact hOld.1.2 k hk
            · cases hpr : ep'.producer with
              | free => rfl
              | arbitrating k =>
                have hne : k ≠ v.cell := fun he => hNeArb (he ▸ hpr)
                dsimp only; rw [hWorkEq k _ hne]; simpa [hpr] using hOld.2
              | granted k =>
                have hne : k ≠ v.cell := fun he => hNeGr (he ▸ hpr)
                have h2 := hOld.2; rw [hpr] at h2
                dsimp only
                rw [hWorkEq k _ hne, hWorkEq k _ hne, List.getElem?_map,
                  List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
                exact h2
        · intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            have hOld := hNoRep (producerView c)
              (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩))
            have hCh : charged c' = charged c := by simp [charged, hP, c'] <;> decide
            rw [producerView_charged, producerView_tenure, hCh]
            simpa [producerView_charged, producerView_tenure] using hOld
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
      · dsimp only [setEndpoint, setOwner]
        simp only [ledgerClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
        · intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            simp [custodyBacked]
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            have hOld := hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
            cases hi0 : x.identity with
            | none => simp [custodyBacked, hi0]
            | some q0 =>
              rcases q0 with ⟨id', l', r'⟩
              simp only [custodyBacked, hi0, Option.all_some] at hOld ⊢
              by_cases hlj : l'.endpoint = v.endpoint.endpoint
              · rw [hlj] at hOld ⊢; rw [hEp] at hOld
                rw [List.getElem?_set_self hj]; simpa [e'] using hOld
              · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hOld
        · intro ep' hep'; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
          by_cases hkj : k = v.endpoint.endpoint
          · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
            have hOld := hEndClean e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩)
            simp only at hOld ⊢
            exact ⟨by simp [hOpenM], hOld.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
            exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
        · intro ref href ep' hep'; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
          by_cases hkj : k = v.endpoint.endpoint
          · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
            intro y hy
            exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩) y (List.mem_of_mem_erase hy)
          · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
            exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)

private theorem workerStep_valid (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ok : valid b = true) (hCell : b.cells[v.cell]? = some c)
    (hEp : b.endpoints[v.endpoint.endpoint]? = some e)
    (hInc : e.incarnation = v.endpoint.incarnation)
    (hWork : workerStep b v c e = some q) (run : propose b v = some q) : valid q = true := by
  have ok' := ok
  simp only [valid, conserved, routeAttributed, debitsAttributed, disciplined, ledgerClosed,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩, hLenC⟩, hLenE⟩, hPart⟩, _⟩, _⟩, _⟩,
    ⟨⟨hDebAttr, hCellAttr⟩, hEndAttr⟩⟩, hUsedLe⟩, hOwnNd⟩, _⟩,
    ⟨⟨⟨⟨⟨hCtrl, hNoRep⟩, hRefNd⟩, hPubComp⟩, hResEq⟩, _⟩, _,
    ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, hCustB⟩, hEndClean⟩, hRefPop⟩⟩ := ok'
  have hi : v.cell < b.cells.length := (List.getElem?_eq_some_iff.mp hCell).1
  have hj : v.endpoint.endpoint < b.endpoints.length := (List.getElem?_eq_some_iff.mp hEp).1
  have hCtrlCell := controls_cell_get _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
  have hCtrlEp := controls_ep_get _ _ _ v.endpoint.endpoint (endpointView e) hCtrl (by simp [hEp])
  have hCtrlS := hCtrl
  simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCtrlS
  unfold workerStep at hWork
  simp only [Bind.bind, Option.bind_eq_some_iff, guard, pure] at hWork
  obtain ⟨_, hGuard, hArm⟩ := hWork
  split at hGuard; rotate_left; · simp at hGuard
  rename_i hGB
  have hPinEq : c.pin = some v.endpoint := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hGB; exact hGB.2
  have hOpenM : (e.membership == .active || e.membership == .retiredOpen) = true := by
    have hChk := hCtrlCell.2.2.2.2
    rw [producerView_pin, hPinEq] at hChk
    simp only [Option.all_some, List.getElem?_map, hEp, Option.map_some, Option.any_some,
      endpointView, Bool.and_eq_true] at hChk
    exact hChk.1.2
  have hLeaseEq : (⟨v.endpoint.endpoint, e.incarnation⟩ : Lease) = v.endpoint := by
    cases hv : v.endpoint; simp [hv] at hInc; simp [hInc]
  have hWrap : ∀ (c' : Owner) (e' : Endpoint),
      q = setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e' →
      c'.tenure = c.tenure → c'.custody = c.custody → c'.identity = c.identity →
      c'.route = c.route → charged c' = charged c →
      (c'.pin = c.pin ∨ c'.pin = none) →
      e'.incarnation = e.incarnation → e'.membership = e.membership →
      e'.incoming = e.incoming → e'.returned = e.returned →
      controls ((b.cells.set v.cell c').map producerView)
        ((b.endpoints.set v.endpoint.endpoint e').map endpointView) b.next = true →
      valid q = true := by
    intro c' e' hq' hTen hCus hId hRt hCh hPinOr hInc' hMem' hIn' hRet' hCtrl'
    subst hq'
    have hUsedEq : used (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e') = used b :=
      filter_set_same b.cells v.cell c c' charged hCell hCh
    have hOwnEq : owners (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e') = owners b := by
      dsimp only [owners, setEndpoint, setOwner]
      rw [filterMap_set_eq b.cells v.cell c c' Owner.custody hCell hCus,
        flatMap_set_eq b.endpoints v.endpoint.endpoint e e'
          (fun x => x.incoming.map Prod.fst ++ x.returned) hEp (by rw [hIn', hRet'])]
    have hInMapEq : (b.endpoints.set v.endpoint.endpoint e').map (fun x => (x.incarnation, x.incoming)) =
        b.endpoints.map (fun x => (x.incarnation, x.incoming)) :=
      map_replace (fun x => (x.incarnation, x.incoming)) b.endpoints v.endpoint.endpoint e e' hEp
        (by rw [hInc', hIn'])
    have hRQEq : ∀ r, routeQueued (setEndpoint (setOwner b v.cell c') v.endpoint.endpoint e') r =
        routeQueued b r := by
      intro r; unfold routeQueued
      exact congrArg List.sum (map_replace (fun x => queuedCount x.incoming r)
        b.endpoints v.endpoint.endpoint e e' hEp (by rw [hIn']))
    refine valid_of_core b _ v ok run ?_ (by simp [setEndpoint, setOwner, hLenC])
      (by simp [setEndpoint, setOwner, hLenE]) hPart ?_
      (by rw [hUsedEq]; exact hUsedLe) (by rw [hOwnEq]; exact hOwnNd) ?_ ?_
    · simp only [conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
        hUsedEq, hOwnEq]
      dsimp only [setEndpoint, setOwner]
      exact ⟨⟨hDebEq, hArrSub⟩, hOwnSub⟩
    · simp only [routeAttributed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨debitsAttributed_setOwner b v.cell c c' hDebAttr hCell (Or.inr (Or.inr ⟨hCh, hRt⟩)),
        ?_⟩, ?_⟩
      · intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        simp only [setEndpoint, setOwner] at hk
        by_cases hki : k = v.cell
        · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
          have hOld := hCellAttr c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
          have hOldCust := hCustB c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
          refine ⟨?_, ?_⟩
          · cases hpi : c.identity with
            | none => simp [originMatches, hId, hpi]
            | some p =>
              rcases hPinOr with hps | hpn
              · have h1 := hOld.1
                simp only [originMatches, hpi, Option.all_some] at h1
                simpa [originMatches, setEndpoint, setOwner, hId, hpi, hRt, hps, hCus] using h1
              · have h1 := hOld.1
                simp only [originMatches, hpi, Option.all_some, Bool.and_eq_true] at h1
                simp only [originMatches, setEndpoint, setOwner, hId, hpi, hRt, hpn, hCus,
                  Option.all_some, Option.all_none, Bool.and_true, Bool.and_eq_true]
                exact ⟨⟨h1.1.1.1, h1.1.1.2⟩, h1.2⟩
          · simp only [faultBacked, Bool.or_eq_true]
            by_cases hF : c'.phase = .fault
            · simp only [custodyBacked, Bool.or_eq_true] at hOldCust
              rcases hOldCust with hCS | hIdB
              · exact Or.inl (Or.inr (hCus.symm ▸ hCS))
              · right
                have hIdSome : c.identity.isSome = true := by
                  have hNotPin : c.phase ≠ .pinned := by
                    intro hp; simp [hp] at hArm
                  have hPvNotPin : (producerView c).phase ≠ .pinned := by
                    cases hc : c.phase <;> simp [producerView, hc] at hNotPin ⊢
                    split <;> simp [hc]
                  rw [← producerView_identity c]
                  have := hCtrlCell.2.2.2.1
                  cases hcp : (producerView c).phase <;> simp [hcp] at this ⊢
                  all_goals first
                    | exact this
                    | exact absurd hcp hPvNotPin
                    | (have hPin' : (producerView c).pin = some v.endpoint := by
                         rw [producerView_pin]; exact hPinEq
                       have hp0 := hCtrlCell.1; rw [hPin'] at hp0; simp [hcp] at hp0)
                cases hi0 : c.identity with
                | none => simp [hi0] at hIdSome
                | some p =>
                  rcases p with ⟨id', l', r'⟩
                  simp only [hi0, Option.all_some] at hIdB
                  simp only [hId, hi0, Option.any_some, setEndpoint, setOwner]
                  by_cases hlj : l'.endpoint = v.endpoint.endpoint
                  · rw [hlj] at hIdB ⊢; rw [hEp] at hIdB
                    rw [List.getElem?_set_self hj]; simpa [hRet'] using hIdB
                  · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hIdB
            · exact Or.inl (Or.inl (bne_iff_ne.mpr hF))
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
          obtain ⟨hOM, hFB⟩ := hCellAttr x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
          refine ⟨hOM, ?_⟩
          cases hi0 : x.identity with
          | none => simpa [faultBacked, hi0] using hFB
          | some p =>
            rcases p with ⟨id', l', r'⟩
            simp only [faultBacked, hi0, Option.any_some, setEndpoint, setOwner] at hFB ⊢
            by_cases hlj : l'.endpoint = v.endpoint.endpoint
            · rw [hlj] at hFB ⊢; rw [hEp] at hFB
              rw [List.getElem?_set_self hj]; simpa [hRet'] using hFB
            · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hFB
      · intro ⟨row, j⟩ hmem ⟨id', r'⟩ hin
        rw [hRQEq r']
        dsimp only [setEndpoint, setOwner] at hmem ⊢
        rw [hInMapEq] at hmem
        exact hEndAttr (row, j) hmem (id', r') hin
    · dsimp only [setEndpoint, setOwner]
      simp only [disciplined, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨⟨⟨hCtrl', ?_⟩, hRefNd⟩, hPubComp⟩, hResEq⟩
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
        have hOld := hNoRep (producerView c)
          (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hCell⟩))
        simpa [producerView_charged, producerView_tenure, hCh, hTen] using hOld
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hNoRep (producerView y) (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨_, hk⟩))
    · dsimp only [setEndpoint, setOwner]
      simp only [ledgerClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨hArrLt, hOrigLt⟩, hRepLt⟩, hRefLt⟩, ?_⟩, ?_⟩, ?_⟩
      · intro x hx; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        have hOld : custodyBacked b (if k = v.cell then c else x) = true := by
          by_cases hki : k = v.cell
          · simp only [hki, ↓reduceIte]; exact hCustB c (List.mem_iff_getElem?.mpr ⟨_, hCell⟩)
          · simp only [hki, ↓reduceIte]
            rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hCustB x (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
        have hSameField : x.custody = (if k = v.cell then c else x).custody ∧
            x.identity = (if k = v.cell then c else x).identity := by
          by_cases hki : k = v.cell
          · subst k; rw [List.getElem?_set_self hi] at hk; cases hk
            simp [hCus, hId]
          · simp [hki]
        cases hi0 : x.identity with
        | none => simp [custodyBacked, hi0]
        | some p =>
          rcases p with ⟨id', l', r'⟩
          have hOldId : (if k = v.cell then c else x).identity = some (id', l', r') :=
            hSameField.2.symm.trans hi0
          simp only [custodyBacked, hOldId, Option.all_some] at hOld
          simp only [custodyBacked, hi0, Option.all_some, hSameField.1]
          by_cases hlj : l'.endpoint = v.endpoint.endpoint
          · rw [hlj] at hOld ⊢; rw [hEp] at hOld
            rw [List.getElem?_set_self hj]; simpa [hRet'] using hOld
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hOld
      · intro ep' hep'; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          have hOld := hEndClean e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩)
          simpa [hMem', hIn', hRet'] using hOld
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hEndClean ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
      · intro ref href ep' hep'; obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hep'
        by_cases hkj : k = v.endpoint.endpoint
        · subst k; rw [List.getElem?_set_self hj] at hk; cases hk
          intro y hy; rw [hIn'] at hy
          exact hRefPop ref href e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩) y hy
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
          exact hRefPop ref href ep' (List.mem_iff_getElem?.mpr ⟨_, hk⟩)
  have hSameTen : ∀ (c' : Owner), c'.tenure = c.tenure → charged c' = charged c →
      (((b.cells.set v.cell c').map producerView).filter charged).map Owner.tenure =
        ((b.cells.map producerView).filter charged).map Owner.tenure := by
    intro c' hTen hCh
    rw [active_tenures_eq, active_tenures_eq]
    exact filter_map_set_same_pred b.cells v.cell c c' charged Owner.tenure hCell hCh hTen
  have hActiveLt : ∀ (c' : Owner), c'.tenure = c.tenure → charged c' = charged c →
      ∀ x ∈ ((b.cells.set v.cell c').map producerView).filter charged, x.tenure < b.next := by
    intro c' hTen hCh x hx
    have hm : x.tenure ∈ ((b.cells.map producerView).filter charged).map Owner.tenure := by
      rw [← hSameTen c' hTen hCh]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hm
    exact hyEq ▸ hCtrlS.1.1.2 y hy
  have hSetEpSelf : b.endpoints.set v.endpoint.endpoint e = b.endpoints :=
    list_set_getElem?_eq b.endpoints v.endpoint.endpoint e hEp
  cases hA : v.action <;> cases hP : c.phase <;>
    simp only [hA, hP, Option.bind_eq_some_iff] at hArm
  all_goals first | contradiction | skip
  · -- request on .claimed
    cases hArm
    let c' : Owner := { c with phase := .requested }
    let e' : Endpoint := { e with requests := v.cell :: e.requests }
    have hProps : c.custody.isSome = true ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    obtain ⟨hNotInReq, hNotArb, hNotGr⟩ := hNoEp' v.endpoint.endpoint (endpointView e) (by simp [hEp])
    refine hWrap c' e' rfl rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        have hjMap : v.endpoint.endpoint < (b.endpoints.map endpointView).length := by simp [hj]
        simp [producerView, c', hPinEq, hProps.1, hProps.2.1, hProps.2.2,
          List.getElem?_set_self hjMap, endpointView, e', hInc, hOpenM]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        have hOld := hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases hp0 : x.phase <;> simp only [hp0] at hChk ⊢
            all_goals first | exact hChk.2 | (simp only [List.contains_iff_mem, List.mem_cons] at hChk ⊢; exact Or.inr hChk.2)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
        simp only [endpointView, e',
          List.nodup_cons, List.mem_cons]
        refine ⟨⟨⟨hNotInReq, hCtrlEp.1⟩, fun k hk => ?_⟩, ?_⟩
        · rcases hk with rfl | hOld
          · rw [workerAt, List.getElem?_map, List.getElem?_set_self hi]
            simp [producerView, c', hPinEq, hLeaseEq]
          · have hne : k ≠ v.cell := fun he => hNotInReq (he ▸ hOld)
            rw [hWorkEq k _ _ hne]; exact hCtrlEp.2.1 k hOld
        · cases hpr : e.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNotArb (by simp [endpointView, hpr, he])
            dsimp only; rw [hWorkEq k _ _ hne]; simpa [endpointView, hpr] using hCtrlEp.2.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNotGr (by simp [endpointView, hpr, he])
            simp only [hWorkEq k _ _ hne, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne)]
            simpa [endpointView, hpr] using hCtrlEp.2.2
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        obtain ⟨hNeR, hNeA, hNeG⟩ := hNoEp' j ep' (by rw [List.getElem?_map]; exact hmem)
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeR (he ▸ hk)
          rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
        · cases hpr : ep'.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeA (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeG (he ▸ hpr)
            simp only [hWorkEq k _ _ hne, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne)]
            simpa [hpr] using hOld.2
  · -- arbitrate on .requested
    obtain ⟨_, hFreeG, hEq⟩ := hArm
    split at hFreeG; rotate_left; · simp at hFreeG
    rename_i hFreeB; cases hEq
    have hFree : e.producer = .free := beq_iff_eq.mp hFreeB
    let e' : Endpoint := { e with producer := .arbitrating v.cell }
    refine hWrap c e' rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl rfl rfl ?_
    rw [list_set_getElem?_eq b.cells v.cell c hCell]
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      have hOld := hCtrlS.1.2 (x, k) hmem
      simp only at hOld ⊢
      refine ⟨hOld.1, ?_⟩
      cases hcp : x.pin with
      | none => rfl
      | some l =>
        have hChk := hOld.2; rw [hcp] at hChk
        simp only [Option.all_some, List.getElem?_map] at hChk ⊢
        by_cases hlj : l.endpoint = v.endpoint.endpoint
        · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
          simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
          refine ⟨hChk.1, ?_⟩
          cases hp0 : x.phase <;> simp [hp0, hFree] at hChk ⊢
          all_goals first | exact hChk.2 | (by_cases hf : x.faults = [.uncertain] <;> simp [hf] at hChk ⊢; exact hChk.2)
        · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
        simp only [endpointView, e']
        refine ⟨⟨hCtrlEp.1, hCtrlEp.2.1⟩, ?_⟩
        simp [workerAt, hCell, producerView, hP, hPinEq, hLeaseEq]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
  · -- grant on .requested
    obtain ⟨_, hArbG, hW⟩ := hArm
    split at hArbG; rotate_left; · simp at hArbG
    rename_i hArbB
    have hArb : e.producer = .arbitrating v.cell := beq_iff_eq.mp hArbB
    cases hWin : winner b.capacity e with
    | none =>
      simp only [hWin, Option.some.injEq] at hW; subst hW
      let e' : Endpoint := { e with producer := .free }
      refine hWrap c e' rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl rfl rfl ?_
      rw [list_set_getElem?_eq b.cells v.cell c hCell]
      simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩
      · intro ⟨x, k⟩ hmem
        have hOld := hCtrlS.1.2 (x, k) hmem
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases hp0 : x.phase <;> simp [hp0, hArb] at hChk ⊢
            all_goals first | exact hChk.2 | (by_cases hf : x.faults = [.uncertain] <;> simp [hf] at hChk ⊢; exact hChk.2)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
          simp only [endpointView, e']
          exact ⟨⟨hCtrlEp.1, hCtrlEp.2.1⟩, trivial⟩
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    | some d =>
      simp only [hWin, Option.some.injEq] at hW; subst hW
      have hdMem : d ∈ e.requests := grant_requested b.capacity e d hWin
      have hdWork := hCtrlEp.2.1 d hdMem
      let e' : Endpoint := { e with producer := .granted d, cursor := (d + 1) % b.capacity }
      refine hWrap c e' rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl rfl rfl ?_
      rw [list_set_getElem?_eq b.cells v.cell c hCell]
      simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hCtrlS.1.1.1, hCtrlS.1.1.2⟩, ?_⟩, ?_⟩
      · intro ⟨x, k⟩ hmem
        have hOld := hCtrlS.1.2 (x, k) hmem
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases hp0 : x.phase <;> simp [hp0, hArb] at hChk ⊢
            · exact hChk.2
            · by_cases hf : x.faults = [.uncertain]
              · simp [hf] at hChk
              · simp only [hf, ↓reduceIte] at hChk ⊢
                have hNeD : d ≠ k := by
                  intro heq; subst heq
                  have hGetX : (b.cells.map producerView)[d]? = some x :=
                    (List.mem_zipIdx_iff_getElem?.mp hmem)
                  simp [workerAt, hGetX, hp0] at hdWork
                exact ⟨hChk.2.2, hNeD⟩
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
      · intro ⟨ep', j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
        by_cases hkj : j = v.endpoint.endpoint
        · subst j; rw [List.getElem?_set_self hj] at hmem
          simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
          simp only [endpointView, e', Bool.and_eq_true,
            Bool.or_eq_true]
          refine ⟨⟨hCtrlEp.1, hCtrlEp.2.1⟩, Or.inl ?_⟩
          simp only [workerAt] at hdWork ⊢
          cases hgd : (b.cells.map producerView)[d]? with
          | none => simp [hgd] at hdWork
          | some cd =>
            simp only [hgd, Option.any_some, Bool.and_eq_true, List.contains_iff_mem,
              List.mem_cons, List.not_mem_nil, or_false] at hdWork ⊢
            exact ⟨hdWork.1, Or.inl hdWork.2⟩
        · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
          exact hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
  · -- acquire on .requested
    obtain ⟨_, hGrG, hEq⟩ := hArm
    split at hGrG; rotate_left; · simp at hGrG
    rename_i hGrB; cases hEq
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hGrB
    obtain ⟨hGr, hInReq⟩ := hGrB
    have hProps : c.custody.isSome = true ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    let c' : Owner := { c with phase := .producing }
    let e' : Endpoint := { e with requests := e.requests.erase v.cell }
    have hpv' : producerView c' = { c' with phase := .committed, custody := none } := by
      simp [producerView, c', hProps.1]
    have hNotOtherEp : ∀ j ep', (b.endpoints.map endpointView)[j]? = some ep' →
        j ≠ v.endpoint.endpoint →
        v.cell ∉ ep'.requests ∧ ep'.producer ≠ .arbitrating v.cell ∧ ep'.producer ≠ .granted v.cell := by
      intro j ep' hGet hne
      have hEpC := controls_ep_get _ _ _ j ep' hCtrl hGet
      have hNoPinO : (producerView c).pin ≠ some ⟨j, ep'.incarnation⟩ := by
        rw [producerView_pin, hPinEq]
        intro heq; exact hne (congrArg Lease.endpoint (Option.some.inj heq)).symm
      refine ⟨fun hm => ?_, fun heq => ?_, fun heq => ?_⟩
      · have hw := hEpC.2.1 v.cell hm
        simp [workerAt, hCell, hNoPinO] at hw
      · rw [heq] at hEpC; simp [workerAt, hCell, hNoPinO] at hEpC
      · rw [heq] at hEpC; simp [workerAt, hCell, hNoPinO] at hEpC
    refine hWrap c' e' rfl rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        rw [hpv']
        simp only [c', hPinEq, hProps.2.1, hProps.2.2, Option.all_some, List.getElem?_map,
          List.getElem?_set_self hj, Option.map_some, Option.any_some, endpointView, e',
          hInc, hOpenM, hGr]
        simp
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        have hOld := hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases hp0 : x.phase <;> simp [hp0] at hChk ⊢
            · exact (List.mem_erase_of_ne hki).mpr hChk.2
            · exact hChk.2
            · exact hChk.2
            · exact hChk.2
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
        simp only [endpointView, e']
        refine ⟨⟨hCtrlEp.1.erase v.cell, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := by
            intro heq; subst heq
            exact (List.Nodup.not_mem_erase hCtrlEp.1) hk
          rw [hWorkEq k _ _ hne]
          exact hCtrlEp.2.1 k (List.mem_of_mem_erase hk)
        · simp only [hGr, workerAt]
          rw [List.getElem?_map, List.getElem?_set_self hi, Option.map_some, hpv']
          simp [c', hPinEq, hLeaseEq]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        obtain ⟨hNeR, hNeA, hNeG⟩ := hNotOtherEp j ep' (by rw [List.getElem?_map]; exact hmem) hkj
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := fun he => hNeR (he ▸ hk)
          rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
        · cases hpr : ep'.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := fun he => hNeA (he ▸ hpr)
            dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := fun he => hNeG (he ▸ hpr)
            simp only [hWorkEq k _ _ hne, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne)]
            simpa [hpr] using hOld.2
  · -- commit on .producing
    obtain ⟨_, _, _, _, hS⟩ := hArm
    cases hSam : c.custody with
    | none => simp [hSam] at hS
    | some id =>
      simp only [hSam, Option.some.injEq] at hS; subst hS
      exact commit_valid b v.cell id v.endpoint c e ok hCell hEp hInc hP hPinEq hSam
  · -- finish on .committed
    cases hArm
    let c' : Owner := { c with phase := .finished }
    have hProps : c.custody = none ∧ c.identity.isSome = true ∧ c.faults = [] ∧
        e.producer = .granted v.cell := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp only [hP, hPinEq, Option.all_some, List.getElem?_map, hEp, Option.map_some,
        Option.any_some, endpointView, Bool.and_eq_true, beq_iff_eq] at hCtrlCell
      exact ⟨by simpa using hCtrlCell.2.1, hCtrlCell.2.2.2.1, by simpa using hCtrlCell.2.2.1,
        hCtrlCell.2.2.2.2.2⟩
    refine hWrap c' e rfl rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    rw [hSetEpSelf]
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        simp [producerView, c', hPinEq, hProps.1, hProps.2.1, hProps.2.2.1,
          hEp, endpointView, hInc, hOpenM, hProps.2.2.2]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      simp only at hOld ⊢
      refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
      · have hne : k ≠ v.cell := by
          intro heq; subst heq
          have hw := hOld.1.2 v.cell hk
          simp [workerAt, hCell, producerView, hP] at hw
        rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
      · cases hpr : ep'.producer with
        | free => rfl
        | arbitrating k =>
          have hne : k ≠ v.cell := by
            intro heq; subst heq
            simpa [hpr, workerAt, hCell, producerView, hP] using hOld.2
          dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
        | granted k =>
          by_cases hki : k = v.cell
          · subst k
            have h2 := hOld.2
            simp only [hpr, workerAt, List.getElem?_map, hCell, Option.map_some, Option.any_some,
              producerView, hP,
              Bool.or_eq_true, Bool.and_eq_true] at h2
            simp only [workerAt, List.getElem?_map, List.getElem?_set_self hi, Option.map_some,
              Option.any_some, producerView, c',
              Bool.or_eq_true, Bool.and_eq_true]
            rcases h2 with ⟨hp1, _⟩ | ⟨⟨_, hf⟩, _⟩
            · exact Or.inl ⟨hp1, by simp⟩
            · simp [hP] at hf
          · simp only [hWorkEq k _ _ hki]
            rw [List.getElem?_map, List.getElem?_set_ne (Ne.symm hki), ← List.getElem?_map]
            simpa [hpr] using hOld.2
  · -- release on .finished
    obtain ⟨_, hGrG, hEq⟩ := hArm
    split at hGrG; rotate_left; · simp at hGrG
    rename_i hGrB; cases hEq
    have hGr : e.producer = .granted v.cell := beq_iff_eq.mp hGrB
    have hProps : c.custody = none ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    let c' : Owner := { c with phase := .released }
    let e' : Endpoint := { e with producer := .free }
    refine hWrap c' e' rfl rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        have hjMap : v.endpoint.endpoint < (b.endpoints.map endpointView).length := by simp [hj]
        simp [producerView, c', hPinEq, hProps.1, hProps.2.1, hProps.2.2,
          List.getElem?_set_self hjMap, endpointView, e', hInc, hOpenM]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        have hOld := hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases hp0 : x.phase <;> simp [hp0, hGr] at hChk ⊢
            all_goals first
              | exact hChk.2
              | exact absurd hChk.2.symm hki
              | (by_cases hf : x.faults = [.uncertain] <;> simp [hf] at hChk ⊢
                 · exact absurd hChk.2.symm hki
                 · exact hChk.2.1)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
        simp only [endpointView, e']
        refine ⟨⟨hCtrlEp.1, fun k hk => ?_⟩, trivial⟩
        have hne : k ≠ v.cell := by
          intro heq; subst heq
          have hw := hCtrlEp.2.1 v.cell hk
          simp [workerAt, hCell, producerView, hP] at hw
        rw [hWorkEq k _ _ hne]; exact hCtrlEp.2.1 k hk
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        have hNoPinO : (producerView c).pin ≠ some ⟨j, ep'.incarnation⟩ := by
          rw [producerView_pin, hPinEq]
          intro heq; exact hkj (congrArg Lease.endpoint (Option.some.inj heq)).symm
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := by
            intro heq; subst heq
            have hw := hOld.1.2 v.cell hk
            simp [workerAt, hCell, hNoPinO] at hw
          rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
        · cases hpr : ep'.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := by
              intro heq; subst heq
              simpa [hpr, workerAt, hCell, hNoPinO] using hOld.2
            dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := by
              intro heq; subst heq
              simpa [hpr, workerAt, hCell, hNoPinO] using hOld.2
            simp only [hWorkEq k _ _ hne, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne)]
            simpa [hpr] using hOld.2
  · -- disarm on .released
    cases hArm
    let c' : Owner := { c with phase := .inert }
    have hProps : c.custody = none ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine hWrap c' e (by unfold setEndpoint; dsimp only [setOwner]; rw [hSetEpSelf]) rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide)
      (Or.inl rfl) rfl rfl rfl rfl ?_
    rw [hSetEpSelf]
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        simp [producerView, c', hPinEq, hProps.1, hProps.2.1, hProps.2.2,
          hEp, endpointView, hInc, hOpenM]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      obtain ⟨hNeR, hNeA, hNeG⟩ := hNoEp' j ep' hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      simp only at hOld ⊢
      refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
      · have hne : k ≠ v.cell := fun he => hNeR (he ▸ hk)
        rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
      · cases hpr : ep'.producer with
        | free => rfl
        | arbitrating k =>
          have hne : k ≠ v.cell := fun he => hNeA (he ▸ hpr)
          dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
        | granted k =>
          have hne : k ≠ v.cell := fun he => hNeG (he ▸ hpr)
          simp only [hWorkEq k _ _ hne]
          rw [List.getElem?_map, List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
          simpa [hpr] using hOld.2
  · -- decrement on .inert
    cases hArm
    let c' : Owner := { c with phase := .decremented, pin := none }
    have hProps : c.custody = none ∧ c.identity.isSome = true ∧ c.faults = [] := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell
      exact ⟨hCtrlCell.2.1, hCtrlCell.2.2.2.1, hCtrlCell.2.2.1⟩
    have hNoEp' := controls_cell_not_in_ep _ _ _ v.cell (producerView c) hCtrl (by simp [hCell])
      (by rw [producerView_phase_of_ne c (by simp [hP])]; simp [hP])
    refine hWrap c' e (by unfold setEndpoint; dsimp only [setOwner]; rw [hSetEpSelf]) rfl rfl rfl rfl (by simp [charged, hP, c'] <;> decide)
      (Or.inr rfl) rfl rfl rfl rfl ?_
    rw [hSetEpSelf]
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c'] <;> decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c'] <;> decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        simp [producerView, c', hProps.1, hProps.2.1, hProps.2.2]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      obtain ⟨hNeR, hNeA, hNeG⟩ := hNoEp' j ep' hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      simp only at hOld ⊢
      refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
      · have hne : k ≠ v.cell := fun he => hNeR (he ▸ hk)
        rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
      · cases hpr : ep'.producer with
        | free => rfl
        | arbitrating k =>
          have hne : k ≠ v.cell := fun he => hNeA (he ▸ hpr)
          dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
        | granted k =>
          have hne : k ≠ v.cell := fun he => hNeG (he ▸ hpr)
          simp only [hWorkEq k _ _ hne]
          rw [List.getElem?_map, List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map]
          simpa [hpr] using hOld.2
  · -- fault on .producing
    rename_i why
    obtain ⟨_, hFG, hEq⟩ := hArm
    split at hFG; rotate_left; · simp at hFG
    rename_i hFB; cases hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hFB
    have hGr : e.producer = .granted v.cell := hFB.1
    have hCustSome : c.custody.isSome = true := by
      cases hcs : c.custody.isSome with
      | true => rfl
      | false =>
        have hpv : producerView c = c := by simp [producerView, hcs]
        rw [hpv] at hCtrlCell
        have hChk := hCtrlCell.2.2.2.2
        rw [hPinEq] at hChk
        simp [hP] at hChk
    have hIdSome : c.identity.isSome = true := by
      have hpv : producerView c = { c with phase := .committed, custody := none } := by
        simp [producerView, hP, hCustSome]
      rw [hpv] at hCtrlCell
      simpa using hCtrlCell.2.2.2.1
    let c' : Owner := { c with phase := .fault, faults := [why] }
    let e' : Endpoint := { e with
      producer := if why == .uncommittedQuiescent then Producer.free else e.producer }
    refine hWrap c' e' rfl rfl rfl rfl rfl (by simp [charged, hP, c']; decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c']; decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c']; decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        have hjMap : v.endpoint.endpoint < (b.endpoints.map endpointView).length := by simp [hj]
        cases why <;>
          simp [producerView, c', e', hCustSome, hIdSome, hPinEq,
            List.getElem?_set_self hjMap, endpointView, hInc, hOpenM, hGr]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        have hOld := hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        simp only at hOld ⊢
        refine ⟨hOld.1, ?_⟩
        cases hcp : x.pin with
        | none => rfl
        | some l =>
          have hChk := hOld.2; rw [hcp] at hChk
          simp only [Option.all_some, List.getElem?_map] at hChk ⊢
          by_cases hlj : l.endpoint = v.endpoint.endpoint
          · rw [hlj] at hChk ⊢; rw [hEp] at hChk; rw [List.getElem?_set_self hj]
            simp only [Option.map_some, Option.any_some, endpointView, e', Bool.and_eq_true] at hChk ⊢
            refine ⟨hChk.1, ?_⟩
            cases why <;> cases hp0 : x.phase <;>
              simp [hp0, hGr] at hChk ⊢
            all_goals first
              | exact hChk.2
              | exact absurd hChk.2.symm hki
              | (by_cases hf : x.faults = [.uncertain] <;> simp [hf] at hChk ⊢
                 · exact absurd hChk.2.symm hki
                 · exact hChk.2.1)
              | (by_cases hf : x.faults = [.uncertain] <;> simp [hf] at hChk ⊢
                 · exact absurd hChk.2.symm hki
                 · exact hChk.2)
          · rw [List.getElem?_set_ne (Ne.symm hlj)]; exact hChk
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      have hPvC : producerView c = { c with phase := .committed, custody := none } := by
        simp [producerView, hP, hCustSome]
      by_cases hkj : j = v.endpoint.endpoint
      · subst j; rw [List.getElem?_set_self hj] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst ep'
        simp only [endpointView, e']
        refine ⟨⟨hCtrlEp.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := by
            intro heq; subst heq
            have hw := hCtrlEp.2.1 v.cell hk
            simp [workerAt, hCell, hPvC] at hw
          rw [hWorkEq k _ _ hne]; exact hCtrlEp.2.1 k hk
        · cases why with
          | uncommittedQuiescent => rfl
          | uncertain =>
            simp only [hGr, workerAt, beq_iff_eq, reduceCtorEq, ↓reduceIte]
            rw [List.getElem?_map, List.getElem?_set_self hi]
            simp [producerView, c', hPinEq, hLeaseEq]
      · rw [List.getElem?_set_ne (Ne.symm hkj)] at hmem
        have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
        have hNoPinO : (producerView c).pin ≠ some ⟨j, ep'.incarnation⟩ := by
          rw [producerView_pin, hPinEq]
          intro heq; exact hkj (congrArg Lease.endpoint (Option.some.inj heq)).symm
        simp only at hOld ⊢
        refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
        · have hne : k ≠ v.cell := by
            intro heq; subst heq
            have hw := hOld.1.2 v.cell hk
            simp [workerAt, hCell, hNoPinO] at hw
          rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
        · cases hpr : ep'.producer with
          | free => rfl
          | arbitrating k =>
            have hne : k ≠ v.cell := by
              intro heq; subst heq
              simpa [hpr, workerAt, hCell, hNoPinO] using hOld.2
            dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
          | granted k =>
            have hne : k ≠ v.cell := by
              intro heq; subst heq
              simpa [hpr, workerAt, hCell, hNoPinO] using hOld.2
            simp only [hWorkEq k _ _ hne, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne)]
            simpa [hpr] using hOld.2
  · -- fault on .committed
    rename_i why
    obtain ⟨_, hFG, hEq⟩ := hArm
    split at hFG; rotate_left; · simp at hFG
    rename_i hFB; cases hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hFB
    obtain ⟨⟨hGr, _⟩, rfl⟩ := hFB
    have hProps : c.identity.isSome = true := by
      rw [producerView_phase_of_ne c (by simp [hP])] at hCtrlCell
      simp [hP] at hCtrlCell; exact hCtrlCell.2.2.2.1
    let c' : Owner := { c with phase := .fault, faults := [.uncertain] }
    refine hWrap c' e rfl rfl rfl rfl rfl (by simp [charged, hP, c']; decide) (Or.inl rfl)
      rfl rfl rfl rfl ?_
    rw [hSetEpSelf]
    simp only [controls, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hSameTen c' rfl (by simp [charged, hP, c']; decide)]; exact hCtrlS.1.1.1,
      hActiveLt c' rfl (by simp [charged, hP, c']; decide)⟩, ?_⟩, ?_⟩
    · intro ⟨x, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simp only [List.getElem?_map] at hmem
      by_cases hki : k = v.cell
      · subst k; rw [List.getElem?_set_self hi] at hmem
        simp only [Option.map_some, Option.some.injEq] at hmem; subst x
        simp [producerView, c', hPinEq, hProps, hEp, endpointView, hInc, hOpenM, hGr]
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hmem
        exact hCtrlS.1.2 (x, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
    · intro ⟨ep', j⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have hOld := hCtrlS.2 (ep', j) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hmem])
      have hWorkEq : ∀ k l ps, k ≠ v.cell →
          workerAt ((b.cells.set v.cell c').map producerView) l k ps =
          workerAt (b.cells.map producerView) l k ps := by
        intro k l ps hne; simp [workerAt, List.getElem?_set_ne (Ne.symm hne)]
      simp only at hOld ⊢
      refine ⟨⟨hOld.1.1, fun k hk => ?_⟩, ?_⟩
      · have hne : k ≠ v.cell := by
          intro heq; subst heq
          have hw := hOld.1.2 v.cell hk
          simp [workerAt, hCell, producerView, hP] at hw
        rw [hWorkEq k _ _ hne]; exact hOld.1.2 k hk
      · cases hpr : ep'.producer with
        | free => rfl
        | arbitrating k =>
          have hne : k ≠ v.cell := by
            intro heq; subst heq
            simpa [hpr, workerAt, hCell, producerView, hP] using hOld.2
          dsimp only; rw [hWorkEq k _ _ hne]; simpa [hpr] using hOld.2
        | granted k =>
          by_cases hki : k = v.cell
          · subst k
            have h2 := hOld.2
            simp only [hpr, workerAt, List.getElem?_map, hCell, Option.map_some, Option.any_some,
              producerView, hP,
              Bool.or_eq_true, Bool.and_eq_true] at h2
            simp only [workerAt, List.getElem?_map, List.getElem?_set_self hi, Option.map_some,
              Option.any_some, producerView, c', Bool.or_eq_true, Bool.and_eq_true]
            rcases h2 with ⟨hp1, _⟩ | ⟨⟨_, hf⟩, _⟩
            · exact Or.inr ⟨⟨hp1, by simp⟩, by simp⟩
            · simp [hP] at hf
          · simp only [hWorkEq k _ _ hki]
            rw [List.getElem?_map, List.getElem?_set_ne (Ne.symm hki), ← List.getElem?_map]
            simpa [hpr] using hOld.2

/-- Every enabled raw `propose` transition preserves the full global ledger invariant `valid`.
No post-hoc rejection guard is needed in `step`, `commitStep` or `receiveHead`. -/
theorem propose_valid (b q : Bank) (v : Event) (ok : valid b = true)
    (run : propose b v = some q) : valid q = true := by
  rcases propose_cases b q v run with ⟨c, hCell, hLoc⟩ | ⟨e, hEp, hInc, hCase⟩
  · exact localStep_valid b q v c ok hCell hLoc run
  · rcases hCase with ⟨_, _, hAct, hAcc, _, hq⟩ | ⟨_, _, id, tail, hRet, hq⟩ |
        ⟨updated, hLife, hq⟩ | ⟨c, hCell, hTrans⟩
    · exact arrive_valid b q v e ok hEp hInc hAct hAcc hq run
    · exact collect_valid b q v e id tail ok hEp hRet hq run
    · exact lifecycle_valid b q v e updated ok hEp hInc hLife hq run
    · cases hAcq : acquireSample b v c e with
      | some a =>
        simp only [hAcq, Option.orElse_some, Option.some.injEq] at hTrans
        subst a
        exact acquireSample_valid b q v c e ok hCell hEp hInc hAcq run
      | none =>
        simp only [hAcq, Option.orElse_none] at hTrans
        exact workerStep_valid b q v c e ok hCell hEp hInc hTrans run

/-- Rollback and worker/manager steps preserve the global ownership and repayment ledger. -/
theorem step_valid (b : Bank) (e : Event) (ok : valid b) : valid (step b e) = true := by
  unfold step
  cases run : propose b e with
  | none => exact ok
  | some q => exact propose_valid b q e ok run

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

/-- No sample has duplicate custody across arrivals, workers and committed returns. -/
theorem custody_disjoint (h s : Nat) (es : List Event) :
    (owners (es.foldl step (initial h s))).Nodup := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.1.2

/-- Each arrival is still in custody or returned, even across endpoint replacement. -/
theorem arrivals_accounted (start : Bank) (es : List Event) (ok : valid start) :
    let b := es.foldl step start
    b.debits = used b ∧ ∀ id, id ∈ b.arrivals ↔ id ∈ owners b := by
  have inv := history_valid _ es ok
  simp only [valid, conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at inv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eq, forward⟩, back⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := inv
  exact ⟨eq, fun id => ⟨forward id, back id⟩⟩

/-- In particular, the history can begin with any checked A/E deployment. -/
theorem provisioned_arrivals_accounted (ep : EndpointProvision) (start : Bank)
    (run : provisionEndpoints ep = .ok start) (es : List Event) :
    let b := es.foldl step start
    b.debits = used b ∧ ∀ id, id ∈ b.arrivals ↔ id ∈ owners b :=
  arrivals_accounted start es (provisionEndpoints_valid ep start run).1

/-- Every reachable step history from `initial` preserves per-incarnation occupancy ≤ N
-/
theorem occupancy_preserved_history (h s : Nat) (es : List Event) :
    occupancyBound (es.foldl step (initial h s)) = true := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true] at inv
  exact inv.2.2.1

/-- A budgeted receiver never acquires without a route charge: an unrouted debit is disabled.
-/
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

/-- Exact attribution partitions aggregate use among configured routes.
On a valid budgeted bank every charged owner, including refused, forgotten and faulted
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
  simp only [routeAttributed, Bool.and_eq_true] at attrOk
  have labels := attrOk.1.1
  simp only [debitsAttributed, nonEmpty, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at labels
  have attr : ∀ c ∈ b.cells, charged c = true →
      ∃ r, c.route = some r ∧ r ∈ b.routeBudgets.map Prod.fst := by
    intro c mem hc
    rcases labels c mem with h | h
    · rw [hc] at h; cases h
    · cases hr : c.route with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        exact ⟨r, rfl, lookup_isSome_mem _ _ (by simpa using h)⟩
  have := partition (b.routeBudgets.map Prod.fst) nd b.cells attr
  simp only [List.map_map] at this
  exact this

private theorem commitStep_valid (b q : Bank) (v : Event) (ok : valid b = true)
    (run : commitStep b v = some q) :
    valid q = true :=
  propose_valid b q v ok run

private theorem guard_some_iff (c : Bool) (u : Unit) :
    ((if c = true then some () else failure) = some u) ↔ c = true := by
  cases c <;> simp [failure]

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
      exact commitStep_valid _ _ _ ok hStep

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
    (ok : valid b = true)
    (hNoFree : freeCell b = none) (hDone : doneCell b = some i)
    (hPrep : prepareCell b l = some (i, b0)) :
    valid b0 = true ∧ b0.debits = b.debits ∧ b0.repayments = b.repayments ∧
    b0.cells[i]?.map (·.phase) = some .free := by
  unfold prepareCell at hPrep
  simp only [hNoFree, hDone, Option.map_eq_some_iff] at hPrep
  obtain ⟨q, hStep, hEq⟩ := hPrep
  have hq : q = b0 := (Prod.mk.inj hEq).2
  rw [hq] at hStep
  have hVal := commitStep_valid _ _ _ ok hStep
  have hp : propose b { actor := .transport, action := .reclaim, cell := i, endpoint := l } =
      some b0 := hStep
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

/-- Setup admission supplies all queue capacities and the A/E split as well as width. -/
theorem admitted_receiver_bank (ih : Routes.IntegratedSetupHandle) (q : Bounds)
    (hb : ih.envelope.queueBounds = some (q.submission, q.publisher, q.completion)) :
    let e := ih.envelope
    fitsBank e.aggregateH e.endpointsS q = true ∧
    e.endpointsS = e.activeEndpoints + e.extraEndpoints ∧
    2 * e.aggregateH ≤ e.extraEndpoints ∧
    diagnoseEnvelope e.aggregateH e.endpointsS q e.subStorage e.retStorage = none := by
  have fit := admitted_envelope_fits_bank ih q hb
  obtain ⟨_, slots, extra, _, bounds⟩ :=
    Routes.every_receiver_fits ih ih.envelope.toReceiverEnvelope
      (by simp [Routes.SetupEnvelope.receivers])
  have queues := bounds _ _ _ hb
  have orNone {α : Type} (x : Option α) (y : Unit → Option α) :
      x.orElse y = none ↔ x = none ∧ y () = none := by cases x <;> simp
  have ok := (Routes.integrated_plan ih).2.2.2.1
  simp only [Routes.checkSetupEnvelope, List.findSome?_eq_none_iff,
    orNone] at ok
  have recv := ok.1 ih.envelope.toReceiverEnvelope
    (by simp [Routes.SetupEnvelope.receivers])
  simp only [Routes.checkReceiver, orNone] at recv
  have caps := recv.2
  split at caps; · contradiction
  rename_i widths
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at widths
  have fits : Routes.queuesFit ih.envelope.endpointsS q.submission q.publisher
      q.completion ih.envelope.subStorage ih.envelope.retStorage = true := by
    simpa [Routes.queuesFit, and_assoc] using queues
  refine ⟨fit, slots, extra, ?_⟩
  simp [diagnoseEnvelope, fit, fits, widths.1.2, widths.2]

/-- At every actual collection the actor is the publisher and the incarnation is still open. -/
theorem collect_authority (b q : Bank) (v : Event) (act : v.action = .collect)
    (run : propose b v = some q) :
    v.actor = .publisher ∧ ∃ e id tail, b.endpoints[v.endpoint.endpoint]? = some e ∧
      e.incarnation = v.endpoint.incarnation ∧
      (e.membership = .active ∨ e.membership = .retiredOpen) ∧
      e.returned = id :: tail ∧ q.archived = id :: b.archived := by
  have loc : b.cells[v.cell]?.bind (localStep b v) = none := by
    cases b.cells[v.cell]? <;> simp [localStep, act]
  unfold propose at run
  simp only [loc] at run
  simp only [Option.orElse_none, act, guard, Bind.bind, Option.bind_eq_some_iff,
    pure] at run
  obtain ⟨e, ep, u, g, rest⟩ := run
  have inc := beq_iff_eq.mp ((guard_some_iff _ u).mp g)
  simp only [show (Action.collect == .arrive) = false from rfl, Bool.false_eq_true,
    show (Action.collect == .collect) = true from rfl, ↓reduceIte,
    Option.bind_eq_some_iff] at rest
  obtain ⟨u, h, body⟩ := rest
  have auth := (guard_some_iff _ u).mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at auth
  split at body
  · rename_i id tail hr
    cases body
    exact ⟨auth.1, e, id, tail, ep, inc, auth.2, hr, rfl⟩
  · contradiction

/-- Manager success archives the entire outstanding suffix before the old slot can be reused. -/
theorem acknowledge_archives (b : Bank) (l : Lease) (e : Endpoint)
    (ep : b.endpoints[l.endpoint]? = some e) (inc : e.incarnation = l.incarnation)
    (state : e.membership = .destroying) :
    propose b { actor := .manager l, endpoint := l, action := .acknowledge } =
      some { setEndpoint b l.endpoint { e with membership := .acknowledged, returned := [] }
        with archived := e.returned ++ b.archived } := by
  cases h : b.cells[0]? <;>
    simp [propose, h, localStep, ep, inc, lifecycle, state, guard]

/-- Successful transitions preserve uniqueness of the archive even on E-positive histories. -/
theorem archive_once (b : Bank) (ok : valid b) (es : List Event) :
    (es.foldl step b).archived.Nodup := by
  have v := history_valid b es ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  have unique := v.1.1.2
  unfold owners at unique
  exact (List.nodup_append.mp (List.nodup_append.mp unique).1).1

/-- A valid pending ambiguous fault cannot be backed by a free or different grant. -/
theorem uncertain_exact_grant (b : Bank) (i : Nat) (c : Owner) (l : Lease)
    (ok : valid b) (cell : b.cells[i]? = some c) (fault : c.phase = .fault)
    (pending : c.faults = [.uncertain]) (pin : c.pin = some l) :
    ∃ e, b.endpoints[l.endpoint]? = some e ∧ e.incarnation = l.incarnation ∧
      e.producer = .granted i := by
  simp only [valid, Bool.and_eq_true] at ok
  have disc := ok.2.1.1
  simp only [disciplined, controls, Bool.and_eq_true, List.all_eq_true] at disc
  have row := disc.1.1.1.1.1.2 (producerView c, i)
    (by rw [List.mem_zipIdx_iff_getElem?]; simp [cell])
  have grant := row.2
  cases ep : b.endpoints[l.endpoint]? with
  | none => simp [producerView, fault, pin, ep] at grant
  | some e =>
    simp [producerView, fault, pin, ep, pending, endpointView] at grant
    exact ⟨e, rfl, grant.1.1, grant.2⟩

/-- Without exclusive custody, a fault names an actual completion, either still in
its incarnation's queue or collected. No other queue or live owner can stand in for it. -/
theorem published_fault_backed (b : Bank) (c : Owner) (id : Nat) (l : Lease) (r : Option Nat)
    (ok : valid b) (cell : c ∈ b.cells) (fault : c.phase = .fault)
    (recorded : c.identity = some (id, l, r)) (moved : c.custody = none) :
    id ∈ b.archived ∨ ∃ e, b.endpoints[l.endpoint]? = some e ∧ id ∈ e.returned := by
  simp only [valid, Bool.and_eq_true] at ok
  have attr := ok.1.1.1.1.2
  simp only [routeAttributed, List.all_eq_true, Bool.and_eq_true] at attr
  have back := (attr.1.2 c cell).2
  cases ep : b.endpoints[l.endpoint]? <;>
    simpa [faultBacked, fault, moved, recorded, ep] using back

/-- Every queued candidate belongs to a pull-capable channel. The admitted depth
bounds the whole receiver, hence also the candidate's own submission queue for this tag. -/
theorem deployed_queue (b : Bank) (j id r : Nat) (e : Endpoint) (ok : valid b)
    (installed : b.bindings ≠ []) (ep : b.endpoints[j]? = some e)
    (queued : (id, some r) ∈ e.incoming) :
    ∃ x, b.bindings.find? (·.channel.handle.route.number == r) = some x ∧
      x.channel.checkPull.isOk ∧ x.channel.handle.route.policy = .refuse ∧
      x.channel.handle.route.depth ≤ b.bounds.submission ∧
      queuedCount e.incoming (some r) ≤ x.channel.handle.route.depth ∧
      routeQueued b (some r) ≤ x.channel.handle.route.depth := by
  simp only [valid, Bool.and_eq_true] at ok
  have attr := ok.1.1.1.1.2
  simp only [routeAttributed, List.all_eq_true, Bool.and_eq_true] at attr
  have row := attr.2 ((e.incarnation, e.incoming), j)
    (by rw [List.mem_zipIdx_iff_getElem?]; simp [ep])
  have bound := (row (id, some r) queued).2
  cases found : b.bindings.find? (·.channel.handle.route.number == r) with
  | none => simp [queueAllows, installed, found] at bound
  | some x =>
    simp [queueAllows, installed, found, PullBinding.queueFits] at bound
    refine ⟨x, rfl, bound.1.1, bound.1.2.1, bound.1.2.2, Nat.le_trans ?_ bound.2, bound.2⟩
    obtain ⟨left, right, split⟩ := List.mem_iff_append.mp (List.mem_iff_getElem?.mpr ⟨_, ep⟩)
    simp only [routeQueued, split, List.map_append, List.map_cons, List.sum_append_nat,
      List.sum_cons]
    omega

/-- Every installed route is bounded, including when no connection has that tag. -/
theorem deployed_route_depth (b : Bank) (r : Nat) (x : PullBinding) (ok : valid b)
    (row : b.bindings.find? (·.channel.handle.route.number == r) = some x) :
    routeQueued b (some r) ≤ x.channel.handle.route.depth := by
  by_cases kept : ∃ e ∈ b.endpoints, ∃ id, (id, some r) ∈ e.incoming
  · obtain ⟨e, mem, id, queued⟩ := kept
    obtain ⟨j, ep⟩ := List.mem_iff_getElem?.mp mem
    have installed : b.bindings ≠ [] := by intro empty; simp [empty] at row
    obtain ⟨y, found, _, _, _, _, bound⟩ := deployed_queue b j id r e ok installed ep queued
    rw [row] at found
    cases found
    exact bound
  · have zero : routeQueued b (some r) = 0 := by
      refine sum_map_zero' b.endpoints (fun e => queuedCount e.incoming (some r)) ?_
      intro e mem
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      rintro ⟨id, tag⟩ queued same
      have eq : tag = some r := beq_iff_eq.mp same
      exact kept ⟨e, mem, id, eq ▸ queued⟩
    rw [zero]
    exact Nat.zero_le _

/-- Refuse-newest at the receiver's depth disables the proposal on every publisher
before it can mint an ID, even when the target connection has physical space. -/
theorem full_route_refused (b : Bank) (r : Nat) (x : PullBinding) (v : Event)
    (row : b.bindings.find? (·.channel.handle.route.number == r) = some x)
    (full : x.channel.handle.route.depth ≤ routeQueued b (some r))
    (arrive : v.action = .arrive) (tag : v.route = some r) :
    outcome b v = .disabled ∧ step b v = b := by
  have installed : b.bindings ≠ [] := by intro empty; simp [empty] at row
  have blocked (e : Endpoint) : acceptsArrival b e (some r) = false := by
    have over : ¬routeQueued b (some r) + 1 ≤ x.channel.handle.route.depth := by omega
    simp [acceptsArrival, queueAllows, installed, row, over]
  have stop : propose b v = none := by
    cases cell : b.cells[v.cell]? <;> cases slot : b.endpoints[v.endpoint.endpoint]? <;>
      simp [propose, cell, slot, localStep, arrive, tag, blocked, guard]
  simp [outcome, step, stop]

/-- Actual lease authority implies both a live record and the matching n target. -/
theorem lease_authority (b : Bank) (i : Nat) (l : Lease) (ok : leaseValid b i l) :
    ∃ c id route, b.cells[i]? = some c ∧ c.liveRecord = some (id, l, route) ∧
      c.pin = some l := by
  simp only [leaseValid, Bool.and_eq_true] at ok
  cases hi : b.cells[i]? with
  | none => simp [hi] at ok
  | some c =>
    cases hl : c.liveRecord with
    | none => simp [hi, Owner.lease, hl] at ok
    | some p =>
      simp [hi, Owner.lease, hl] at ok
      exact ⟨c, p.1, p.2.2, rfl, by rw [hl, ← ok.1.1.1], ok.1.1.2⟩


/-- A checked transition exposes the raw update as well as the validated result. -/
private theorem commit_raw (b q : Bank) (v : Event) (run : commitStep b v = some q) :
    propose b v = some q := run

private theorem prepop_local (b q : Bank) (v : Event)
    (act : v.action = .debit ∨ v.action = .reserve)
    (run : commitStep b v = some q) :
    ∃ c, b.cells[v.cell]? = some c ∧ localStep b v c = some q := by
  rcases propose_cases b q v (commit_raw _ _ _ run) with h | ⟨e, _, _, h⟩
  · exact h
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨u, hx, _⟩ | ⟨c, _, hx⟩
  all_goals rcases act with act | act
  all_goals simp [act, lifecycle, acquireSample, workerStep, guard, Option.orElse] at hx

private theorem reserve_effect (b q : Bank) (i r : Nat) (run : reserveOwner b i r = some q) :
    q.endpoints = b.endpoints ∧ q.debits = b.debits + 1 ∧ q.refusals = b.refusals ∧
      routeUsed q r = routeUsed b r + 1 := by
  simp only [reserveOwner, Bind.bind, Option.bind_eq_some_iff] at run
  obtain ⟨a, debit, reserve⟩ := run
  obtain ⟨c, hc, hd⟩ := prepop_local _ _ _ (.inl rfl) debit
  obtain ⟨d, hq, hs⟩ := prepop_local _ _ _ (.inr rfl) reserve
  have hc' : c.phase = .free := by
    cases h : c.phase <;> simp [localStep, h] at hd ⊢
  have hd' : d.phase = .debited := by
    cases h : d.phase <;> simp [localStep, h] at hs ⊢
  simp [localStep, hd', guard] at hs
  cases hs
  let booked := { c with phase := Phase.debited, tenure := b.next, route := some r }
  have he : a = { setOwner b i booked with next := b.next + 1, debits := b.debits + 1 } := by
    simp only [localStep, hc', guard, Bind.bind, Option.bind, pure] at hd
    repeat' first | contradiction | (cases hd; rfl) | split at hd | dsimp at hd
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  simp only [he, setOwner, List.getElem?_set_self hi, Option.some.injEq] at hq
  subst d
  rw [he]
  have inc := filter_set_inc b.cells i c { booked with phase := .reserved }
    (fun x => charged x && x.route == some r) hc (by simp [charged, hc'])
    (by simp [charged, booked])
  simp [setOwner, routeUsed, inc]

private theorem pin_effect (b q : Bank) (i r : Nat) (l : Lease)
    (run : acquireOwner b i l = some q) :
    q.debits = b.debits ∧ q.refusals = b.refusals ∧ routeUsed q r = routeUsed b r := by
  rcases propose_cases _ _ _ (commit_raw _ _ _ run) with ⟨c, _, h⟩ | ⟨e, _, _, h⟩
  · simp [localStep] at h
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨u, hx, _⟩ | ⟨c, cell, hx⟩
  · contradiction
  · contradiction
  · simp [lifecycle] at hx
  have hp : c.phase = .reserved := by
    cases h : c.phase <;> simp [h, acquireSample, workerStep, guard, Option.orElse] at hx ⊢
  have he : q = setOwner b i { c with phase := .pinned, pin := some l } := by
    by_cases h : e.membership = .active ∨ e.membership = .retiredOpen <;>
      by_cases tag : e.incoming.isEmpty || e.incoming.any (·.2 == c.route) <;>
      simp [acquireSample, workerStep, hp, guard, Option.orElse, h, failure, tag] at hx
    exact hx.symm
  rw [he]
  exact ⟨rfl, rfl, filter_set_same b.cells i c { c with phase := .pinned, pin := some l }
    (fun x => charged x && x.route == some r) cell (by simp [charged, hp]; rfl)⟩

private theorem populated_pop (b a : Bank) (i : Nat) (l : Lease) (c d : Owner) (id r : Nat)
    (cell : b.cells[i]? = some c) (phase : c.phase = .pinned)
    (pin : c.pin = some l) (route : c.route = some r)
    (pop : propose b { actor := .transport, action := .pop, cell := i, endpoint := l } =
      some a) (new : a.cells[i]? = some d) (body : d.custody = some id) :
    d = { c with
      phase := .live, custody := some id, identity := some (id, l, some r) } ∧
    a.debits = b.debits ∧ a.refusals = b.refusals ∧ routeUsed a r = routeUsed b r ∧
    a.next = b.next ∧
    ∃ e, b.endpoints[l.endpoint]? = some e ∧ ∃ x ∈ e.incoming, x.1 = id := by
  have hi := (List.getElem?_eq_some_iff.mp cell).1
  cases ep : b.endpoints[l.endpoint]? with
  | none => simp [propose, localStep, cell, ep] at pop
  | some e =>
    let p := fun y : Nat × Option Nat => y.2 == some r
    cases sel : e.incoming.find? p with
    | none =>
      have ha : a.cells = b.cells.set i { tally := c.tally } := by
        simp only [p] at sel
        by_cases h : e.membership = .active ∨ e.membership = .retiredOpen <;>
          simp [propose, localStep, cell, ep, lifecycle, acquireSample, workerStep, phase,
            guard, pin, route, sel, Option.orElse, h, failure] at pop
        repeat' first | contradiction | (cases pop; rfl) | split at pop | dsimp at pop
      rw [ha, List.getElem?_set_self hi] at new
      cases new
      contradiction
    | some x =>
      have right : x.2 = some r := by simpa [p] using List.find?_some sel
      have hMem : x ∈ e.incoming := List.mem_of_find?_eq_some sel
      let owner := { c with
        phase := Phase.live, custody := some x.1, identity := some (x.1, l, some r) }
      have ha : a = setEndpoint (setOwner b i owner) l.endpoint
          { e with incoming := e.incoming.erase x } := by
        simp only [p] at sel
        by_cases h : e.membership = .active ∨ e.membership = .retiredOpen <;>
          by_cases g : configured b.routeBudgets (some r) = true <;>
          simp [propose, localStep, cell, ep, lifecycle, acquireSample, workerStep, phase,
            guard, pin, route, sel, Option.orElse, right, h, g, failure] at pop
        repeat' first
          | contradiction | (cases pop; simp [owner, pin, route])
          | split at pop | dsimp at pop
      rw [ha] at new ⊢
      simp only [setEndpoint, setOwner, List.getElem?_set_self hi, Option.some.injEq] at new
      subst d
      have xid : x.1 = id := Option.some.inj body
      subst id
      exact ⟨rfl, rfl, rfl, filter_set_same b.cells i c owner
        (fun y => charged y && y.route == some r) cell (by simp [charged, phase, owner]; rfl),
        rfl, e, rfl, x, hMem, rfl⟩

/-- Successful resolution fixes the entire channel (including its function-valued decoder)
and setup limit to the selected row. -/
theorem resolved_binding (b : Bank) (r : Nat) (t : PullTicket)
    (run : b.resolve r = .ok t) :
    ∃ x, b.bindings.find? (·.channel.handle.route.number == r) = some x ∧
      t.entry.channel = x.channel ∧ t.work = x.work ∧ t.entry.channel.handle.route.number = r := by
  unfold Bank.resolve at run
  cases sel : b.bindings.find? (·.channel.handle.route.number == r) with
  | none => simp [sel] at run
  | some x =>
    have eq : x.channel.handle.route.number = r := by simpa using List.find?_some sel
    by_cases h : x.channel.profile.receiveStatus .zeroCopy .pull = .ok <;>
      simp only [sel, BoundChannel.checkPull, h, ↓reduceDIte, Bind.bind,
        Except.bind, pure, Except.pure] at run
    all_goals
      repeat' first
        | contradiction
        | (cases run; exact ⟨x, rfl, rfl, rfl, eq⟩)
        | split at run
        | dsimp at run

/-- A successful receive uses the existing debit exactly once, including equality at the
retained limit. Its route and origin are those installed at pop. -/
theorem receiveHead_effect (b a : Bank) (i : Nat) (l : Lease) (r : Nat)
    (fetch : Nat → Frame) (m : Option Message) (run : receiveHead b i l r fetch = some (m, a)) :
    a.debits = b.debits ∧ routeUsed a r = routeUsed b r ∧
    ∃ t d id, b.resolve r = .ok t ∧ a.cells[i]? = some d ∧ d.pin = some l ∧ d.lease = some l ∧
      d.identity = some (id, l, some r) ∧ d.route = some r ∧ d.custody = some id ∧
      match m with
      | some _ => d.phase = .live ∧ a.refusals = b.refusals
      | none => d.phase = .ready ∧ ∃ why, a.refusals = (id, r, why) :: b.refusals ∧
          Iceoryx2.receive t.entry (fetch id) = .error why := by
  cases he : b.resolve r with
  | error code => simp [receiveHead, he, Except.toOption] at run
  | ok t =>
    obtain ⟨_, _, _, _, route⟩ := resolved_binding b r t he
    simp only [receiveHead, he, Except.toOption, route, guard, Bind.bind, Option.bind_eq_some_iff,
      pure, Option.bind_some] at run
    obtain ⟨c, cell, u, g, _, _, _, _, q, pop, d, hd, id, body, rest⟩ := run
    have facts := (guard_some_iff _ u).mp g
    simp only [Bool.and_eq_true, beq_iff_eq] at facts
    obtain ⟨eq, debit, refusals, count, _, _⟩ :=
      populated_pop b q i l c d id r cell facts.1.1 facts.1.2 facts.2 pop hd body
    cases dec : Iceoryx2.receive t.entry (fetch id) with
    | ok msg =>
      simp only [dec, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      refine ⟨debit, count, t, d, id, rfl, hd, ?_⟩
      simp [eq, facts.1.2, facts.2, Owner.lease, Owner.liveRecord, refusals]
    | error why =>
      simp only [dec, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      let ready := { d with phase := Phase.ready }
      have same := filter_set_same q.cells i d ready
        (fun x => charged x && x.route == some r) hd (by simp [charged, ready, eq]; rfl)
      refine ⟨debit, same.trans count, t, ready, id, rfl, ?_, ?_⟩
      · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hd).1
      · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, why, ?_, dec⟩ <;>
          simp [ready, eq, facts.1.2, facts.2, Owner.lease, Owner.liveRecord, refusals,
            setOwner]

private theorem receiveHead_valid (b : Bank) (i : Nat) (l : Lease) (t : Nat)
    (fetch : Nat → Frame) (res : Option Message) (q : Bank)
    (ok : valid b = true)
    (run : receiveHead b i l t fetch = some (res, q)) : valid q = true := by
  cases he : b.resolve t with
  | error code => simp [receiveHead, he, Except.toOption] at run
  | ok tk =>
    obtain ⟨_, _, _, _, route⟩ := resolved_binding b t tk he
    simp only [receiveHead, he, Except.toOption, route, guard, Bind.bind, Option.bind_eq_some_iff,
      pure, Option.bind_some] at run
    obtain ⟨c, cell, u, g, _, _, _, _, a, pop, d, hd, id, body, rest⟩ := run
    have facts := (guard_some_iff _ u).mp g
    simp only [Bool.and_eq_true, beq_iff_eq] at facts
    have hValA : valid a = true := propose_valid b a _ ok pop
    obtain ⟨dEq, _, hRefEq, _, _, e, hEp, x, hxIn, hxId⟩ :=
      populated_pop b a i l c d id t cell facts.1.1 facts.1.2 facts.2 pop hd body
    cases dec : Iceoryx2.receive tk.entry (fetch id) with
    | ok msg =>
      simp only [dec, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨_, rfl⟩ := rest
      exact hValA
    | error why =>
      simp only [dec, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨_, rfl⟩ := rest
      let q0 := setOwner a i { d with phase := .ready }
      have hDrop : propose a { actor := .holder id, action := .drop, cell := i } = some q0 := by
        simp [propose, localStep, hd, dEq, guard, q0]
      have hValQ0 : valid q0 = true := propose_valid a q0 _ hValA hDrop
      have okB := ok
      simp only [valid, ledgerClosed, Bool.and_eq_true, List.all_eq_true] at okB
      have hRefPopB := okB.2.2.2.2
      have hNotRef : id ∉ q0.refusals.map Prod.fst := by
        have hEqR : q0.refusals = b.refusals := hRefEq
        rw [hEqR]
        intro hm
        obtain ⟨ref, hRefMem, hRefFst⟩ := List.mem_map.mp hm
        have hNe := hRefPopB ref hRefMem e (List.mem_iff_getElem?.mpr ⟨_, hEp⟩) x hxIn
        rw [hxId, ← hRefFst] at hNe
        simp at hNe
      have hIdLt : id < q0.next := by
        have hOwnA : id ∈ owners a := by
          unfold owners
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          exact List.mem_filterMap.mpr ⟨d, List.mem_iff_getElem?.mpr ⟨i, hd⟩, body⟩
        have okA := hValA
        simp only [valid, conserved, ledgerClosed, Bool.and_eq_true, List.all_eq_true,
          List.contains_iff_mem, decide_eq_true_eq] at okA
        have hInArr := okA.1.1.1.1.1.1.1.1.1.1.1.2 id hOwnA
        exact okA.2.2.2.1.1.1.1.1.1 id hInArr
      have hNotInInc : ∀ ep ∈ q0.endpoints, ∀ y ∈ ep.incoming, y.1 ≠ id := by
        have okQ0 := hValQ0
        simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at okQ0
        have hNd : (owners q0).Nodup := okQ0.1.1.2
        have hInCells : id ∈ q0.cells.filterMap Owner.custody := by
          refine List.mem_filterMap.mpr ⟨{ d with phase := .ready }, ?_, body⟩
          exact List.mem_iff_getElem?.mpr ⟨i, by
            simp [q0, setOwner, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hd).1]⟩
        intro ep hep y hy heq
        have hInEnds : id ∈ q0.endpoints.flatMap (fun ep => ep.incoming.map Prod.fst ++ ep.returned) := by
          refine List.mem_flatMap.mpr ⟨ep, hep, List.mem_append_left _ ?_⟩
          exact List.mem_map.mpr ⟨y, hy, heq⟩
        unfold owners at hNd
        have hDisj := (List.nodup_append.mp hNd).2.2 id (List.mem_append_right _ hInCells)
        exact hDisj id hInEnds rfl
      simp only [valid, disciplined, ledgerClosed, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.all_cons, List.map_cons, List.nodup_cons] at hValQ0 ⊢
      obtain ⟨hLeft, ⟨⟨⟨⟨⟨hC, hNR⟩, hRNd⟩, hPC⟩, hRE⟩, hW⟩, hOcc,
        ⟨⟨⟨⟨⟨⟨hAL, hOL⟩, hRL⟩, hRefL⟩, hCB⟩, hEC⟩, hRP⟩⟩ := hValQ0
      refine ⟨hLeft, ⟨⟨⟨⟨⟨hC, hNR⟩, ⟨hNotRef, hRNd⟩⟩, hPC⟩, hRE⟩, hW⟩, hOcc,
        ⟨⟨⟨⟨⟨⟨hAL, hOL⟩, hRL⟩, ⟨hIdLt, hRefL⟩⟩, hCB⟩, hEC⟩, ⟨?_, hRP⟩⟩⟩
      intro ep hep y hy
      exact bne_iff_ne.mpr (hNotInInc ep hep y hy)

/-- At equality the precharged pin can process the sample without a second charge.
A fresh debit on the same bank is disabled. -/
theorem receiveHead_enforces_route_budget (b a : Bank) (i lim : Nat) (l : Lease)
    (r : Nat) (fetch : Nat → Frame) (m : Option Message)
    (lookup : b.routeBudgets.lookup r = some lim)
    (full : routeUsed b r = lim)
    (run : receiveHead b i l r fetch = some (m, a)) :
    localStep b { actor := .transport, action := .debit, cell := i, route := some r } {} =
      none ∧ a.debits = b.debits ∧ routeUsed a r = lim := by
  have ne : b.routeBudgets.isEmpty = false := by
    cases h : b.routeBudgets <;> simp [h] at lookup ⊢
  have effect := receiveHead_effect _ _ _ _ _ _ _ run
  exact ⟨debit_enforces_route_budget b i _ lim ne lookup (Nat.le_of_eq full.symm), effect.1,
    effect.2.1.trans full⟩

/-- A denied entry cannot inspect or pin, reserve route or aggregate credit, or count a
sample refusal. The caller keeps the same receiver including its table. -/
theorem denied_unchanged (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) (code : UCode)
    (denied : rx.resolve r = .error code) :
    pullCall rx r fetch = (.error code, rx) := by
  simp [pullCall, pullCallOwned, pullTrace, denied, PullOutcome.publicResult, PullOutcome.code]

/-- Failure after a successful pin discards every speculative update. -/
theorem failed_pin_rollback (t : PullTicket) (fetch : Nat → Frame)
    (b b0 reserved pinned : Bank) (i : Nat) (l : Lease)
    (h : hCredit b) (credit : routeCredit b t.entry.channel.handle.route.number)
    (prep : prepareCell b ⟨0, 0⟩ = some (i, b0))
    (res : reserveOwner b0 i t.entry.channel.handle.route.number = some reserved)
    (sel : selectRoute reserved t.entry.channel.handle.route.number = some l)
    (acq : acquireOwner reserved i l = some pinned)
    (fail : receiveHead pinned i l t.entry.channel.handle.route.number fetch = none) :
    examine t fetch b = ⟨.failed, b0, 1⟩ := by
  simp [examine, h, credit, prep, res, sel, acq, fail]

/-- Both FREE and DONE preparation leave the credit ledger, attribution and log unchanged. -/
private theorem prepare_effect (b b0 : Bank) (i r : Nat) (l : Lease)
    (prep : prepareCell b l = some (i, b0)) :
    b0.debits = b.debits ∧ routeUsed b0 r = routeUsed b r ∧ b0.refusals = b.refusals := by
  unfold prepareCell at prep
  cases hf : freeCell b with
  | some j =>
    simp [hf] at prep
    rw [← prep.2]
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    cases hd : doneCell b with
    | none => simp [hf, hd] at prep
    | some j =>
      simp only [hf, hd, Option.map_eq_some_iff, Prod.mk.injEq] at prep
      obtain ⟨q, h, rfl, rfl⟩ := prep
      have raw := commit_raw _ _ _ h
      have done := List.findIdx?_eq_some_iff_getElem.mp hd
      have hi : j < b.cells.length := done.1
      have cell : b.cells[j]? = some b.cells[j] := List.getElem?_eq_getElem hi
      have ph : b.cells[j].phase = .done := beq_iff_eq.mp done.2.1
      simp [propose, cell, localStep, ph, guard] at raw
      cases raw
      exact ⟨rfl, filter_set_same b.cells j b.cells[j] { tally := b.cells[j].tally }
        (fun x => charged x && x.route == some r) cell (by simp [charged, ph]), rfl⟩

/-- Both preparation branches spend one examination on a refusal. The next unit rescans
the whole route with the original ticket. Derive the attributed charge, READY publication,
live lease, exact sample identity and single new refusal from the actual steps. -/
theorem pullCall_refusal_advances (t : PullTicket) (fetch : Nat → Frame)
    (b b0 reserved pinned a : Bank) (i prior : Nat) (l : Lease)
    (h : hCredit b) (credit : routeCredit b t.entry.channel.handle.route.number)
    (prep : prepareCell b ⟨0, 0⟩ = some (i, b0))
    (res : reserveOwner b0 i t.entry.channel.handle.route.number = some reserved)
    (sel : selectRoute reserved t.entry.channel.handle.route.number = some l)
    (acq : acquireOwner reserved i l = some pinned)
    (refused : receiveHead pinned i l t.entry.channel.handle.route.number fetch = some (none, a)) :
    let r := t.entry.channel.handle.route.number
    advance t fetch ⟨.workLimit, b, prior⟩ = ⟨.workLimit, a, prior + 1⟩ ∧
    a.debits = b.debits + 1 ∧ routeUsed a r = routeUsed b r + 1 ∧
    ∃ d id why, a.cells[i]? = some d ∧ d.phase = .ready ∧ d.lease = some l ∧
      d.pin = some l ∧ d.identity = some (id, l, some r) ∧ d.custody = some id ∧
      d.route = some r ∧ a.refusals = (id, r, why) :: b.refusals := by
  let r := t.entry.channel.handle.route.number
  obtain ⟨dh, dr, df⟩ := prepare_effect b b0 i r _ prep
  obtain ⟨_, rh, rf, rr⟩ := reserve_effect _ _ _ _ res
  obtain ⟨ph, pf, pr⟩ := pin_effect _ _ _ r _ acq
  obtain ⟨ah, ar, _, d, id, _, cell, pin, lease, ident, rd, body, ready, why, log, _⟩ :=
    receiveHead_effect _ _ _ _ _ _ _ refused
  refine ⟨?_, ?_, ?_, d, id, why, cell, ready, lease, pin, ident, body, rd, ?_⟩
  · simp [advance, examine, h, credit, prep, res, sel, acq, refused]
  · rw [ah, ph, rh, dh]
  · exact ar.trans (pr.trans (rr.trans (congrArg Nat.succ dr)))
  · rw [log, pf, rf, df]


/-- A nonempty candidate list yields one of its members with the least arrival stamp. -/
theorem minCandidate_spec (xs : List (Nat × Nat × Nat)) :
    match minCandidate xs with
    | none => xs = []
    | some y => y ∈ xs ∧ ∀ x ∈ xs, y.1 ≤ x.1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : minCandidate xs with
    | none =>
      simp only [h] at ih
      subst xs
      simp [minCandidate]
    | some y =>
      simp only [h] at ih
      by_cases le : x.1 ≤ y.1
      · simp only [minCandidate, h, le, ↓reduceIte]
        refine ⟨.head _, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ih.2 z mem)
      · simp only [minCandidate, h, le, ↓reduceIte]
        refine ⟨.tail _ ih.1, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact Nat.le_of_not_ge le
        · exact ih.2 z mem

/-- Selection witnesses an actual endpoint head no newer than any other eligible head. -/
theorem selectRoute_oldest (b : Bank) (r : Nat) (l : Lease) (sel : selectRoute b r = some l) :
    ∃ stamp, (stamp, l.endpoint, l.incarnation) ∈ routeHeads b.endpoints r ∧
      ∀ x ∈ routeHeads b.endpoints r, stamp ≤ x.1 := by
  obtain ⟨⟨stamp,j,g⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp sel
  have least := minCandidate_spec (routeHeads b.endpoints r)
  rw [hit] at least
  exact ⟨stamp, least⟩

/-- Any eligible route head, at any index and in either membership state, bounds the
chosen arrival. Ties are harmless because actual arrivals have distinct stamps. -/
theorem selectRoute_fifo (b : Bank) (r : Nat) (l : Lease) (sel : selectRoute b r = some l) :
    ∃ stamp, (stamp, l.endpoint, l.incarnation) ∈ routeHeads b.endpoints r ∧
      ∀ (i : Nat) (e : Endpoint) (q : Nat × Option Nat), b.endpoints[i]? = some e →
        eligible r e = true → e.incoming.find? (fun x => x.2 == some r) = some q →
        stamp ≤ q.1 := by
  obtain ⟨stamp, hit, least⟩ := selectRoute_oldest b r l sel
  refine ⟨stamp, hit, ?_⟩
  intro i e q row ok head
  have pair : (e, i) ∈ b.endpoints.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using row
  exact least (q.1, i, e.incarnation)
    (List.mem_filterMap.mpr ⟨(e, i), pair, by simp [ok, head]⟩)

/-- A failed route selection rules out every eligible active or retired-open connection. -/
theorem selectRoute_empty (b : Bank) (r : Nat) (empty : selectRoute b r = none) :
    ∀ e ∈ b.endpoints, eligible r e = false := by
  simp only [selectRoute, Option.map_eq_none_iff] at empty
  have no := minCandidate_spec (routeHeads b.endpoints r)
  simp only [empty] at no
  intro e mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have row : (e, i) ∈ b.endpoints.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using hi
  cases ok : eligible r e with
  | false => rfl
  | true =>
    cases head : e.incoming.find? (fun q => q.2 == some r) with
    | none =>
      simp only [eligible, Bool.and_eq_true] at ok
      obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp ok.2
      exact False.elim (List.find?_eq_none.mp head q hq eq)
    | some q =>
      have hit : (q.1, i, e.incarnation) ∈ routeHeads b.endpoints r :=
        List.mem_filterMap.mpr ⟨(e, i), row, by simp [ok, head]⟩
      simp [no] at hit

/-- The public projection preserves the successor and the exact error or delivered message. -/
theorem pullCallOwned_projection (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) :
    (pullCallOwned rx r fetch).2 = (pullCall rx r fetch).2 ∧
      (pullCallOwned rx r fetch).1.publicResult = (pullCall rx r fetch).1 := ⟨rfl, rfl⟩

private def liveDelivery (r : Nat) (stop : PullOutcome) (bank : Bank) : Prop :=
  match stop with
  | .delivered i n sample l _ =>
    ∃ d, bank.cells[i]? = some d ∧ d.phase = .live ∧ d.tenure = n ∧
      d.custody = some sample ∧ d.lease = some l ∧ d.identity = some (sample, l, some r)
  | _ => True

private theorem examine_live (t : PullTicket) (fetch : Nat → Frame) (b : Bank) :
    let q := examine t fetch b
    liveDelivery t.entry.channel.handle.route.number q.stop q.bank := by
  simp only [examine]
  split
  · trivial
  split
  · trivial
  split
  · trivial
  split
  · trivial
  split
  · trivial
  split
  · trivial
  split
  · trivial
  · rename_i _ _ run
    obtain ⟨_, _, _, d, _, _, cell, _, lease, ident, _, body, phase, _⟩ :=
      receiveHead_effect _ _ _ _ _ _ _ run
    simp only [cell, Option.bind_some, body, Option.map_some]
    exact ⟨d, cell, phase, rfl, body, lease, ident⟩
  · trivial

/-- Delivery returns the exact live cell in the successor, including its debit tenure,
sample, endpoint generation and route. This also covers any number of prior refusals. -/
theorem pullCallOwned_live (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (i n sample : Nat) (l : Lease) (m : Message)
    (ok : (pullCallOwned rx r fetch).1 = .delivered i n sample l m) :
    ∃ d, (pullCallOwned rx r fetch).2.bank.cells[i]? = some d ∧ d.phase = .live ∧
      d.tenure = n ∧ d.custody = some sample ∧ d.lease = some l ∧
      d.identity = some (sample, l, some r) := by
  have inv : liveDelivery r (pullTrace rx r fetch).stop (pullTrace rx r fetch).bank := by
    unfold pullTrace
    cases run : rx.resolve r with
    | error => trivial
    | ok t =>
      obtain ⟨_, _, _, _, route⟩ := resolved_binding rx.bank r t run
      dsimp only
      generalize t.work = k
      induction k with
      | zero => trivial
      | succ k ih =>
        rw [Nat.repeat.eq_2]
        generalize Nat.repeat (advance t fetch) k _ = a at ih ⊢
        unfold advance
        split
        · rw [← route]
          exact examine_live t fetch a.bank
        · exact ih
  change (pullTrace rx r fetch).stop = _ at ok
  rw [ok] at inv
  exact inv

private def traceOK (r n : Nat) (q : PullTrace) : Prop :=
  valid q.bank ∧ q.examined ≤ n ∧
    (q.stop = .workLimit → q.examined = n) ∧
    (q.stop = .empty → selectRoute q.bank r = none) ∧
    (q.stop = .hExhausted → hCredit q.bank = false) ∧
    (q.stop = .routeExhausted → hCredit q.bank ∧ routeCredit q.bank r = false)

private theorem examine_ok (t : PullTicket) (fetch : Nat → Frame) (b : Bank)
    (ok : valid b) : traceOK t.entry.channel.handle.route.number 1 (examine t fetch b) := by
  cases h : hCredit b with
  | false => simp [examine, h, traceOK, ok]
  | true =>
    cases credit : routeCredit b t.entry.channel.handle.route.number with
    | false => simp [examine, h, credit, traceOK, ok]
    | true =>
      simp only [examine, h, credit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [traceOK, ok]
      · rename_i i b0 prep
        have v := prepareCell_valid _ _ _ _ ok prep
        split
        · simp [traceOK, v]
        · rename_i reserved res
          have vRes : valid reserved = true := by
            simp only [reserveOwner, Bind.bind, Option.bind_eq_some_iff] at res
            obtain ⟨a, hDeb, hRes⟩ := res
            exact commitStep_valid _ _ _ (commitStep_valid _ _ _ v hDeb) hRes
          have same := (reserve_effect _ _ _ _ res).1
          split
          · rename_i sel
            unfold selectRoute at sel
            rw [same] at sel
            simp [traceOK, v, selectRoute, sel]
          · rename_i l sel
            split
            · simp [traceOK, v]
            · rename_i pinned acq
              have vPin : valid pinned = true := commitStep_valid _ _ _ vRes acq
              split
              · simp [traceOK, v]
              · rename_i _ _ run
                obtain ⟨_, _, _, _, _, _, cell, _, _, _, _, body, _⟩ :=
                  receiveHead_effect _ _ _ _ _ _ _ run
                simp [traceOK, receiveHead_valid _ _ _ _ _ _ _ vPin run, cell, body]
              · rename_i _ run
                simp [traceOK, receiveHead_valid _ _ _ _ _ _ _ vPin run]

private theorem repeat_ok (t : PullTicket) (fetch : Nat → Frame) (b : Bank) (n : Nat)
    (ok : valid b) :
    traceOK t.entry.channel.handle.route.number n
      (Nat.repeat (advance t fetch) n ⟨.workLimit, b, 0⟩) := by
  induction n with
  | zero => simp [Nat.repeat, traceOK, ok]
  | succ n ih =>
    rw [Nat.repeat.eq_2]
    generalize Nat.repeat (advance t fetch) n _ = a at ih ⊢
    obtain ⟨v, bound, work, empty, h, route⟩ := ih
    by_cases wait : a.stop = .workLimit
    · have eq := work wait
      obtain ⟨v', bound', work', e', h', r'⟩ := examine_ok t fetch a.bank v
      simp only [advance, wait, beq_self_eq_true, ↓reduceIte]
      exact ⟨v', Nat.add_le_add bound bound', fun hw => by rw [eq, work' hw], e', h', r'⟩
    · simp only [advance, beq_false_of_ne wait, Bool.false_eq_true, ↓reduceIte]
      exact ⟨v, Nat.le.step bound, fun hw => (wait hw).elim, empty, h, route⟩

private theorem pull_ok (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (ok : valid rx.bank) :
    traceOK r (match rx.resolve r with | .ok t => t.work | .error _ => 0)
      (pullTrace rx r fetch) := by
  unfold pullTrace
  cases run : rx.resolve r with
  | error code => simp [traceOK, ok]
  | ok t =>
    obtain ⟨_, _, _, _, id⟩ := resolved_binding rx.bank r t run
    exact id ▸ repeat_ok t fetch rx.bank t.work ok

/-- The result of every deployed call preserves the ledger invariants. -/
theorem pullCall_valid (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) (ok : valid rx.bank) :
    valid (pullCall rx r fetch).2.bank :=
  (pull_ok rx r fetch ok).1

/-- The setup limit bounds all examinations. Reaches equality on a work stop, across
arbitrary mixtures of physical and element refusals and endpoint changes. -/
theorem pullCall_work_bound (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (ok : valid rx.bank) (t : PullTicket) (entry : rx.resolve r = .ok t) :
    let out := pullTrace rx r fetch
    out.examined ≤ t.work ∧ (out.stop = .workLimit → out.examined = t.work) := by
  have inv := pull_ok rx r fetch ok
  rw [entry] at inv
  exact ⟨inv.2.1, inv.2.2.1⟩

/-- A public empty result certifies exhaustion of the setup budget or absence of this
route's traffic on every eligible connection. -/
theorem pullCall_empty (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (ok : valid rx.bank) (empty : (pullCall rx r fetch).1 = .ok none) :
    (∃ t, rx.resolve r = .ok t ∧ (pullTrace rx r fetch).examined = t.work) ∨
    (∀ e ∈ (pullCall rx r fetch).2.bank.endpoints, eligible r e = false) := by
  change (pullTrace rx r fetch).stop.publicResult = _ at empty
  have inv := pull_ok rx r fetch ok
  cases stop : (pullTrace rx r fetch).stop <;>
    simp [stop, PullOutcome.publicResult, PullOutcome.code] at empty
  · exact .inr (selectRoute_empty _ r (inv.2.2.2.1 stop))
  · cases entry : rx.resolve r with
    | error code => simp [pullTrace, entry] at stop
    | ok t =>
      exact .inl ⟨t, rfl, (pullCall_work_bound rx r fetch ok t entry).2 stop⟩

/-- The `Nat.repeat` identity at zero iterations, for any ticket, fetch and bank, plus the
public result of `.workLimit`. Formerly `pullCall_no_peek`, it is not a statement about
`pullCall` or `pullTrace`. It holds for every step function, and the zero-work call it
evokes does not arise: `provisionPull` admits only bindings with positive work. -/
theorem advance_repeat_zero (t : PullTicket) (fetch : Nat → Frame) (b : Bank) :
    Nat.repeat (advance t fetch) 0 ⟨.workLimit, b, 0⟩ = ⟨.workLimit, b, 0⟩ ∧
      PullOutcome.workLimit.publicResult = .ok none := ⟨rfl, rfl⟩

private theorem stop_first (t : PullTicket) (fetch : Nat → Frame) (b : Bank) (n : Nat)
    (q : PullTrace) (first : examine t fetch b = q) (stop : q.stop ≠ .workLimit) :
    Nat.repeat (advance t fetch) (n + 1) ⟨.workLimit, b, 0⟩ = q := by
  induction n with
  | zero => simp [Nat.repeat, advance, first]
  | succ n ih =>
    rw [Nat.repeat.eq_2, ih]
    simp [advance, stop]

/-- At entry genuine exhaustion consumes no work and returns a coded error. -/
theorem pullCall_entry_exhaustion (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (t : PullTicket) (entry : rx.resolve r = .ok t) (work : 0 < t.work)
    (full : hCredit rx.bank = false) :
    pullTrace rx r fetch = ⟨.hExhausted, rx.bank, 0⟩ ∧
    pullCall rx r fetch = (.error .resourceExhausted, rx) := by
  have trace : pullTrace rx r fetch = ⟨.hExhausted, rx.bank, 0⟩ := by
    simp only [pullTrace, entry]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt work)
    rw [hn]
    exact stop_first _ _ _ _ _ (by simp [examine, full]) (by simp)
  exact ⟨trace, by
    simp [pullCall, pullCallOwned, trace, PullOutcome.publicResult, PullOutcome.code]⟩

/-- Route pressure remains distinct from aggregate pressure. -/
theorem pullCall_route_exhaustion (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame)
    (t : PullTicket) (entry : rx.resolve r = .ok t) (work : 0 < t.work)
    (credit : hCredit rx.bank) (full : routeCredit rx.bank t.entry.channel.handle.route.number =
      false) : pullTrace rx r fetch = ⟨.routeExhausted, rx.bank, 0⟩ := by
  simp only [pullTrace, entry]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt work)
  rw [hn]
  exact stop_first _ _ _ _ _ (by simp [examine, credit, full]) (by simp)

/-- Genuine exhaustion is impossible while capacity remains. -/
theorem pullCall_hExhausted_implies_no_credit (rx : PullReceiver) (r : Nat)
    (fetch : Nat → Frame) (ok : valid rx.bank)
    (h : (pullTrace rx r fetch).stop = .hExhausted) :
    hCredit (pullCall rx r fetch).2.bank = false :=
  (pull_ok rx r fetch ok).2.2.2.2.1 h

/-- Every raw proposal preserves both the route table and the function-valued channels. -/
theorem propose_setup_fixed (b a : Bank) (v : Event) (run : propose b v = some a) :
    a.bindings = b.bindings ∧ a.routeBudgets = b.routeBudgets := by
  rcases propose_cases _ _ _ run with ⟨c, _, h⟩ | ⟨e, _, _, h⟩
  · simp only [localStep, guard, Bind.bind, Option.bind, pure] at h
    repeat' first | contradiction | (cases h; exact ⟨rfl, rfl⟩) | split at h | dsimp at h
  rcases h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨c, _, h⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩
  cases pop : acquireSample b v c e with
  | some q =>
    simp only [pop, Option.orElse_some, Option.some.injEq] at h
    subst q
    simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
    repeat' first | contradiction | (cases pop; exact ⟨rfl, rfl⟩) | split at pop | dsimp at pop
  | none =>
    simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at h
    repeat' first | contradiction | (cases h; exact ⟨rfl, rfl⟩) | split at h | dsimp at h

private theorem commit_fixed {b a : Bank} {v : Event} (run : commitStep b v = some a) :
    a.resolve = b.resolve := by
  obtain ⟨bindings, budgets⟩ := propose_setup_fixed b a v (commit_raw _ _ _ run)
  funext r
  simp only [Bank.resolve, bindings, budgets]

private theorem prepare_fixed {b a : Bank} {l : Lease} {i : Nat}
    (run : prepareCell b l = some (i, a)) : a.resolve = b.resolve := by
  unfold prepareCell at run
  split at run
  · cases run; rfl
  split at run
  · contradiction
  rw [Option.map_eq_some_iff] at run
  obtain ⟨q, h, eq⟩ := run
  cases eq
  exact commit_fixed h

private theorem reserve_fixed {b a : Bank} {i r : Nat}
    (run : reserveOwner b i r = some a) : a.resolve = b.resolve := by
  simp only [reserveOwner, Bind.bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, h, k⟩ := run
  exact (commit_fixed k).trans (commit_fixed h)

/-- A low-level head read always resolves the same ticket as the deployed entry, including
after a DONE reclaim and across the new debit, reserve and pin. -/
theorem prepop_resolution (b b0 q pinned : Bank) (i r : Nat) (l : Lease)
    (prep : prepareCell b ⟨0, 0⟩ = some (i, b0))
    (res : reserveOwner b0 i r = some q) (pin : acquireOwner q i l = some pinned) :
    pinned.resolve = b.resolve :=
  (commit_fixed pin).trans ((reserve_fixed res).trans (prepare_fixed prep))

private theorem receive_fixed {b a : Bank} {i r : Nat} {l : Lease} {fetch : Nat → Frame}
    {m : Option Message} (run : receiveHead b i l r fetch = some (m, a)) :
    a.resolve = b.resolve := by
  simp only [receiveHead, guard, Bind.bind, Option.bind_eq_some_iff, pure] at run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, pop, _, _, _, _, rest⟩ := run
  obtain ⟨bindings, budgets⟩ := propose_setup_fixed b q _ pop
  have fixed : q.resolve = b.resolve := by
    funext k
    simp only [Bank.resolve, bindings, budgets]
  split at rest <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at rest
  all_goals obtain ⟨rfl, rfl⟩ := rest; exact fixed

private theorem examine_fixed (t : PullTicket) (fetch : Nat → Frame) (b : Bank) :
    (examine t fetch b).bank.resolve = b.resolve := by
  simp only [examine]
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i i b0 prep
  have same := prepare_fixed prep
  split; · exact same
  rename_i reserved res
  split; · exact same
  split; · exact same
  rename_i pinned pin
  have fixed := (commit_fixed pin).trans ((reserve_fixed res).trans same)
  split; · exact same
  all_goals rename_i run; exact (receive_fixed run).trans fixed

/-- Every call preserves resolution on every route, even after any number of refusals.
Equality here includes the installed decoder and work bound. -/
theorem pullCall_setup_fixed (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) :
    (pullCall rx r fetch).2.resolve = rx.resolve := by
  change (pullTrace rx r fetch).bank.resolve = rx.bank.resolve
  unfold pullTrace
  split
  · rfl
  rename_i t _
  generalize t.work = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2]
    unfold advance
    split
    · exact (examine_fixed _ _ _).trans ih
    · exact ih

/-- After any public call, including a work stop, each route's total retained tail
across all publishers still fits the depth resolved before the call. -/
theorem pullCall_queue_depth (rx : PullReceiver) (r target : Nat) (fetch : Nat → Frame)
    (ok : valid rx.bank) (t : PullTicket) (entry : rx.resolve target = .ok t) :
    routeQueued (pullCall rx r fetch).2.bank (some target) ≤
      t.entry.channel.handle.route.depth := by
  have after : (pullCall rx r fetch).2.resolve target = .ok t := by
    rw [pullCall_setup_fixed, entry]
  obtain ⟨x, row, ch, _⟩ := resolved_binding _ _ _ after
  rw [ch]
  exact deployed_route_depth _ _ x (pullCall_valid rx r fetch ok) row

/-- Successful resolution at setup yields the configured work and enforceable queue settings. -/
theorem provisionPull_settings (ep : EndpointProvision) (bs : List PullBinding) (rx : PullReceiver)
    (run : provisionPull ep bs = .ok rx) (r : Nat) (t : PullTicket)
    (lookup : rx.resolve r = .ok t) : (0 < t.work ∧ t.work < Routes.u64Limit) ∧
      t.entry.channel.handle.route.policy = .refuse ∧
      t.entry.channel.handle.route.depth ≤ ep.bounds.submission := by
  obtain ⟨x, sel, ch, eq, _⟩ := resolved_binding _ _ _ lookup
  unfold provisionPull at run
  simp only [Bind.bind, Except.bind, pure, Except.pure] at run
  split at run
  · split at run
    · contradiction
    rename_i ok
    cases run
    simp only [Bool.or_eq_true, Bool.not_eq_true, not_or] at ok
    have pos : bs.all (fun x => 0 < x.work && x.work < Routes.u64Limit) = true := by
      cases hs : bs.all (fun x => 0 < x.work && x.work < Routes.u64Limit) with
      | true => rfl
      | false => simp [hs] at ok
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at pos
    have mem : x ∈ bs := List.mem_of_find?_eq_some sel
    have pull := t.entry.allowed
    rw [ch] at pull
    have fit : bs.all (fun y =>
        !y.channel.checkPull.isOk || y.queueFits ep.bounds.submission) = true := by
      simpa using ok.2
    have row := List.all_eq_true.mp fit x mem
    simp [BoundChannel.checkPull, pull, PullBinding.queueFits, Except.isOk, Except.toBool] at row
    rw [eq, ch]
    exact ⟨pos x mem, row⟩
  · contradiction

/-- Initial provisioning enforces the declared positive width-bounded budget on every row. -/
theorem provisionPull_work (ep : EndpointProvision) (bs : List PullBinding) (rx : PullReceiver)
    (run : provisionPull ep bs = .ok rx) (r : Nat) (t : PullTicket)
    (lookup : rx.resolve r = .ok t) : 0 < t.work ∧ t.work < Routes.u64Limit :=
  (provisionPull_settings ep bs rx run r t lookup).1

/-- The populated tenure includes the terminal accounting window after n has ended. -/
private def populated (c : Owner) : Prop :=
  c.phase ≠ .free ∧ c.phase ≠ .debited ∧ c.phase ≠ .reserved ∧ c.phase ≠ .pinned ∧
    c.phase ≠ .done

private def retains (c d : Owner) : Prop :=
  d.identity = c.identity ∧ d.route = c.route ∧ d.tenure = c.tenure

private theorem owner_moves (b q : Bank) (v : Event) (c : Owner)
    (run : localStep b v c = some q ∨ ∃ e,
      (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    ∃ d, q.cells = b.cells.set v.cell d ∧ (populated c → retains c d) := by
  rcases run with h | ⟨e, h⟩
  · simp only [localStep, guard, Bind.bind, Option.bind, pure] at h
    repeat' first | contradiction | split at h | dsimp at h
    all_goals
      cases h
      refine ⟨_, rfl, ?_⟩
      first | exact fun _ => ⟨rfl, rfl, rfl⟩ | simp_all [populated]
  · cases pop : acquireSample b v c e with
    | some a =>
      simp only [pop, Option.orElse_some, Option.some.injEq] at h
      subst a
      simp only [acquireSample, guard, Bind.bind, Option.bind, pure] at pop
      repeat' first | contradiction | split at pop | dsimp at pop
      all_goals
        cases pop
        refine ⟨_, rfl, ?_⟩
        first | exact fun _ => ⟨rfl, rfl, rfl⟩ | simp_all [populated]
    | none =>
      simp only [pop, Option.orElse_none, workerStep, guard, Bind.bind, Option.bind, pure] at h
      repeat' first | contradiction | split at h | dsimp at h
      all_goals cases h; exact ⟨_, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- No raw transition from populated pop up to and including publication of DONE can
change the sample ID, incarnation, route or tenure. This includes unrelated endpoint
replacement between decrement and DONE, without relying on the successor validity test. -/
theorem populated_identity_fixed (b q : Bank) (v : Event) (i : Nat) (c : Owner)
    (cell : b.cells[i]? = some c)
    (live : c.phase ≠ .free ∧ c.phase ≠ .debited ∧ c.phase ≠ .reserved ∧
      c.phase ≠ .pinned ∧ c.phase ≠ .done)
    (run : propose b v = some q) :
    ∃ d, q.cells[i]? = some d ∧ d.identity = c.identity ∧
      d.route = c.route ∧ d.tenure = c.tenure := by
  have changeCell : ∀ old, b.cells[v.cell]? = some old →
      (∃ d, q.cells = b.cells.set v.cell d ∧ (populated old → retains old d)) →
      ∃ d, q.cells[i]? = some d ∧ retains c d := by
    rintro old src ⟨d, update, keep⟩
    rw [update]
    by_cases same : v.cell = i
    · rw [same, List.getElem?_set_self (List.getElem?_eq_some_iff.mp cell).1]
      rw [same, cell] at src
      cases src
      exact ⟨d, rfl, keep live⟩
    · rw [List.getElem?_set_ne same]
      exact ⟨c, cell, rfl, rfl, rfl⟩
  rcases propose_cases _ _ _ run with ⟨old, src, localRun⟩ | ⟨e, _, _, remote⟩
  · exact changeCell old src (owner_moves _ _ _ _ (.inl localRun))
  rcases remote with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨old, src, h⟩
  · exact ⟨c, cell, rfl, rfl, rfl⟩
  · exact ⟨c, cell, rfl, rfl, rfl⟩
  · split <;> exact ⟨c, cell, rfl, rfl, rfl⟩
  · exact changeCell old src (owner_moves _ _ _ _ (.inr ⟨e, h⟩))

/-- Release, disarm, decrement and DONE have distinct effects on a single populated cell. -/
theorem disarm_then_decrement (b : Bank) (i id : Nat) (l : Lease) (route : Option Nat)
    (c : Owner) (e : Endpoint) (identity : c.identity = some (id, l, route))
    (pin : c.pin = some l) (released : c.phase = .released) :
    let inert := { c with phase := Phase.inert }
    let after := { c with phase := Phase.decremented, pin := none }
    c.lease = some l ∧ c.sample = some id ∧
    workerStep b ⟨.worker i c.tenure, .disarm, i, l, none⟩ c e = some (setOwner b i inert) ∧
    inert.lease = none ∧ inert.sample = none ∧ inert.pin = some l ∧
    workerStep (setOwner b i inert) ⟨.worker i c.tenure, .decrement, i, l, none⟩ inert e =
      some (setOwner (setOwner b i inert) i after) ∧
    after.pin = none ∧ after.identity = some (id, l, route) ∧ charged after = true := by
  simp [workerStep, guard, Owner.lease, Owner.sample, Owner.liveRecord, charged,
    identity, pin, released]

end UPProtocol.Profile.Transport.ReturnBank
