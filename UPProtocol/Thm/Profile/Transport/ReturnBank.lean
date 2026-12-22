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
  `route_charges_partition` (eval-02 T10, eval-05 E05-08).
* `retire_blocked_at_capacity`, `raw_retired_limit_preserved`, `raw_retired_limit_history`,
  `history_retired_bound` (eval-02 T04).
* `pullCall_valid`, `pullCall_entry_exhaustion`, `pullCall_route_exhaustion`,
  `pullCall_refusal_advances`, `exhaustion_distinct` (eval-02 T11).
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

/--  empty removal rolls back credit, reservation and pin, with no completion. -/
theorem empty_pop :
    let es := [Action.debit, .reserve, .pin, .pop].map fun a =>
      ({ actor := .transport, action := a, cell := 0, endpoint := ⟨0, 0⟩ } : Event)
    let b := es.foldl step (initial 1 1)
    b.next = 1 ∧ b.debits = 0 ∧ pins b ⟨0, 0⟩ = 0 ∧ b.repayments = [] ∧
      b.cells[0]? = some ({} : Owner) := by decide +kernel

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
    (working : c.phase = .producing) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncommittedQuiescent) i l none) c e =
      some (setEndpoint (setOwner b i
        { c with phase := .fault, faults := [.uncommittedQuiescent] })
        l.endpoint { e with producer := .free }) := by
  simp [workerStep, faultCoherent, guard, working, pin, grant, clean]

/-- An ambiguous fault preserves the producer grant and pending sample. -/
theorem uncertain_retains (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncertain) i l none) c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  cases e
  dsimp at grant
  simp [workerStep, faultCoherent, guard, working, pin, grant, clean]

/-- A lost response after the physical store leaves the endpoint exactly as observed,
including any intervening collection. The worker keeps its live record and exact grant. -/
theorem lost_confirmation (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (stored : c.phase = .committed) (pin : c.pin = some l)
    (grant : e.producer = .granted i) (clean : c.faults = []) :
    workerStep b (Event.mk (.worker i c.tenure) (.fault .uncertain) i l none) c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  simp [workerStep, faultCoherent, guard, stored, pin, grant, clean]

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
  change valid a = true
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, roles, balance, eq, actEq, retEq, routeEq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ledger, ?_⟩, ?_⟩, part⟩, actOk⟩, retOk⟩, rbOk⟩, attrPres attrOk⟩, limit⟩,
    perm.symm.nodup unique⟩, paid⟩, ⟨ctrl, ?_⟩, newOcc⟩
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
        e.incoming.length < b.bounds.submission ∧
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
              simp only [acceptsArrival, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
              exact Or.inl ⟨beq_iff_eq.mp hArr, h1.1.1, h1.1.2, h1.2.1.1, room, run.symm⟩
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

private theorem commitStep_valid (b q : Bank) (v : Event) (run : commitStep b v = some q) :
    valid q = true := by
  unfold commitStep at run
  split at run
  · split at run
    · cases run; assumption
    · cases run
  · cases run

private theorem guard_some_iff (c : Bool) (u : Unit) :
    ((if c = true then some () else failure) = some u) ↔ c = true := by
  cases c <;> simp [failure]

private theorem receiveHead_valid (b : Bank) (i : Nat) (l : Lease) (t : Nat)
    (fetch : Nat → Frame) (res : Option Message) (q : Bank)
    (run : receiveHead b i l t fetch = some (res, q)) : valid q = true := by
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
    propose b v = some q := by
  unfold commitStep at run
  split at run
  · split at run
    · cases run; assumption
    · contradiction
  · contradiction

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
    a.debits = b.debits ∧ a.refusals = b.refusals ∧ routeUsed a r = routeUsed b r := by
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
        (fun y => charged y && y.route == some r) cell (by simp [charged, phase, owner]; rfl)⟩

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
    obtain ⟨eq, debit, refusals, count⟩ :=
      populated_pop b q i l c d id r cell facts.1.1 facts.1.2 facts.2 pop hd body
    cases dec : Iceoryx2.receive t.entry (fetch id) with
    | ok msg =>
      simp only [dec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨_, _, rfl, rfl⟩ := rest
      refine ⟨debit, count, t, d, id, rfl, hd, ?_⟩
      simp [eq, facts.1.2, facts.2, Owner.lease, Owner.liveRecord, refusals]
    | error why =>
      simp only [dec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at rest
      obtain ⟨_, _, rfl, rfl⟩ := rest
      let ready := { d with phase := Phase.ready }
      have same := filter_set_same q.cells i d ready
        (fun x => charged x && x.route == some r) hd (by simp [charged, ready, eq]; rfl)
      refine ⟨debit, same.trans count, t, ready, id, rfl, ?_, ?_⟩
      · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hd).1
      · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, why, ?_, dec⟩ <;>
          simp [ready, eq, facts.1.2, facts.2, Owner.lease, Owner.liveRecord, refusals,
            setOwner]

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

/-- An older retiring publisher wins even against a lower index with two newer arrivals.
An older tag on a different route and an even older sealed endpoint are ineligible. -/
theorem selectRoute_handoff_regression :
    let b := { provision 2 3 ⟨3,3,3⟩ with endpoints :=
      [{ incoming := [(4, some 7), (5, some 7)] },
       { membership := .retiredOpen, incarnation := 9, incoming := [(1, some 8), (2, some 7)] },
       { membership := .sealed, incoming := [(0, some 7)] }] }
    selectRoute b 7 = some ⟨1, 9⟩ ∧ selectRoute b 8 = some ⟨1, 9⟩ ∧
      selectRoute b 6 = none := by decide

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
          have same := (reserve_effect _ _ _ _ res).1
          split
          · rename_i sel
            unfold selectRoute at sel
            rw [same] at sel
            simp [traceOK, v, selectRoute, sel]
          · split
            · simp [traceOK, v]
            · split
              · simp [traceOK, v]
              · rename_i _ _ run
                obtain ⟨_, _, _, _, _, _, cell, _, _, _, _, body, _⟩ :=
                  receiveHead_effect _ _ _ _ _ _ _ run
                simp [traceOK, receiveHead_valid _ _ _ _ _ _ _ run, cell, body]
              · rename_i _ run
                simp [traceOK, receiveHead_valid _ _ _ _ _ _ _ run]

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
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at rest
  all_goals obtain ⟨_, _, rfl, rfl⟩ := rest; exact fixed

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

/-- Fixture route for the call-level pull checks (route number 7). -/
private def pullRoute : Route :=
  { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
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
private def channelFor (r : Nat) (delivery : Delivery := .pull)
    (methods : List Delivery := [.pull]) (depth : Nat := pullRoute.depth) :
    Option BoundChannel := do
  let ph ← Routes.admitProfileRoute .receive { pullRoute with number := r, delivery, depth }
    { storage := .zeroCopy, methods }
  let decode := fun bytes => if bytes == [0] then none else pullDecode bytes
  (BoundChannel.bind ph pullLimits decode).toOption

private def setup (h active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
    aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }

private def receiver (h active : Nat) (budgets : List (Nat × Nat)) (work : Nat) :
    Option PullReceiver := do
  let bindings ← budgets.mapM fun p => do
    let ch ← channelFor p.1
    return (⟨ch, work⟩ : PullBinding)
  (provisionPull (setup h active budgets) bindings).toOption

private def arrival (j : Nat := 0) (r : Nat := 7) : Event :=
  { actor := .transport, action := .arrive, endpoint := ⟨j, 0⟩, route := some r }

private def queued (h work : Nat) (budgets : List (Nat × Nat)) (n : Nat) :
    Option PullReceiver := do
  let rx ← receiver h 1 budgets work
  return (List.replicate n (arrival 0)).foldl PullReceiver.step rx

private def delivered : Except UCode (Option Message) → Bool
  | .ok (some _) => true
  | _ => false

private def isEmptyResult : Except UCode (Option Message) → Bool
  | .ok none => true
  | _ => false

private def errorIs (k : UCode) : Except UCode (Option Message) → Bool
  | .error code => code == k
  | _ => false

private def queuedIds (b : Bank) (i : Nat := 0) : List Nat :=
  (b.endpoints[i]?.map (fun e => e.incoming.map Prod.fst)).getD []

/-- Identical bytes in two successive calls still yield two distinct outstanding owners. -/
theorem pullCallOwned_identical_frames :
    ((queued 2 1 [(7, 2)] 2).any fun rx =>
      let (one, a) := pullCallOwned rx 7 (pullFetch 0)
      let (two, b) := pullCallOwned a 7 (pullFetch 0)
      match one, two with
      | .delivered i n first l m, .delivered j k second u v =>
        m == v && i != j && n != k && l == u && first == 0 && second == 1 &&
          b.bank.cells[i]?.any (fun x => x.tenure == n && x.lease == some l) &&
          b.bank.cells[j]?.any (fun x => x.tenure == k && x.lease == some u)
      | _, _ => false) = true := by decide +kernel

private def worker (i tenure : Nat) (action : Action) : Event :=
  { actor := .worker i tenure, action, cell := i }

private def workSteps (rx : PullReceiver) (i : Nat) (steps : List Action) : PullReceiver :=
  let tenure := (rx.bank.cells[i]?.map Owner.tenure).getD 0
  (steps.map (worker i tenure)).foldl PullReceiver.step rx

private def produce : List Action := [.claim, .request, .arbitrate, .grant, .acquire]

private def finish : List Action := [.commit, .finish, .release, .disarm, .decrement, .done]

private def releaseCell (rx : PullReceiver) (i : Nat) : PullReceiver :=
  workSteps rx i (produce ++ finish)

-- Operational observations exclude only the function-valued table. Its exact equality
-- is separately proved for the deployed call and every raw protocol proposal.
private def ledger (b : Bank) :=
  (b.capacity, b.slots, b.activeLimit, b.extraLimit, b.routeBudgets, b.bounds, b.reserved,
    b.refusals, b.cells, b.endpoints, b.next, b.debits, b.arrivals, b.origins, b.archived,
    b.repayments)

private def deniedMethod (methods : List Delivery) (code : UCode) : Bool :=
  (channelFor 7 .retained methods).any fun ch =>
    (provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 1⟩]).toOption.any fun start =>
      let rx := start.step (arrival 0)
      let out := pullCall rx 7 (pullFetch 0)
      errorIs code out.1 && ledger out.2.bank == ledger rx.bank &&
        ledger rx.bank == ledger start.bank &&
        (pullTrace rx 7 (pullFetch 0)).examined == 0

#guard deniedMethod [.retained] .unimplemented
#guard deniedMethod [.pull, .retained] .failedPrecondition
#guard (Routes.admitProfileRoute .receive { pullRoute with zeroLength := false }
  { storage := .zeroCopy, zeroLength := false }).isNone
#guard (channelFor 7).any fun ch =>
  (BoundChannel.bind ch.profile { pullLimits with payload := 1 } ch.decode).isOk == false &&
  !(provisionPull (setup 1 1 [(8, 1)]) [⟨ch, 1⟩]).isOk &&
  !(provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 0⟩]).isOk
#guard !(provisionEndpoints (setup 1 1 [])).isOk

/-- A wrong route cannot consume the last owner. Correct evidence delivers the queued ID. -/
theorem failed_then_retry :
    (queued 1 1 [(7, 1)] 1).any (fun rx =>
      let (err, a) := pullCall rx 8 (pullFetch 0)
      let (result, b) := pullCall a 7 (pullFetch 0)
      errorIs .notFound err && ledger a.bank == ledger rx.bank && a.bank.debits == 0 &&
        routeUsed a.bank 7 == 0 && pins a.bank ⟨0, 0⟩ == 0 && queuedIds a.bank 0 == [0] &&
        delivered result && used b.bank == 1 && routeUsed b.bank 7 == 1 &&
        leaseValid b.bank 0 ⟨0, 0⟩ && queuedIds b.bank 0 == []) = true := by
  decide +kernel

private def sc8 (work : Nat) : Bool :=
  (queued 1 work [(7, 1)] 2).any fun rx =>
    let t := pullTrace rx 7 (pullFetch 1)
    let (o, a) := pullCall rx 7 (pullFetch 1)
    let next := pullCall a 7 (pullFetch 0)
    (if work == 1 then t.stop == .workLimit && isEmptyResult o
      else t.stop == .hExhausted && errorIs .resourceExhausted o) &&
      t.examined == 1 && a.bank.refusals.length == 1 && queuedIds a.bank 0 == [1] &&
      a.bank.debits == 1 && routeUsed a.bank 7 == 1 && a.bank.next == 3 &&
      errorIs .resourceExhausted next.1 && ledger next.2.bank == ledger a.bank

/-- Work precedence and the positive residual control both preserve the successor. -/
theorem sc8_public_results : sc8 1 = true ∧ sc8 2 = true := by decide +kernel

private def elementFrame : Frame := { admittedFrame with region := [0, 8] }

private def crossConnection (retired element : Bool) (work : Nat) : Bool :=
  (receiver 2 2 [(7, 2)] work).any fun start =>
    let first := start.step (arrival 0)
    let drained := if retired then first.step { actor := .transport, action := .retire } else first
    let rx := drained.step (arrival 1)
    let fetch := fun id => if id == 0 then
        (if element then elementFrame else refusedFrame) else admittedFrame
    let t := pullTrace rx 7 fetch
    let (o, q) := pullCall rx 7 fetch
    let cause := match q.bank.refusals with
      | [(0, 7, .binding _)] => !element
      | [(0, 7, .element _)] => element
      | _ => false
    valid q.bank && cause && leaseValid q.bank 0 ⟨0, 0⟩ && queuedIds q.bank 0 == [] &&
      retiredCount q.bank == (if retired then 1 else 0) &&
      (if work == 1 then isEmptyResult o && t.examined == 1 && queuedIds q.bank 1 == [1]
       else delivered o && t.examined == 2 && queuedIds q.bank 1 == [] &&
         leaseValid q.bank 1 ⟨1, 0⟩ && routeUsed q.bank 7 == 2)

#guard crossConnection false false 2 && crossConnection true true 2
#guard crossConnection true false 2 && crossConnection false true 2
#guard crossConnection true true 1 && crossConnection false false 1

-- T11. The refusal and the delivered successor use the same prepared route.
#guard (queued 2 2 [(7, 2)] 2).any fun rx => delivered (pullCall rx 7 (pullFetch 1)).1
#guard (queued 1 3 [(7, 1)] 2).any fun rx =>
  (pullTrace rx 7 (pullFetch 1)).stop == .hExhausted
#guard (queued 2 1 [(7, 2)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  t.stop == .workLimit && queuedIds t.bank 0 == [1] && hCredit t.bank
#guard (queued 2 2 [(7, 2)] 0).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 0)
  t.stop == .empty && t.examined == 0 && ledger t.bank == ledger rx.bank

-- An unrelated route cannot consume a queued sample even with the same source and codec.
#guard (queued 2 3 [(7, 1), (8, 1)] 2).any fun rx =>
  let t := pullTrace rx 7 (pullFetch 1)
  let a := (pullCall rx 7 (pullFetch 1)).2
  let (o, b) := pullCall a 8 (pullFetch 0)
  t.stop == .routeExhausted && hCredit a.bank && routeCredit a.bank 8 &&
    isEmptyResult o && ledger b.bank == ledger a.bank && queuedIds a.bank 0 == [1] &&
    (propose rx.bank (arrival 0 9)).isNone &&
    (propose rx.bank { actor := .transport, action := .arrive }).isNone

-- A route-specific FIFO can drain its own traffic behind another route's head.
#guard (receiver 2 1 [(7, 1), (8, 1)] 2).any fun start =>
  let rx := (start.step (arrival 0)).step (arrival 0 8)
  let (o8, a) := pullCall rx 8 (pullFetch 0)
  let (o7, b) := pullCall a 7 (pullFetch 0)
  queuedIds a.bank 0 == [0] && delivered o8 && delivered o7 && routeAttributed b.bank &&
    routeUsed b.bank 7 == 1 && routeUsed b.bank 8 == 1 && used b.bank == 2

-- A valid precharged pin at equality is usable without a second credit.
#guard (queued 1 1 [(7, 1)] 1).any fun rx =>
  (rx.resolve 7).toOption.any fun t =>
    (reserveOwner rx.bank 0 7).any fun a =>
      (acquireOwner a 0 ⟨0, 0⟩).any fun b =>
        (receiveHead b 0 ⟨0, 0⟩ t.entry.channel.handle.route.number (pullFetch 0)).any fun (m, q) =>
          valid b && !leaseValid b 0 ⟨0, 0⟩ && pins b ⟨0, 0⟩ == 1 &&
          (b.cells[0]?.bind Owner.identity).isNone && routeUsed b 7 == 1 &&
          m.isSome && q.debits == 1 && routeUsed q 7 == 1 && leaseValid q 0 ⟨0, 0⟩

#guard (queued 2 1 [(7, 1), (8, 1)] 1).any fun rx =>
  outcome rx.bank { actor := .transport, action := .debit } == .disabled &&
    (rx.resolve 7).toOption.any fun t =>
      (reserveOwner rx.bank 0 8).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).isNone &&
        (receiveHead a 0 ⟨0, 0⟩ t.entry.channel.handle.route.number (pullFetch 0)).isNone &&
        (propose a { actor := .transport, action := .pop }).isNone
-- T04 P08: with A = 1, E = 2, H = 1, retired membership never exceeds E; the third retirement is
-- refused at bounded preflight and nothing is retired.
/-- P08 provisioning: `A = 1`, `E = 2`, `H = 1`. -/
private def p08 : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 2, routeBudgets := [(7, 1)], aggregateH := 1,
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

/-- T can reclaim DONE without an examination or another repayment. The second sample
is delivered on a new tenure under exactly the original receiver configuration. -/
theorem r04_done_reclaimed_delivers_second_sample :
    (queued 1 1 [(7, 1)] 2).any (fun rx =>
      let t := pullTrace rx 7 (pullFetch 1)
      let a := (pullCall rx 7 (pullFetch 1)).2
      let done := releaseCell a 0
      let (o, after) := pullCall done 7 (pullFetch 1)
      let zero := (done.resolve 7).toOption.any fun ticket =>
        let z := Nat.repeat (advance ticket (pullFetch 1)) 0 ⟨.workLimit, done.bank, 0⟩
        z.stop == .workLimit && ledger z.bank == ledger done.bank && z.examined == 0
      t.stop == .workLimit && valid done.bank && hCredit done.bank && routeCredit done.bank 7 &&
        freeCell done.bank == none && doneCell done.bank == some 0 &&
        done.bank.repayments == [2] && zero && delivered o && valid after.bank &&
        after.bank.repayments == [2] && after.bank.debits == 1 && used after.bank == 1 &&
        routeUsed after.bank 7 == 1 && (a.bank.cells[0]?.map Owner.tenure) == some 2 &&
        (after.bank.cells[0]?.map Owner.tenure) == some 3) = true := by
  decide +kernel

private def twoReady : Option PullReceiver := do
  let rx ← queued 2 2 [(7, 2)] 2
  let a := (pullCall rx 7 (pullFetch 2)).2
  guard (a.bank.refusals.length == 2 && used a.bank == 2)
  return a

-- With no FREE cells, two reclaims surround the physical refusal and valid successor.
private def reclaimBoth : Bool := twoReady.any fun a =>
  let done := releaseCell (releaseCell a 0) 1
  let collected := { actor := Actor.publisher, action := Action.collect : Event }
  let rx := (((done.step collected).step collected).step (arrival 0)).step (arrival 0)
  let t := pullTrace rx 7 (pullFetch 5)
  freeCell rx.bank == none && doneCell rx.bank == some 0 &&
    rx.bank.repayments == [3, 2] && queuedIds rx.bank 0 == [4, 5] && t.examined == 2 &&
    delivered t.stop.publicResult && t.bank.repayments == [3, 2] &&
    (t.bank.cells.map Owner.phase) == [.ready, .live] &&
    t.bank.refusals.map Prod.fst == [4, 1, 0] && routeUsed t.bank 7 == 2

/-- Reclaim both completed cells around one refusal and a successful second pop. -/
theorem two_reclaims : reclaimBoth = true := by decide +kernel

private def collectDenied (rx : PullReceiver) (state : Membership) : Bool :=
  (rx.bank.endpoints[0]?.map Endpoint.membership) == some state &&
    (propose rx.bank { actor := .transport, action := .collect }).isNone &&
    (propose rx.bank { actor := .publisher, action := .collect }).isNone

private def manage (rx : PullReceiver) (action : Action) : PullReceiver :=
  rx.step { actor := .manager ⟨0, 0⟩, action }

private def retirement (rx : PullReceiver) : PullReceiver :=
  [.retire, .seal, .detach].foldl (fun q action => q.step { actor := .transport, action }) rx

private def lifetime : Bool :=
  (queued 1 1 [(7, 1)] 1).any fun rx =>
    let a := (pullCall rx 7 (pullFetch 1)).2
    let c := workSteps a 0 (produce ++ [.commit])
    let released := workSteps c 0 [.finish, .release]
    let inert := workSteps released 0 [.disarm]
    let dec := workSteps inert 0 [.decrement]
    let detached := retirement dec
    let destroying := manage detached .destroy
    let failed := manage destroying .failed
    let ack := manage destroying .acknowledge
    let replaced := ack.step { actor := .transport, action := .replace }
    let done := workSteps replaced 0 [.done]
    let stable := [a, c, released, inert, dec, detached, destroying, failed, ack, replaced, done]
    let l : Lease := ⟨0, 0⟩
    stable.all (fun s =>
      valid s.bank && (s.bank.cells[0]?.bind Owner.identity) == some (0, l, some 7)) &&
    [a, c, released].all (fun s => leaseValid s.bank 0 l && pins s.bank l == 1 &&
      (s.bank.cells[0]?.bind Owner.sample) == some 0) &&
    (c.bank.cells[0]?.bind Owner.custody).isNone &&
    (c.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    (c.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (released.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    !leaseValid inert.bank 0 l && (inert.bank.cells[0]?.bind Owner.sample).isNone &&
    pins inert.bank l == 1 && pins dec.bank l == 0 && routeUsed dec.bank 7 == 1 &&
    collectDenied detached .detached && collectDenied destroying .destroying &&
    collectDenied failed .failed && collectDenied ack .acknowledged &&
    (propose failed.bank { actor := .transport, action := .replace }).isNone &&
    (failed.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    ack.bank.archived == [0] && (ack.bank.endpoints[0]?.map Endpoint.returned) == some [] &&
    (replaced.bank.endpoints[0]?.map Endpoint.incarnation) == some 1 &&
    (propose replaced.bank (arrival 0)).isNone && routeUsed replaced.bank 7 == 1 &&
    done.bank.archived == [0] && done.bank.repayments == [1] && done.bank.debits == 0 &&
    (done.bank.cells[0]?.map Owner.phase) == some .done &&
    (propose done.bank (worker 0 1 .done)).isNone

/-- The old worker can publish DONE after the manager has archived its outstanding ID and
T has replaced that slot. All three destruction states exclude stale collection. -/
theorem replacement_lifetime : lifetime = true := by decide +kernel

private def faultCheck : Bool :=
  twoReady.any fun a =>
    let producing := workSteps a 0 produce
    let fault := fun why => workSteps producing 0 [.fault why]
    let ambiguous := fault .uncertain
    let rollback := fault .uncommittedQuiescent
    let free := fun (rx : PullReceiver) (p : Producer) =>
      rx.bank.endpoints[0]?.any fun e =>
        let forged := setEndpoint rx.bank 0 { e with producer := p }
        !disciplined forged && !valid forged
    let second := workSteps rollback 1 (produce ++ [.commit])
    let held := workSteps ambiguous 1 produce
    [ambiguous, rollback].all (fun rx =>
      valid rx.bank && leaseValid rx.bank 0 ⟨0, 0⟩ && pins rx.bank ⟨0, 0⟩ == 2 &&
      (rx.bank.cells[0]?.map Owner.phase) == some .fault &&
      (rx.bank.cells[0]?.bind Owner.custody) == some 0 && used rx.bank == 2 &&
      routeUsed rx.bank 7 == 2 && (propose rx.bank (worker 0 2 .commit)).isNone &&
      (propose rx.bank (worker 0 2 (.fault .uncertain))).isNone) &&
    (ambiguous.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (rollback.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    free ambiguous .free && free ambiguous (.granted 1) && free rollback (.granted 0) &&
    (held.bank.cells[1]?.map Owner.phase) == some .requested &&
    (held.bank.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    valid second.bank && (second.bank.cells[1]?.map Owner.phase) == some .committed &&
    (second.bank.endpoints[0]?.map Endpoint.returned) == some [1]

/-- The uncertain worker retains its grant. Only proved rollback enables the second commit. -/
theorem fault_grant_controls : faultCheck = true := by decide +kernel

-- The same route and bytes can have two different installed decoders. Neither a foreign
-- channel nor a foreign work bound can be supplied at the low-level pinned operation.
private def decoderIsolation : Bool :=
  (channelFor 7).any fun ch =>
    let bind := fun (channel : BoundChannel) =>
      (provisionPull (setup 1 1 [(7, 1)]) [⟨channel, 1⟩]).toOption
    let read := fun (rx : PullReceiver) => do
      let a ← reserveOwner (rx.step (arrival 0)).bank 0 7
      let b ← acquireOwner a 0 ⟨0, 0⟩
      receiveHead b 0 ⟨0, 0⟩ 7 (pullFetch 0)
    (bind ch).any fun yes =>
      (bind { ch with decode := fun _ => none }).any fun no =>
        (read yes).any (fun (m, a) => m.isSome && a.refusals.isEmpty) &&
        (read no).any (fun (m, a) => m.isNone && a.refusals.length == 1) &&
        delivered (pullCall (yes.step (arrival 0)) 7 (pullFetch 0)).1 &&
        isEmptyResult (pullCall (no.step (arrival 0)) 7 (pullFetch 0)).1

#guard decoderIsolation

-- Tamper with only the queued label, then only the populated debit, keeping the same IDs.
#guard (queued 2 2 [(7, 1), (8, 1)] 1).any fun rx =>
  rx.bank.endpoints[0]?.any fun e =>
    let wrong := setEndpoint rx.bank 0 { e with incoming := [(0, some 8)] }
    let a := (pullCall rx 7 (pullFetch 0)).2.bank
    a.cells[0]?.any fun c =>
      let relabeled := setOwner a 0 { c with route := some 8 }
      !routeAttributed wrong && !valid wrong && !routeAttributed relabeled && !valid relabeled

-- Manager-only H=0 retains its separate setup path. Storage is independently width checked.
#guard (Routes.checkSetupEnvelope (Routes.zeroHManagerEnvelope 2 2)).isNone
#guard diagnoseEnvelope 0 2 ⟨1, 2, 2⟩ 0 0 == some (.insufficientSubmissionStorage 0 2)
#guard diagnoseEnvelope 0 2 ⟨1, 2, 2⟩ 2 4 == none
#guard diagnoseEnvelope 1 3 ⟨1, 2, 2⟩ (2^64) 6 == some .widthOverflow


-- A valid sender binding alone cannot authorize even a physically correct receive.
#guard (Routes.admitProfileRoute .sendOnly pullRoute { storage := .zeroCopy }).any fun ph =>
  (BoundChannel.bind ph pullLimits pullDecode).toOption.any fun ch =>
    (provisionPull (setup 1 1 [(7, 1)]) [⟨ch, 2⟩]).toOption.any fun start =>
      let rx := start.step (arrival 0)
      let (o, q) := pullCall rx 7 (pullFetch 0)
      errorIs .failedPrecondition o && ledger rx.bank == ledger q.bank &&
        ledger rx.bank == ledger start.bank && queuedIds q.bank 0 == [] &&
        !leaseValid rx.bank 0 ⟨0, 0⟩

-- Collection and destruction each consume only their own disjoint suffix.
private def archiveSuffix : Bool := twoReady.any fun rx =>
  let done := releaseCell (releaseCell rx 0) 1
  let one := done.step { actor := .publisher, action := .collect }
  let manager := manage (retirement one) .destroy
  let ack := manage manager .acknowledge
  let next := ack.step { actor := .transport, action := .replace }
  (propose done.bank { actor := .transport, action := .collect }).isNone &&
    one.bank.archived == [0] && (one.bank.endpoints[0]?.map Endpoint.returned) == some [1] &&
    ack.bank.archived == [1, 0] && next.bank.archived == [1, 0] && valid next.bank &&
    (propose next.bank { actor := .publisher, action := .collect }).isNone


/-- Publication and successful destruction archive disjoint samples exactly once. -/
theorem archive_suffix_once : archiveSuffix = true := by decide +kernel

private def transportEvent (action : Action) (i j : Nat) : Event :=
  { actor := .transport, action, cell := i, endpoint := ⟨j, 0⟩ }

/-- Both forks spend the same last credit. Slot 0 is retired with a faulted producer
and a queued successor on route 17. Only slot 1 can supply route 19. -/
theorem route_pin_forks :
    (provisionEndpoints (setup 2 2 [(17, 1), (19, 1)])).toOption.any (fun initialBank =>
      let b := [arrival 0 17, arrival 0 17, transportEvent .retire 0 0, arrival 1 19].foldl
        step initialBank
      (reserveOwner b 0 17).any fun first =>
        let live := [transportEvent .pin 0 0, transportEvent .pop 0 0].foldl step first
        let ready := step live { actor := .holder 0, action := .drop }
        let held := ((produce ++ [Action.fault .uncertain]).map (worker 0 3)).foldl step ready
        (reserveOwner held 1 19).any fun reserved =>
          let wrong := transportEvent .pin 1 0
          let denied := step reserved wrong
          let cancelled := step denied (transportEvent .cancel 1 0)
          let right := step reserved (transportEvent .pin 1 1)
          let popped := step right (transportEvent .pop 1 1)
          valid reserved && !hCredit reserved && !routeCredit reserved 17 &&
          selectRoute reserved 19 == some ⟨1, 0⟩ && retiredCount reserved == 1 &&
          (reserved.cells[0]?.map Owner.faults) == some [.uncertain] &&
          (reserved.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
          outcome reserved wrong == .disabled && ledger denied == ledger reserved &&
          pins denied ⟨0, 0⟩ == 1 && (denied.cells[1]?.map Owner.phase) == some .reserved &&
          ledger cancelled == ledger { held with next := reserved.next } &&
          routeUsed cancelled 19 == 0 && hCredit cancelled && queuedIds cancelled 1 == [2] &&
          valid popped && routeAttributed popped && pins popped ⟨1, 0⟩ == 1 &&
          (popped.cells[1]?.map Owner.phase) == some .live &&
          (popped.cells[1]?.bind Owner.identity) == some (2, ⟨1, 0⟩, some 19) &&
          popped.debits == 2 && routeUsed popped 19 == 1 && queuedIds popped 1 == [] &&
          queuedIds popped 0 == [1] && popped.endpoints[0]? == held.endpoints[0]?) = true := by
  decide +kernel

/-- A different tag arriving between an empty pin and pop cannot strand that pin. -/
theorem interleaved_pin_rollback :
    (provisionEndpoints (setup 2 1 [(17, 1), (19, 1)])).toOption.any (fun b =>
      (reserveOwner b 0 19).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).any fun pinned =>
          let changed := step pinned (arrival 0 17)
          let pop := transportEvent .pop 0 0
          let after := step changed pop
          valid changed && pins changed ⟨0, 0⟩ == 1 && outcome changed pop == .applied &&
          queuedIds changed 0 == [1] && changed.endpoints == after.endpoints &&
          after.cells == b.cells && pins after ⟨0, 0⟩ == 0 && after.debits == 0 &&
          routeUsed after 19 == 0 && after.repayments == [] && valid after) = true := by
  decide +kernel

private def queueChannel (r depth : Nat) (policy : Overflow := .refuse)
    (dir : Metadata.Direction := .receive) : Option BoundChannel := do
  let ph ← Routes.admitProfileRoute dir { pullRoute with number := r, depth, policy }
    { storage := .zeroCopy }
  (BoundChannel.bind ph pullLimits pullDecode).toOption

private def queueSetup (q active : Nat) (budgets : List (Nat × Nat)) : EndpointProvision :=
  { setup 2 active budgets with bounds := ⟨q, 4, 4⟩ }

/-- Lookup still reports the method error for the sender. The sole slot remains free
for real traffic, including normal drainage of that traffic through retirement. -/
theorem send_only_cannot_block :
    (queueChannel 17 1 .refuse .sendOnly).any (fun sender =>
      (queueChannel 19 1).any fun receiverChannel =>
        let ep := queueSetup 1 1 [(17, 1), (19, 1)]
        (provisionPull ep [⟨sender, 1⟩, ⟨receiverChannel, 1⟩]).toOption.any fun start =>
          let denied := start.step (arrival 0 17)
          let full := denied.step (arrival 0 19)
          let (err, unchanged) := pullCall full 17 (pullFetch 0)
          let retired := unchanged.step (transportEvent .retire 0 0)
          let (msg, live) := pullCall retired 19 (pullFetch 0)
          let ready := live.step { actor := .holder 0, action := .drop }
          let sealed := (releaseCell ready 0).step (transportEvent .seal 0 0)
          outcome start.bank (arrival 0 17) == .disabled &&
          ledger denied.bank == ledger start.bank &&
          full.bank.arrivals == [0] && queuedIds full.bank 0 == [0] &&
          errorIs .failedPrecondition err && ledger unchanged.bank == ledger full.bank &&
          delivered msg && queuedIds live.bank 0 == [] && routeUsed live.bank 19 == 1 &&
          routeUsed live.bank 17 == 0 && leaseValid live.bank 0 ⟨0, 0⟩ &&
          valid sealed.bank && (sealed.bank.endpoints[0]?.map Endpoint.membership) ==
            some .sealed) = true := by
  decide +kernel

private def rejectedSetting (ep : EndpointProvision) (ch : BoundChannel) : Bool :=
  ch.checkPull.isOk && match provisionPull ep [⟨ch, 1⟩] with
    | .error .invalidArgument => true
    | _ => false

/-- An admitted eviction channel cannot silently become refuse-newest. A deeper FIFO
cannot use an undersized connection. At equal depth, spare publisher room does not let
an arrival displace the tail retained by a one-examination call. -/
theorem queue_settings_and_tail :
    (queueChannel 17 2 .evict).any (fun evict =>
      (queueChannel 17 2).any fun refuse =>
        let ep := queueSetup 2 1 [(17, 2)]
        rejectedSetting ep evict && rejectedSetting (queueSetup 1 1 [(17, 2)]) refuse &&
        (provisionPull ep [⟨refuse, 1⟩]).toOption.any fun start =>
          let first := arrival 0 17
          let rx := (start.step first).step first
          let t := pullTrace rx 17 (pullFetch 1)
          let (o, a) := pullCall rx 17 (pullFetch 1)
          let full := a.step first
          let denied := full.step first
          let (msg, after) := pullCall denied 17 (pullFetch 1)
          isEmptyResult o && t.examined == 1 && t.stop == .workLimit &&
          queuedIds a.bank 0 == [1] && queuedIds full.bank 0 == [1, 3] &&
          (full.bank.endpoints[0]?.any fun e => occupied full.bank ⟨0, 0⟩ e == 3) &&
          outcome full.bank first == .disabled && ledger denied.bank == ledger full.bank &&
          denied.bank.next == 4 && delivered msg && queuedIds after.bank 0 == [3] &&
          (after.bank.cells[1]?.bind Owner.sample) == some 1 && valid after.bank) = true := by
  decide +kernel

/-- Depth two in a shared Q of three. After a work stop the retained tail leaves
one place for a refill. At depth only another tag may use the spare physical room. -/
theorem smaller_depth_after_bound :
    (queueChannel 17 2).any (fun left =>
      (queueChannel 19 1).any fun right =>
        let ep := queueSetup 3 2 [(17, 1), (19, 1)]
        (provisionPull ep [⟨left, 1⟩, ⟨right, 1⟩]).toOption.any fun start =>
          let rx := (start.step (arrival 0 17)).step (arrival 1 17)
          let t := pullTrace rx 17 (pullFetch 1)
          let (o, a) := pullCall rx 17 (pullFetch 1)
          let full := a.step (arrival 0 17)
          let refused := full.step (arrival 1 17)
          let shared := refused.step (arrival 1 19)
          let (msg, after) := pullCall shared 19 (pullFetch 1)
          t.stop == .workLimit && t.examined == 1 && isEmptyResult o &&
          queuedIds a.bank 1 == [1] && queuedIds full.bank 0 == [3] &&
          outcome full.bank (arrival 1 17) == .disabled &&
          ledger refused.bank == ledger full.bank &&
          queuedIds shared.bank 1 == [1, 4] && outcome shared.bank (arrival 0 19) == .disabled &&
          delivered msg && queuedIds after.bank 1 == [1] && queuedIds after.bank 0 == [3] &&
          valid after.bank) = true := by
  decide +kernel

private def depthReceiver (active : Nat) : Option PullReceiver := do
  let ch ← channelFor 7
  let ep := { setup 4 active [(7, 4)] with bounds := ⟨2, 4, 4⟩ }
  (provisionPull ep [⟨ch, 1⟩]).toOption

/-- After a work stop and refill, retirement preserves both entries. Activating a
replacement publisher cannot mint ID 4. Draining one entry makes one place available. -/
theorem publisher_turnover_depth :
    (depthReceiver 1).any (fun start =>
      let rx := (start.step (arrival 0)).step (arrival 0)
      let (stop, tail) := pullCall rx 7 (pullFetch 1)
      let full := tail.step (arrival 0)
      let retired := full.step (transportEvent .retire 0 0)
      let active := retired.step (transportEvent .activate 0 1)
      let denied := active.step (arrival 1)
      let (first, room) := pullCall denied 7 (pullFetch 1)
      let refill := room.step (arrival 1)
      let (second, last) := pullCall refill 7 (pullFetch 1)
      let (third, empty) := pullCall last 7 (pullFetch 1)
      isEmptyResult stop && queuedIds tail.bank 0 == [1] && queuedIds full.bank 0 == [1, 3] &&
      activeCount active.bank == 1 && retiredCount active.bank == 1 &&
      outcome active.bank (arrival 1) == .disabled && ledger denied.bank == ledger active.bank &&
      denied.bank.next == 4 && queuedIds denied.bank 0 == [1, 3] && queuedIds denied.bank 1 == [] &&
      delivered first && queuedIds room.bank 0 == [3] && queuedIds refill.bank 1 == [5] &&
      routeQueued refill.bank (some 7) == 2 && outcome refill.bank (arrival 1) == .disabled &&
      delivered second && queuedIds last.bank 0 == [] && queuedIds last.bank 1 == [5] &&
      delivered third && routeQueued empty.bank (some 7) == 0 && valid empty.bank) = true := by
  decide +kernel

/-- With two active publishers the second has physical room, but both offers are
disabled. Even an otherwise valid raw ledger with that third ID fails deployment. -/
theorem active_publishers_depth :
    (depthReceiver 2).any (fun start =>
      let full := (start.step (arrival 0)).step (arrival 0)
      let offer := arrival 1
      let denied := (full.step offer).step offer
      let t := pullTrace denied 7 (pullFetch 1)
      let (stop, tail) := pullCall denied 7 (pullFetch 1)
      let (msg, empty) := pullCall tail 7 (pullFetch 1)
      let raw := step { full.bank with bindings := [] } offer
      let over := { raw with bindings := full.bindings }
      outcome full.bank offer == .disabled && ledger denied.bank == ledger full.bank &&
      denied.bank.next == 2 && queuedIds denied.bank 0 == [0, 1] && queuedIds denied.bank 1 == [] &&
      t.stop == .workLimit && t.examined == 1 && isEmptyResult stop && valid tail.bank &&
      queuedIds tail.bank 0 == [1] && queuedIds tail.bank 1 == [] &&
      delivered msg && routeQueued empty.bank (some 7) == 0 && valid empty.bank &&
      valid raw && queuedIds over 1 == [2] && routeQueued over (some 7) == 3 &&
      !routeAttributed over && !valid over) = true := by
  decide +kernel

private def heldAfterStore (b : Bank) : Bool :=
  let l : Lease := ⟨0, 0⟩
  valid b && leaseValid b 0 l && pins b l == 2 && b.debits == 2 && used b == 2 &&
    routeUsed b 7 == 2 && b.repayments == [] && doneCell b == none &&
    (b.cells[0]?.bind Owner.liveRecord) == some (0, l, some 7) &&
    (b.cells[0]?.map Owner.phase) == some .fault &&
    (b.cells[0]?.map Owner.faults) == some [.uncertain] &&
    (b.cells[0]?.bind Owner.custody).isNone &&
    (b.cells[1]?.map Owner.phase) == some .requested &&
    (b.endpoints[0]?.map Endpoint.producer) == some (.granted 0) &&
    (b.endpoints[0]?.map Endpoint.requests) == some [1] &&
    ([Action.commit, .finish, .release, .disarm, .decrement, .done, .fault .uncertain,
      .fault .uncommittedQuiescent].all fun op => (propose b (worker 0 2 op)).isNone) &&
    ([Action.arbitrate, .grant, .acquire, .commit].all fun op =>
      (propose b (worker 1 3 op)).isNone) &&
    (propose b (transportEvent .reclaim 0 0)).isNone

private def lostResponse : Bool :=
  twoReady.any fun a =>
    let first := workSteps a 0 produce
    let waiting := workSteps first 1 [.claim, .request]
    let full := waiting.step (arrival 0)
    let stored := workSteps full 0 [.commit]
    let lose := worker 0 2 (.fault .uncertain)
    let take : Event := { actor := .publisher, action := .collect }
    let fault := stored.step lose
    let collected := fault.step take
    let early := (stored.step take).step lose
    let recycled := collected.step (arrival 0)
    let confirmed := workSteps stored 0 [.finish, .release, .disarm, .decrement, .done]
    let before := full.step lose
    outcome before.bank take == .disabled && (before.bank.cells[0]?.bind Owner.custody) == some 0 &&
    outcome stored.bank (worker 0 2 (.fault .uncommittedQuiescent)) == .disabled &&
    outcome stored.bank lose == .applied && outcome fault.bank take == .applied &&
    (fault.bank.endpoints[0]?.map Endpoint.returned) == some [0] &&
    fault.bank.archived == [] && heldAfterStore fault.bank &&
    outcome fault.bank (arrival 0) == .disabled &&
    ledger early.bank == ledger collected.bank && heldAfterStore collected.bank &&
    collected.bank.archived == [0] && (collected.bank.endpoints[0]?.map Endpoint.returned) ==
      some [] && outcome collected.bank take == .disabled &&
    queuedIds recycled.bank 0 == [4, 5] && heldAfterStore recycled.bank &&
    confirmed.bank.repayments == [2] && confirmed.bank.debits == 1 &&
    (confirmed.bank.endpoints[0]?.map Endpoint.producer) == some .free &&
    (confirmed.bank.cells[0]?.map Owner.phase) == some .done && valid confirmed.bank &&
    (fault.bank.endpoints[0]?.any fun e =>
      let forge := fun p => setEndpoint fault.bank 0 { e with producer := p }
      let requeued := setEndpoint fault.bank 0
        { e with returned := [], incoming := (0, some 7) :: e.incoming }
      !valid (forge .free) && !valid (forge (.granted 1)) &&
      conserved requeued && !routeAttributed requeued && !valid requeued &&
      (fault.bank.cells[0]?.any fun c =>
        !valid (setOwner fault.bank 0 { c with custody := some 0 })))

/-- Both orders of fault recording and collection converge. Recycling restores publisher
room without releasing the worker, its grant, its lease, n or either owner charge. -/
theorem published_uncertainty : lostResponse = true := by decide +kernel

/-- A genuinely populated route-8 pin cannot authorize a route-7 receive. -/
theorem pinned_route_isolation :
    (receiver 2 1 [(7, 1), (8, 1)] 1).any (fun start =>
      let rx := (start.step (arrival 0 7)).step (arrival 0 8)
      (reserveOwner rx.bank 0 8).any fun a =>
        (acquireOwner a 0 ⟨0, 0⟩).any fun b =>
          (receiveHead b 0 ⟨0, 0⟩ 7 (pullFetch 0)).isNone &&
          (receiveHead b 0 ⟨0, 0⟩ 8 (pullFetch 0)).any fun (msg, after) =>
            msg.isSome && queuedIds after 0 == [0] && routeUsed after 7 == 0 &&
            routeUsed after 8 == 1 && valid after) = true := by
  decide +kernel

private def rescan (work : Nat) : Bool :=
  (channelFor 7 (depth := 3)).any fun ch =>
    let ep := { setup 3 2 [(7, 3)] with bounds := ⟨3, 4, 4⟩ }
    (provisionPull ep [⟨ch, work⟩]).toOption.any fun start =>
      let rx := [arrival 0, transportEvent .retire 0 0, arrival 1, transportEvent .activate 0 2,
        arrival 2].foldl PullReceiver.step start
      let fetch := fun i => if i == 0 then refusedFrame else
        if i == 1 then elementFrame else admittedFrame
      let t := pullTrace rx 7 fetch
      let (msg, after) := pullCall rx 7 fetch
      let causes := match after.bank.refusals with
        | [(1, 7, .element _), (0, 7, .binding _)] => true
        | _ => false
      causes && t.examined == work && routeUsed after.bank 7 == work &&
        valid after.bank && queuedIds after.bank 0 == [] && queuedIds after.bank 1 == [] &&
        (if work == 2 then
          let (next, last) := pullCall after 7 fetch
          isEmptyResult msg && t.stop == .workLimit && queuedIds after.bank 2 == [2] &&
            delivered next && leaseValid last.bank 2 ⟨2, 0⟩
         else delivered msg && queuedIds after.bank 2 == [] && leaseValid after.bank 2 ⟨2, 0⟩)

/-- With two refusals on different connections, only the installed work bound determines
whether the newly active connection supplies this call or the next one. -/
theorem three_connection_rescan : rescan 2 = true ∧ rescan 3 = true := by decide +kernel

/-- Test the width boundary at setup without attempting a maximum-length call. -/
theorem setup_work_boundary :
    let build := fun n => (receiver 1 1 [(7, 1)] n).isSome
    build 0 = false ∧ build (2^64 - 1) = true ∧ build (2^64) = false := by decide +kernel

end UPProtocol.Profile.Transport.ReturnBank
