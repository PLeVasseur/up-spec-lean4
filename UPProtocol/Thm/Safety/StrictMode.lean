import UPProtocol.Spec.Safety.StrictMode

/-!
# Policy scope and ordinary refusal precedence

## Main definitions
`inspectRoute` expands qualification records and `dispatch` handles strict findings.

## Main theorems
`denied_is_declared`, `off_schedules_nothing`, `mandatory_refusal` and `below_latency_all_modes`.

## up-spec References
* safety/elements/up-rust/strict-mode/states.adoc `req~ssr-strict-states~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc `req~ssr-strict-init-only~1`
* safety/elements/up-rust/strict-mode/acknowledgements-and-deviations.adoc
  `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc `req~ssr-strict-report~2`,
  `req~ssr-strict-report-ack-freshness~3`, `req~ssr-strict-report-ack-target-resolution~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-unestablished-refused~1`, `req~ssr-detection-bound-refused~2`
-/

namespace UPProtocol.Safety

/-- The build index rules out all weaker constructors. -/
theorem locked_only (s : Selection true) : s.mode = .locked := by
  cases s
  rfl

/-- Mandatory refusals survive every policy choice and every strict finding. -/
theorem mandatory_refusal (m : Mode) (r : Route) (e : Evidence) (cause : Cause)
    (h : ordinary r = some cause) : (buildRoute m r e).error = some cause := by
  simp [buildRoute, h]

/-- The audit's deadline bypass fails before optional claims and policy, even in Off. -/
theorem below_latency_all_modes (m : Mode) (r : Route) (e : Evidence) (t : Timing)
    (declared : r.requested.timing = some t) (short : t.deadline < t.latency) :
    (buildRoute m r e).error = some (.deadline .belowLatency) := by
  apply mandatory_refusal
  simp [ordinary, declared, deadlineError, short]

/-- Report produces no extra refusal, even for a forbidden budget finding. -/
theorem report_preserves_ordinary (r : Route) (e : Evidence) :
    (buildRoute .report r e).error = ordinary r := by
  have empty (fs : List Finding) : fs.find? (fun _ => false) = none := by
    induction fs <;> simp_all
  simp [buildRoute, dispatch, empty]

/-- Canonical expansion keeps one record per source, kind and identifier in each route. -/
theorem unique_reached (rs : List Route) (e : Evidence) (r : Route)
    (keys : normalized rs = true) (h : uniqueIssues e = true) :
    (rs.map Route.key).Nodup ∧
      ((e.issues.filter (reached r)).map fun i => (i.source, i.failure, i.id)).Nodup := by
  simp [normalized, uniqueIssues] at keys h
  exact ⟨keys, h.sublist (List.filter_sublist.map _)⟩

/-- Unknown scope cannot exclude a failing revision. No acknowledgement can change that. -/
theorem unknown_failure (r : Route) (i : Issue) (acks : List Ack) (used : i.source ∈ r.sources)
    (unknown : r.fact = none) (failure : i.failure = true) :
    reached r i = true ∧ (finding r.routeId acks i).severity = .forbidden := by
  cases q : i.qualifier <;> simp [reached, routeParts, used, q, unknown, finding, failure]

/-- A matching current record anywhere defeats missing or stale alternatives. -/
theorem current_anywhere (r : Nat) (i : Issue) (acks : List Ack) (a : Ack)
    (mem : a ∈ acks) (valid : current i a = true) :
    (finding r acks i).severity = .warning := by
  have ack : acks.any (current i) = true := List.any_eq_true.mpr ⟨a, mem, valid⟩
  have dev : i.failure = false := by
    cases h : i.failure <;> simp_all [current]
  simp [finding, dev, ack]

/-- Every route-level finding refers to the route being built. -/
theorem route_subject (m : Mode) (r : Route) (e : Evidence) (f : Finding)
    (h : f ∈ inspectRoute m r e) : f.subject = .route r.routeId := by
  have issues (g : Finding) (mem : g ∈ (e.issues.filter (reached r)).map
      (finding r.routeId e.acks)) : g.subject = .route r.routeId := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    unfold finding
    split <;> rfl
  have checks (gs : List Trigger) (mem : f ∈ gs.map (Trigger.place (.route r.routeId))) :
      f.subject = .route r.routeId := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  unfold inspectRoute at h
  split at h
  · contradiction
  · exact (List.mem_append.mp h).elim (issues f) (checks _)

/-- RF2 and RF3 production checks can forbid or warn, while denials require a route. -/
theorem transition_severity (m : Mode) (e : Evidence) (f : Finding)
    (h : f ∈ transition m e) : f.severity ≠ .denied := by
  have aux (s : Subject) (xs : List Trigger) (mem : f ∈ xs.map (Trigger.place s)) :
      f.severity ≠ .denied := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    cases hx : x.warning <;> simp [Trigger.place, hx]
  unfold transition at h
  split at h
  · contradiction
  · exact (List.mem_append.mp h).elim (aux _ _) (aux _ _)

/-- A real denial names a member of the declared set, including in Report. -/
theorem denied_is_declared (m : Mode) (rs : List Route) (e : Evidence) (f : Finding)
    (h : f ∈ rs.flatMap (fun r => inspectRoute m r e) ++ transition m e)
    (denial : f.severity = .denied) : ∃ r ∈ rs, f.subject = .route r.routeId := by
  rcases List.mem_append.mp h with route | other
  · obtain ⟨r, mem, hf⟩ := List.mem_flatMap.mp route
    exact ⟨r, mem, route_subject m r e f hf⟩
  · exact (transition_severity m e f other denial).elim

/-- Synthetic non-route denial tests remain meaningful at the dispatcher. -/
theorem synthetic_denial (f : Finding) (h : f.severity = .denied) :
    dispatch .report f = none ∧ dispatch .locked f = some f.subject := by
  simp [dispatch, h]

/-- Off has no local strict checks at either placement. -/
theorem off_schedules_nothing (r : Route) (e : Evidence) :
    inspectRoute .off r e = [] ∧ transition .off e = [] := by
  simp [inspectRoute, transition]

/-- Independent selection and phase rules both fire for an unselected runtime helper. -/
theorem helper_findings (e : Evidence) (u : UseSite) (kind : u.kind = .helper)
    (miss : u.selected = false) (phase : u.runtime = true) :
    let rules := (siteTriggers e u).map Trigger.rule
    "req~ssr-strict-declared-graph-finding-misused-helper~1" ∈ rules ∧
    "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1" ∈ rules := by
  simp [siteTriggers, kind, miss, phase]

/-- Agreement is exactly on the three shared settings, independent of endpoint overrides. -/
theorem route_agreement (a b : Route) (same : a.routeId = b.routeId) :
    disagreements a b = [] ↔ a.requested.reliable = b.requested.reliable ∧
      a.requested.dropOldest = b.requested.dropOldest ∧
      a.requested.history = b.requested.history := by
  simp [disagreements, same]

/-- Failing-endpoint membership depends only on route membership, the endpoint's own
measurement and the budget, never on declaration order. -/
theorem mem_failing (peers : List Route) (id limit : Nat) (b : EndpointBound) :
    b ∈ failingEndpoints peers id limit ↔
      ∃ p ∈ peers, ∃ t, p.routeId = id ∧ failsBudget limit p = true ∧
        p.requested.timing = some t ∧ endpointBound p t = b := by
  simp only [failingEndpoints, List.mem_mergeSort, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, ⟨mem, same, fails⟩, t, ht, rfl⟩
    exact ⟨p, mem, t, same, fails, ht, rfl⟩
  · rintro ⟨p, mem, t, same, fails, ht, rfl⟩
    exact ⟨p, ⟨mem, same, fails⟩, t, ht, rfl⟩

/-- The normalized budget is the strictest budget any endpoint of the route declares. -/
theorem route_budget_le (peers : List Route) (p : Route) (limit : Nat) (mem : p ∈ peers)
    (declared : p.budget = some limit) :
    ∃ b, routeBudget peers p.routeId = some b ∧ b ≤ limit := by
  have inList : limit ∈ (peers.filter (·.routeId == p.routeId)).filterMap Route.budget :=
    List.mem_filterMap.mpr ⟨p, List.mem_filter.mpr ⟨mem, by simp⟩, declared⟩
  cases h : ((peers.filter (·.routeId == p.routeId)).filterMap Route.budget).min? with
  | none => simp_all [List.min?_eq_none_iff]
  | some b => exact ⟨b, h, (List.le_min?_iff h).mp (Nat.le_refl b) limit inList⟩

/-- A deadline endpoint cannot escape its route's budget: if any endpoint of the route
declares a budget and an endpoint of that route fails it, the route gets one forbidden finding
naming that endpoint's full measurement and the budget, in every active mode. -/
theorem budget_no_escape (m : Mode) (peers : List Route) (p : Route) (t : Timing) (limit : Nat)
    (active : m ≠ .off) (mem : p ∈ peers) (budget : routeBudget peers p.routeId = some limit)
    (fails : failsBudget limit p = true) (deadline : p.requested.timing = some t) :
    ∃ f ∈ budgetFindings m peers, f.subject = .route p.routeId ∧ f.severity = .forbidden ∧
      f.budget = some limit ∧ endpointBound p t ∈ f.endpoints := by
  have inFail : endpointBound p t ∈ failingEndpoints peers p.routeId limit :=
    (mem_failing _ _ _ _).mpr ⟨p, mem, t, rfl, fails, deadline, rfl⟩
  have nonempty : (failingEndpoints peers p.routeId limit).isEmpty = false := by
    cases h : failingEndpoints peers p.routeId limit with
    | nil => simp [h] at inFail
    | cons _ _ => rfl
  let f : Finding := ⟨.route p.routeId, .forbidden, "req~ssr-detection-bound-refused~2",
    "Establish a fitting bound", none, none, failingEndpoints peers p.routeId limit, some limit⟩
  refine ⟨f, ?_, rfl, rfl, rfl, inFail⟩
  simp only [budgetFindings, active, ite_false]
  refine List.mem_filterMap.mpr ⟨p.routeId, ?_, ?_⟩
  · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p, mem, rfl⟩)
  · have ne : failingEndpoints peers p.routeId limit ≠ [] := by
      intro h; simp [h] at nonempty
    simp [budgetFinding, budget, ne, f]

/-- Every budget finding is forbidden, names its route and is enforced only in Enforce
and Locked. Report lists it without refusing on it. -/
theorem budget_dispatch (m : Mode) (peers : List Route) (f : Finding)
    (mem : f ∈ budgetFindings m peers) :
    f.severity = .forbidden ∧ ∃ id, f.subject = .route id ∧
      (dispatch m f = some (.route id) ↔ m = .enforce ∨ m = .locked) := by
  unfold budgetFindings at mem
  split at mem
  · contradiction
  · obtain ⟨id, _, hf⟩ := List.mem_filterMap.mp mem
    unfold budgetFinding at hf
    cases hb : routeBudget peers id with
    | none => simp [hb] at hf
    | some limit =>
      simp only [hb, Option.bind_some] at hf
      split at hf
      · contradiction
      · cases hf
        refine ⟨rfl, id, rfl, ?_⟩
        cases m <;> simp [dispatch]

/-- Equality with the budget passes and a deadline-less endpoint never fails. -/
theorem budget_equality_passes (limit : Nat) (r : Route) (t : Timing)
    (deadline : r.requested.timing = some t) (fits : t.detection = some limit) :
    failsBudget limit r = false ∧
      failsBudget limit { r with requested.timing := none } = false := by
  simp [failsBudget, deadline, fits]

/-- Every reached record enters the report, even if a separate mandatory check failed. -/
theorem reached_reported (m : Mode) (r : Route) (e : Evidence) (i : Issue)
    (active : m ≠ .off) (mem : i ∈ e.issues) (hit : reached r i = true) :
    finding r.routeId e.acks i ∈ (buildRoute m r e).findings := by
  have present := List.mem_map_of_mem (f := finding r.routeId e.acks)
    (List.mem_filter.mpr ⟨mem, hit⟩)
  simp only [buildRoute, inspectRoute, active, ite_false]
  exact List.mem_append_left _ present

/-- Every requested functional setting of an admitted route matches the capability. -/
theorem no_downgrade (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) : r.requested = r.offered := by
  cases h : ordinary r with
  | some c => rw [mandatory_refusal _ _ _ _ h] at ok; contradiction
  | none =>
    dsimp only [ordinary] at h
    split at h
    next err =>
      cases he : r.requested.timing.bind deadlineError <;> simp_all
    split at h
    · contradiction
    split at h
    · contradiction
    · grind

/-- A required response endpoint without evidence fails in all four states. -/
theorem missing_response_refused (r : Route) (m : Mode) (e : Evidence) (bound : Nat)
    (claimed : r.finite = some (.response bound)) (absent : r.responseBound = none) :
    (buildRoute m r e).error ≠ none := by
  intro ok
  have h : ordinary r = none := by
    cases err : ordinary r with
    | none => rfl
    | some cause => rw [mandatory_refusal _ _ _ _ err] at ok; contradiction
  dsimp only [ordinary] at h
  split at h
  · cases he : r.requested.timing.bind deadlineError <;> simp_all
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases he : r.recovery <;> simp_all
  split at h
  · cases he : r.throughput <;> simp_all
  simp [claimed, absent, Option.filter] at h

/-- A known failure on a part the route uses is reached, even if the part is missing
from the declared sources, and the inconsistent inventory is itself reported. -/
theorem used_failure_reached (r : Route) (i : Issue) (acks : List Ack) (u : UseSite)
    (use : u ∈ r.uses) (part : u.part = i.source) (unknown : r.fact = none)
    (failure : i.failure = true) :
    reached r i = true ∧ (finding r.routeId acks i).severity = .forbidden := by
  have mem : i.source ∈ routeParts r :=
    List.mem_append_right _ (List.mem_map.mpr ⟨u, use, part⟩)
  cases q : i.qualifier <;> simp [reached, mem, q, unknown, finding, failure]

/-- A used part outside the declared sources makes the route inventory inconsistent. -/
theorem unlisted_use_reported (r : Route) (e : Evidence) (u : UseSite) (use : u ∈ r.uses)
    (outside : u.part ∉ r.sources) :
    (inventoryTriggers r e).map Trigger.rule =
      ["req~ssr-strict-known-failure-scope-no-unproved-exclusion~1"] := by
  have bad : r.uses.any (fun u => u.part ∉ r.sources) = true :=
    List.any_eq_true.mpr ⟨u, use, by simpa using outside⟩
  simp only [inventoryTriggers, bad, Bool.true_or, ↓reduceIte, List.map_cons, List.map_nil]

/-- Every strict finding for a route is dispatched as a refusal in Enforce and Locked. -/
private theorem strict_refuses (m : Mode) (r : Route) (e : Evidence) (f : Finding)
    (mem : f ∈ inspectRoute m r e) (hard : f.severity ≠ .warning)
    (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none := by
  intro ok
  have hnone : (inspectRoute m r e).find? (fun f => (dispatch m f).isSome) = none := by
    cases ho : ordinary r with
    | some c => simp [buildRoute, ho] at ok
    | none =>
      cases h : (inspectRoute m r e).find? (fun f => (dispatch m f).isSome) with
      | none => rfl
      | some g => simp [buildRoute, ho, h] at ok
  have := List.find?_eq_none.mp hnone f mem
  simp [dispatch, strict, hard] at this

/-- Enforce and Locked refuse a route whose used part is missing from its sources. -/
theorem inconsistent_inventory_refused (m : Mode) (r : Route) (e : Evidence) (u : UseSite)
    (use : u ∈ r.uses) (outside : u.part ∉ r.sources) (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none := by
  have bad : r.uses.any (fun u => u.part ∉ r.sources) = true :=
    List.any_eq_true.mpr ⟨u, use, by simpa using outside⟩
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-known-failure-scope-no-unproved-exclusion~1",
    "List every used part in the route sources and the build members", none, false⟩
  have tm : t ∈ inventoryTriggers r e := by
    simp only [inventoryTriggers, bad, Bool.true_or, ↓reduceIte, t]
    exact List.mem_singleton_self _
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e ++
        neitherTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ tm), rfl⟩
    exact List.mem_append_right _ inner
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- Enforce and Locked refuse an assurance route whose exact package revision has no
supplied disclosure, whatever the claimed support class. -/
theorem unresolved_package_refused (m : Mode) (r : Route) (e : Evidence) (id rev : Nat)
    (claimed : r.assurance.isSome) (src : Source.package id rev ∈ r.sources)
    (absent : e.packages.find? (fun p => p.id == id && p.revision == rev) = none)
    (strict : m = .enforce ∨ m = .locked) : (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-rule-package-unoffered~1",
    "Supply this package revision", none, false⟩
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_eq_true, ite_false]
    exact List.mem_flatMap.mpr ⟨_, src, by simp [absent, t]⟩
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e ++
        neitherTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ tm)), rfl⟩
    exact List.mem_append_right _ inner
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- Declared and observed roles are checked independently for both kinds. -/
theorem role_axes (e : Evidence) (u : UseSite) (n : Nat) (declared : u.declaredRole = some n)
    (outside : n ∉ u.permitted) :
    let rules := (siteTriggers e u).map Trigger.rule
    (u.kind = .helper →
      "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1" ∈ rules) ∧
    (u.kind = .adapter →
      "req~ssr-strict-declared-graph-finding-adapter-declared-out-of-role~1" ∈ rules ∧
      "req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1" ∈ rules) := by
  constructor
  · intro kind; simp [siteTriggers, kind, declared, outside]
  · intro kind; simp [siteTriggers, kind, declared, outside]

/-- An ASIL helper or adapter without a declared role is reported under the rule for
its own kind of selection. -/
theorem undeclared_role_reported (e : Evidence) (u : UseSite) (asil : e.asil = true)
    (none' : u.declaredRole = none) :
    (u.kind = .helper → "req~ssr-strict-rule-helper-declaration~1" ∈
        (siteTriggers e u).map Trigger.rule) ∧
      (u.kind = .adapter → "req~ssr-strict-rule-adapter-declaration~1" ∈
        (siteTriggers e u).map Trigger.rule) := by
  constructor <;> intro k <;> simp [siteTriggers, k, asil, none']

/-- Passing every ordinary check implies established support for every required claim. -/
private theorem ordinary_unestablished (r : Route) (h : ordinary r = none) :
    unestablished r = none := by
  dsimp only [ordinary] at h
  split at h
  · cases he : r.requested.timing.bind deadlineError <;> simp_all
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases he : r.recovery <;> simp_all
  split at h
  · cases he : r.throughput <;> simp_all
  split at h
  · contradiction
  split at h
  · contradiction
  · exact h

/-- In every mode, an admitted route has established, current support for each
required claim: the converse of admission against the support relation. -/
theorem admitted_claims_established (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) :
    (r.finite.isSome → r.timingSupport.missing r .timing = none) ∧
      (r.assurance.isSome → r.assuranceSupport.missing r .assurance = none) := by
  have h : ordinary r = none := by
    cases err : ordinary r with
    | none => rfl
    | some cause => rw [mandatory_refusal _ _ _ _ err] at ok; contradiction
  have u := ordinary_unestablished r h
  unfold unestablished at u
  constructor
  · intro fin
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp fin
    cases hm : r.timingSupport.missing r .timing with
    | none => rfl
    | some why => simp [hc, hm] at u
  · intro asr
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp asr
    cases ht : r.finite.bind (fun _ => r.timingSupport.missing r .timing) with
    | some why => simp [ht] at u
    | none =>
      cases hm : r.assuranceSupport.missing r .assurance with
      | none => rfl
      | some why => simp [ht, hc, hm] at u

/-- Absent missing conditions entail the independent support relation. -/
theorem support_bound (r : Route) (kind : ClaimKind) (c : ClaimSupport)
    (none_missing : c.missing r kind = none) : SupportBound r kind c := by
  unfold ClaimSupport.missing at none_missing
  refine ⟨?_, ?_, ?_⟩
  · intro timing
    subst timing
    cases hp : c.phases.toOption <;> cases hr : c.reset.toOption <;>
      cases hf : c.faults.toOption <;> cases hc : c.configuration.toOption <;> simp_all
  · intro src hc
    by_cases mem : src ∈ r.sources
    · exact mem
    · split at none_missing <;> try contradiction
      split at none_missing <;> try contradiction
      split at none_missing <;> try contradiction
      split at none_missing <;> try contradiction
      split at none_missing
      · contradiction
      · rename_i none_filter
        simp [hc, mem] at none_filter
  · repeat (split at none_missing <;> try contradiction)
    rename_i src st hrec hst hsrc
    have est : st = .established := by simpa using hst
    exact ⟨src, by rw [hrec, est], by simpa using hsrc⟩

/-- An admitted route's required claims satisfy the independent support relation, in
every mode: a claim backed by an uninstalled configuration revision is never admitted. -/
theorem admitted_claims_bound (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) :
    (r.finite.isSome → SupportBound r .timing r.timingSupport) ∧
      (r.assurance.isSome → SupportBound r .assurance r.assuranceSupport) := by
  have h := admitted_claims_established m r e ok
  exact ⟨fun f => support_bound _ _ _ (h.1 f), fun a => support_bound _ _ _ (h.2 a)⟩

/--  (`req~ssr-qos-neither-asil-refusal-forbidden~1`): an ASIL non-detector receive
route declaring neither a deadline nor `event_only` produces a `Severity.forbidden` finding in
every active mode and is refused in `Enforce` and `Locked`. -/
theorem asil_neither_forbidden_refused (m : Mode) (r : Route) (e : Evidence)
    (hAsil : e.asil = true) (hNonDet : r.detector = false)
    (hNoTiming : r.requested.timing = none) (hNoEvent : r.requested.eventOnly = false)
    (strict : m = .enforce ∨ m = .locked) :
    (∃ f ∈ inspectRoute m r e,
      f.severity = .forbidden ∧ f.rule = "req~ssr-qos-neither-asil-refusal-forbidden~1") ∧
    (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-qos-neither-asil-refusal-forbidden~1",
    "Declare a deadline or event_only() on this ASIL non-detector receive route",
    none, false⟩
  have tm : t ∈ neitherTriggers r e := by
    simp [neitherTriggers, hAsil, hNonDet, hNoTiming, hNoEvent, t]
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e ++
        neitherTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_right _ tm, rfl⟩
    exact List.mem_append_right _ inner
  exact ⟨⟨t.place (.route r.routeId), fm, rfl, rfl⟩,
    strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict⟩

/--  (`req~ssr-strict-report-ack-target-resolution~1`): record-level precedence puts
`multiTarget` first whenever a record bundles multiple supplied deviation identifiers (even if
one would otherwise collide or match zero targets), followed by `missing` when empty. -/
theorem ack_target_resolution_precedence (e : Evidence) (a : Ack)
    (x y : Option Source × Nat) (rest : List (Option Source × Nat)) :
    resolveAckTarget e { a with suppliedIds := some (x :: y :: rest) } = .multiTarget ∧
    ackStatus e { a with suppliedIds := some (x :: y :: rest) } = .unmatched ∧
    resolveAckTarget e { a with suppliedIds := some [] } = .missing ∧
    ackStatus e { a with suppliedIds := some [] } = .unmatched := by
  simp [resolveAckTarget, ackStatus, activeDeviation]

/--  (`req~ssr-strict-report-ack-target-resolution~1`): a record supplying exactly one
identifier resolves by the count of active matches after any source qualification: `0` gives
`zeroTargets`, `1` gives `resolved`, and more than one gives `sourceCollision`. -/
theorem ack_single_entry_count (e : Evidence) (a : Ack) (x : Option Source × Nat) :
    resolveAckTarget e { a with suppliedIds := some [x] } =
      match (ackMatches e x).length with
      | 0 => .zeroTargets
      | 1 => .resolved
      | _ + 2 => .sourceCollision := by
  rcases h : ackMatches e x with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [resolveAckTarget, h]

/--  (`req~ssr-strict-report-ack-target-resolution~1`,
`req~ssr-strict-report-ack-freshness~3`): several matching same-category part records (or a
part/package pair) give `sourceCollision`, and the record's revision status is `unmatched`. -/
theorem ack_collision_unmatched (e : Evidence) (a : Ack) (x : Option Source × Nat)
    (h : 2 ≤ (ackMatches e x).length) :
    resolveAckTarget e { a with suppliedIds := some [x] } = .sourceCollision ∧
    ackStatus e { a with suppliedIds := some [x] } = .unmatched := by
  rcases hm : ackMatches e x with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rw [hm] at h <;>
    simp_all [resolveAckTarget, ackStatus, activeDeviation]

/--  (`req~ssr-strict-report-ack-target-resolution~1`): the resolution outcome is
independent of the declaration order of the authoritative records. -/
theorem ack_resolution_order_independent (e e' : Evidence) (a : Ack) (x : Option Source × Nat)
    (hp : e.issues.Perm e'.issues) :
    resolveAckTarget e { a with suppliedIds := some [x] } =
      resolveAckTarget e' { a with suppliedIds := some [x] } := by
  have hl : (ackMatches e x).length = (ackMatches e' x).length := by
    obtain ⟨src, id⟩ := x
    cases src <;> exact (hp.filter _).length_eq
  rw [ack_single_entry_count, ack_single_entry_count, hl]

/--  (`req~ssr-strict-report-routes-ending-paths~2`): a present setup declaration that
omits the ending path reports `undeclared` whatever a separate reporting record says; `missing`
arises only from an available reporting record without setup evidence, and `unavailable` only
when no source record is available. -/
theorem ending_path_absence_precedence (rep : Option (Option EndingPath)) :
    endingPathField { setup := some none, report := rep } = .absent .undeclared ∧
    endingPathField { setup := none, report := some none } = .absent .missing ∧
    endingPathField { setup := none, report := none } = .absent .unavailable ∧
    ∀ p, endingPathField { setup := some (some p), report := rep } = .given p := by
  simp [endingPathField]

end UPProtocol.Safety
