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
  `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`, `req~ssr-strict-ack-revision~1`,
  `req~ssr-strict-ack-names-identifier~1`, `req~ssr-strict-ack-scope-bound~1`,
  `req~ssr-strict-deviation-refused~2`
* safety/elements/up-rust/strict-mode/enforce-authority-and-report-state.adoc
  `req~ssr-strict-rule-package-unoffered~1`,
  `req~ssr-strict-rule-package-releaser-missing~1`, `req~ssr-strict-rule-package-compat-missing~1`
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-package-compatibility-coverage~1`, `req~ssr-package-compatibility-contexts~1`
* safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc
  `req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-deadline-event-only-route-named~1`,
  `req~ssr-qos-deadline-event-only-setting-named~1`,
  `req~ssr-qos-detector-deadline~2`, `req~ssr-qos-detector-no-deadline-refused~2`,
  `req~ssr-qos-detector-event-only-names-endpoint~1`,
  `req~ssr-qos-detector-no-deadline-names-endpoint~1`
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-consistent-declarations~2`, `req~ssr-qos-consistent-overflow~2`,
  `req~ssr-qos-consistent-history~2`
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
      (finding r.routeId (resolvedAcks e))) : g.subject = .route r.routeId := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    unfold finding
    split <;> rfl
  have checks (gs : List Trigger) (mem : f ∈ gs.map (Trigger.place (.route r.routeId))) :
      f.subject = .route r.routeId := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have neither (mem : f ∈ (neitherTriggers r e).map fun t =>
      { t.place (.route r.routeId) with keys := [r.key] }) : f.subject = .route r.routeId := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  unfold inspectRoute at h
  split at h
  · contradiction
  · rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (issues f) (checks _)
    · exact neither h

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
    "Establish a fitting bound", none, none, failingEndpoints peers p.routeId limit, some limit,
    []⟩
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
    finding r.routeId (resolvedAcks e) i ∈ (buildRoute m r e).findings := by
  have present := List.mem_map_of_mem (f := finding r.routeId (resolvedAcks e))
    (List.mem_filter.mpr ⟨mem, hit⟩)
  simp only [buildRoute, inspectRoute, active, ite_false]
  exact List.mem_append_left _ (List.mem_append_left _ present)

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
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_right _ tm, rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- Enforce and Locked refuse an assurance route whose exact package revision has no
supplied disclosure, whatever the claimed support class. -/
theorem unresolved_package_refused (m : Mode) (r : Route) (e : Evidence) (id rev : Nat)
    (claimed : r.assurance.isSome) (src : Source.package id rev ∈ r.sources)
    (absent : resolvePackage e id rev = .missing)
    (strict : m = .enforce ∨ m = .locked) : (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-rule-package-unoffered~1",
    "Supply this package revision", none, false⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨.package id rev, src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
    exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [absent, t]⟩
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ tm), rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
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
      f.severity = .forbidden ∧ f.rule = "req~ssr-qos-neither-asil-refusal-forbidden~1" ∧
      f.keys = [r.key]) ∧
    (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-qos-neither-asil-refusal-forbidden~1",
    "Declare a deadline or event_only() on this ASIL non-detector receive route",
    none, false⟩
  have tm : t ∈ neitherTriggers r e := by
    simp [neitherTriggers, hAsil, hNonDet, hNoTiming, hNoEvent, t]
  let f : Finding := { t.place (.route r.routeId) with keys := [r.key] }
  have fm : f ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t, tm, rfl⟩)
  exact ⟨⟨f, fm, rfl, rfl, rfl⟩,
    strict_refuses m r e _ fm (by simp [f, Trigger.place, t]) strict⟩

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


/-! ## Unique-target acknowledgement coverage (`req~ssr-strict-deviation-refused~2`) -/

/-- A record that omits its identifier, or bundles several, is never `current` for any deviation:
the record's default source and identifier are not a fallback (`req~ssr-strict-ack-revision~1`,
`req~ssr-strict-ack-names-identifier~1`). -/
theorem missing_or_bundled_not_current (i : Issue) (a : Ack)
    (h : a.ids = [] ∨ 2 ≤ a.ids.length) : current i a = false := by
  have hs : a.single = none := by
    unfold Ack.single
    rcases h with h | h
    · rw [h]
    · match hx : a.ids, h with
      | _ :: _ :: _, _ => rfl
      | [], h => simp at h
      | [_], h => simp at h
  simp [current, hs]

/-- A record that omits its revision is never `current` and its status is `unmatched`
(`req~ssr-strict-report-ack-freshness~3`). -/
theorem missing_revision_unmatched (e : Evidence) (i : Issue) (a : Ack)
    (h : a.singleRevision = none) : current i a = false ∧ ackStatus e a = .unmatched := by
  constructor
  · simp [current, h]
  · unfold ackStatus; split <;> simp_all

/-- Coverage pins the unique target: a covering record resolves exactly to the deviation, is
`current` for it and passes all seven validity checks (`req~ssr-strict-ack-scope-bound~1`). -/
theorem covers_unique_target (e : Evidence) (i : Issue) (a : Ack) (mem : i ∈ e.issues)
    (cov : covers e i a = true) :
    activeDeviation e a = some i ∧ ackStatus e a = .current ∧ ackValid e a = true := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at cov
  obtain ⟨res, cur⟩ := cov
  simp only [current, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.any_eq_true]
    at cur
  obtain ⟨⟨⟨nf, x, hx, names⟩, rev⟩, comp⟩ := cur
  have hids : a.ids = [x] := by
    unfold Ack.single at hx; split at hx <;> simp_all
  have inMatches : i ∈ ackMatches e x := by
    obtain ⟨src?, id⟩ := x
    simp only [entryNames, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true] at names
    cases src? with
    | none => simp [ackMatches, mem, nf, names.1]
    | some src =>
      have hs : src = i.source := of_decide_eq_true (names.2 src rfl)
      simp [ackMatches, mem, nf, names.1, hs]
  have act : activeDeviation e a = some i := by
    unfold resolveAckTarget at res
    unfold activeDeviation
    rw [show a.suppliedIds.getD [(some a.source, a.id)] = a.ids from rfl, hids] at res ⊢
    simp only at res ⊢
    split at res <;> simp_all
  refine ⟨act, ?_, ?_⟩
  · simp [ackStatus, act, rev]
  · simp [ackValid, res, rev, comp]

/-- Enforce and Locked admission implies a valid current acknowledgement for every reached
deviation, and no reached known failure (`req~ssr-strict-deviation-refused~2`,
`req~ssr-strict-report-reached-deviation-ack-state~2`). -/
theorem strict_admission_covered (m : Mode) (r : Route) (e : Evidence)
    (strict : m = .enforce ∨ m = .locked) (ok : (buildRoute m r e).error = none)
    (i : Issue) (mem : i ∈ e.issues) (hit : reached r i = true) :
    i.failure = false ∧ ∃ a ∈ e.acks, covers e i a = true := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  have fm : finding r.routeId (resolvedAcks e) i ∈ inspectRoute m r e := by
    simpa [buildRoute] using reached_reported m r e i active mem hit
  have hard : (finding r.routeId (resolvedAcks e) i).severity = .warning := by
    cases h : (finding r.routeId (resolvedAcks e) i).severity with
    | warning => rfl
    | forbidden => exact absurd ok (strict_refuses m r e _ fm (by simp [h]) strict)
    | denied => exact absurd ok (strict_refuses m r e _ fm (by simp [h]) strict)
  unfold finding at hard
  split at hard
  · simp at hard
  · rename_i nf
    simp only [Bool.not_eq_true] at nf
    refine ⟨nf, ?_⟩
    split at hard
    · rename_i any
      obtain ⟨a, amem, cur⟩ := List.any_eq_true.mp any
      obtain ⟨inAcks, res⟩ := List.mem_filter.mp amem
      exact ⟨a, inAcks, by simp_all [covers]⟩
    · simp at hard

/-- Stale and unmatched acknowledgements cannot discharge a deviation
(`req~ssr-strict-report-ack-freshness~3`, `req~ssr-strict-deviation-refused~2`). -/
theorem stale_or_unmatched_cannot_discharge (e : Evidence) (i : Issue) (a : Ack)
    (mem : i ∈ e.issues) (notCurrent : ackStatus e a ≠ .current) :
    covers e i a = false := by
  cases h : covers e i a with
  | false => rfl
  | true => exact absurd (covers_unique_target e i a mem h).2.1 notCurrent

/-- Active revision equality yields `current`, strictly lower revision in that exact deviation's
superseded history yields `stale`, and every other unknown or future revision yields `unmatched`
(`req~ssr-strict-report-ack-freshness~3`). -/
theorem ack_history_classification (e : Evidence) (i : Issue) (a : Ack) (rev : Nat)
    (hAct : activeDeviation e a = some i) (hRev : a.singleRevision = some rev) :
    (rev = i.revision → ackStatus e a = .current) ∧
    (rev < i.revision → rev ∈ i.superseded → ackStatus e a = .stale) ∧
    (rev < i.revision → rev ∉ i.superseded → ackStatus e a = .unmatched) ∧
    (i.revision < rev → ackStatus e a = .unmatched) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; simp [ackStatus, hAct, hRev, heq]
  · intro hlt hmem
    have hne : rev ≠ i.revision := by omega
    simp [ackStatus, hAct, hRev, hne, hlt, hmem]
  · intro hlt hnmem
    have hne : rev ≠ i.revision := by omega
    simp [ackStatus, hAct, hRev, hne, hlt, hnmem]
  · intro hgt
    have hne : rev ≠ i.revision := by omega
    have hnlt : ¬rev < i.revision := by omega
    simp [ackStatus, hAct, hRev, hne, hnlt]

/-! ## Detector routes and exclusive endpoint deadline choice
(`req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-detector-deadline~2`,
`req~ssr-qos-detector-no-deadline-refused~2`) -/

/-- Each deadline-less endpoint of a detector route is named in a mode-independent refusal
of that route, whatever the declaration order (`req~ssr-qos-detector-no-deadline-names-endpoint~1`,
`req~ssr-qos-detector-event-only-names-endpoint~1`). -/
theorem detector_deadline_refused (peers : List Route) (d q : Route) (dm : d ∈ peers)
    (qm : q ∈ peers) (det : d.detector = true) (same : q.routeId = d.routeId)
    (none' : q.requested.timing = none) :
    ∃ ev nd,
      (Subject.route d.routeId, Cause.detectorDeadline ev nd) ∈ detectorRefusals peers ∧
      q.key ∈ nd ∧ (q.requested.eventOnly = true → q.key ∈ ev) := by
  have qbad : q ∈ deadlineless peers d.routeId := by
    simp [deadlineless, qm, same, none']
  have anyDet : peers.any (fun p => p.routeId == d.routeId && p.detector) = true :=
    List.any_eq_true.mpr ⟨d, dm, by simp [det]⟩
  have ne : (deadlineless peers d.routeId).isEmpty = false := by
    cases h : deadlineless peers d.routeId with
    | nil => simp [h] at qbad
    | cons _ _ => rfl
  refine ⟨sortedKeys (eventOnlyEndpoints peers d.routeId),
    sortedKeys (deadlineless peers d.routeId), ?_, ?_, ?_⟩
  · refine List.mem_filterMap.mpr ⟨d.routeId, ?_, ?_⟩
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d, dm, rfl⟩)
    · simp [detectorRefusal, anyDet, ne]
  · simp only [sortedKeys, List.mem_mergeSort]
    exact List.mem_map.mpr ⟨q, qbad, rfl⟩
  · intro ev
    have qev : q ∈ eventOnlyEndpoints peers d.routeId := by
      simp [eventOnlyEndpoints, qm, same, ev]
    simp only [sortedKeys, List.mem_mergeSort]
    exact List.mem_map.mpr ⟨q, qev, rfl⟩

/-- Any receive endpoint of a detector route that declares `event_only()` is named independently
in `ev` of `detectorRefusals`, even if that same endpoint also declares a deadline
(`req~ssr-qos-detector-deadline~2`, `req~ssr-qos-detector-event-only-names-endpoint~1`). -/
theorem detector_event_only_refused (peers : List Route) (d q : Route) (dm : d ∈ peers)
    (qm : q ∈ peers) (det : d.detector = true) (same : q.routeId = d.routeId)
    (ev : q.requested.eventOnly = true) :
    ∃ evKeys ndKeys,
      (Subject.route d.routeId, Cause.detectorDeadline evKeys ndKeys) ∈ detectorRefusals peers ∧
      q.key ∈ evKeys := by
  have qev : q ∈ eventOnlyEndpoints peers d.routeId := by
    simp [eventOnlyEndpoints, qm, same, ev]
  have anyDet : peers.any (fun p => p.routeId == d.routeId && p.detector) = true :=
    List.any_eq_true.mpr ⟨d, dm, by simp [det]⟩
  have ne : (eventOnlyEndpoints peers d.routeId).isEmpty = false := by
    cases h : eventOnlyEndpoints peers d.routeId with
    | nil => simp [h] at qev
    | cons _ _ => rfl
  refine ⟨sortedKeys (eventOnlyEndpoints peers d.routeId),
    sortedKeys (deadlineless peers d.routeId), ?_, ?_⟩
  · refine List.mem_filterMap.mpr ⟨d.routeId, ?_, ?_⟩
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d, dm, rfl⟩)
    · simp [detectorRefusal, anyDet, ne]
  · simp only [sortedKeys, List.mem_mergeSort]
    exact List.mem_map.mpr ⟨q, qev, rfl⟩

/-- A single endpoint declaring both a deadline and `event_only()` is refused in every strict-mode
state (`Off`, `Report`, `Enforce`, `Locked`), both on ordinary and detector routes, naming the
route, both conflicting settings and the offending endpoint key
(`req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-deadline-event-only-route-named~1`,
`req~ssr-qos-deadline-event-only-setting-named~1`). -/
theorem deadline_and_event_only_refused (m : Mode) (peers : List Route) (r : Route)
    (e : Evidence) (t : Timing) (rm : r ∈ peers)
    (ht : r.requested.timing = some t) (hev : r.requested.eventOnly = true) :
    (buildRoute m r e).error ≠ none ∧
    ∃ ks,
      (Subject.route r.routeId,
        Cause.deadlineAndEventOnly r.routeId [.deadline, .eventOnly] ks) ∈
          deadlineChoiceRefusals peers ∧
      r.key ∈ ks := by
  constructor
  · cases hd : deadlineError t with
    | some err =>
      have ho : ordinary r = some (.deadline err) := by simp [ordinary, ht, hd]
      rw [mandatory_refusal m r e (.deadline err) ho]; simp
    | none =>
      have ho : ordinary r =
          some (.deadlineAndEventOnly r.routeId [.deadline, .eventOnly] [r.key]) := by
        simp [ordinary, ht, hd, hev]
      rw [mandatory_refusal m r e _ ho]; simp
  · have rbad : r ∈ bothDeadlineAndEventOnly peers r.routeId := by
      simp [bothDeadlineAndEventOnly, rm, ht, hev]
    have ne : (bothDeadlineAndEventOnly peers r.routeId).isEmpty = false := by
      cases h : bothDeadlineAndEventOnly peers r.routeId with
      | nil => simp [h] at rbad
      | cons _ _ => rfl
    refine ⟨sortedKeys (bothDeadlineAndEventOnly peers r.routeId), ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨r.routeId, ?_, ?_⟩
      · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, rm, rfl⟩)
      · simp [deadlineChoiceRefusal, ne]
    · simp only [sortedKeys, List.mem_mergeSort]
      exact List.mem_map.mpr ⟨r, rbad, rfl⟩

/-- The named endpoint keys depend only on endpoint membership, never declaration order. -/
theorem detector_keys_order_independent (peers peers' : List Route) (id k : Nat)
    (hp : peers.Perm peers') :
    k ∈ sortedKeys (deadlineless peers id) ↔ k ∈ sortedKeys (deadlineless peers' id) := by
  simp only [sortedKeys, List.mem_mergeSort, List.mem_map, deadlineless, List.mem_filter]
  constructor
  · rintro ⟨q, ⟨m, h⟩, rfl⟩; exact ⟨q, ⟨hp.mem_iff.mp m, h⟩, rfl⟩
  · rintro ⟨q, ⟨m, h⟩, rfl⟩; exact ⟨q, ⟨hp.mem_iff.mpr m, h⟩, rfl⟩

/-! ## Package authority and compatibility (`req~ssr-strict-rule-package-unoffered~1`,
`req~ssr-strict-rule-package-releaser-missing~1`, `req~ssr-strict-rule-package-compat-missing~1`,
`req~ssr-package-compatibility-contexts~1`) -/

/-- Package resolution is invariant under any permutation of the supplied disclosures: identical
repeats collapse and conflicting disclosures remain ambiguous in every order. -/
theorem resolvePackage_perm (e e' : Evidence) (id rev : Nat) (hp : e.packages.Perm e'.packages) :
    resolvePackage e id rev = resolvePackage e' id rev := by
  unfold resolvePackage
  have pf := hp.filter (fun p => p.id == id && p.revision == rev)
  generalize e.packages.filter (fun p => p.id == id && p.revision == rev) = l at pf ⊢
  generalize e'.packages.filter (fun p => p.id == id && p.revision == rev) = l' at pf ⊢
  have allEq (xs : List PackageRow) (p : PackageRow) (rest : List PackageRow)
      (hx : xs = p :: rest) : rest.all (· == p) = true ↔ ∀ y ∈ xs, y = p := by
    subst hx; simp [List.all_eq_true]
  match l, l', pf with
  | [], [], _ => rfl
  | [], _ :: _, pf => exact absurd pf.length_eq (by simp)
  | _ :: _, [], pf => exact absurd pf.length_eq (by simp)
  | p :: rest, p' :: rest', pf =>
    simp only
    by_cases h : rest.all (· == p) = true
    · have all := (allEq _ p rest rfl).mp h
      have pp : p' = p := all p' (pf.mem_iff.mpr List.mem_cons_self)
      subst pp
      have h' : rest'.all (· == p') = true :=
        (allEq _ p' rest' rfl).mpr fun y hy => all y (pf.mem_iff.mpr hy)
      simp [h, h']
    · have h' : ¬ rest'.all (· == p') = true := by
        intro h'
        have all := (allEq _ p' rest' rfl).mp h'
        have pp : p = p' := all p (pf.mem_iff.mp List.mem_cons_self)
        subst pp
        exact h ((allEq _ p rest rfl).mpr fun y hy => all y (pf.mem_iff.mp hy))
      simp only [Bool.not_eq_true] at h h'
      simp [h, h']

/-- Route package triggers, route inspection and route admission are invariant under any
permutation of `e.packages`, covering both conflicting and identical repeats. -/
theorem package_admission_perm (m : Mode) (r : Route) (e : Evidence) (ps : List PackageRow)
    (hp : e.packages.Perm ps) :
    packageTriggers r e = packageTriggers r { e with packages := ps } ∧
    buildRoute m r e = buildRoute m r { e with packages := ps } := by
  have hRes : ∀ id rev, resolvePackage e id rev = resolvePackage { e with packages := ps } id rev :=
    fun id rev => resolvePackage_perm e { e with packages := ps } id rev hp
  have hTrig : packageTriggers r e = packageTriggers r { e with packages := ps } := by
    unfold packageTriggers
    split
    · rfl
    · split
      · rfl
      · congr 1; funext pair; simp only [hRes]
  refine ⟨hTrig, ?_⟩
  unfold buildRoute inspectRoute
  split
  · rfl
  · simp only [hTrig]
    rfl

/-- An assured route that cites no composition package (e.g. parts only) emits
`req~ssr-strict-rule-package-unoffered~1` in Report and is refused in Enforce and Locked. -/
theorem part_only_assured_refused (m : Mode) (r : Route) (e : Evidence)
    (claimed : r.assurance.isSome)
    (noPkg : ∀ id rev, Source.package id rev ∉ r.sources) :
    (m ≠ .off → ∃ f ∈ inspectRoute m r e,
      f.rule = "req~ssr-strict-rule-package-unoffered~1" ∧ f.severity = .forbidden) ∧
    ((m = .enforce ∨ m = .locked) → (buildRoute m r e).error ≠ none) := by
  have hNil : citedPackages r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ⟨id, rev⟩ hmem
    obtain ⟨src, hsrc, heq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hmem)
    cases src with
    | part _ _ => simp at heq
    | package i rv =>
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact noPkg i rv hsrc
  let t : Trigger := ⟨"req~ssr-strict-rule-package-unoffered~1",
    "Cite a supported composition package for this assured route", none, false⟩
  have hTrig : packageTriggers r e = [t] := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp [packageTriggers, some', hNil, t]
  have hIn (active : m ≠ .off) : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ (by simp [hTrig])), rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
  refine ⟨fun active => ⟨t.place (.route r.routeId), hIn active, rfl, rfl⟩, fun strict => ?_⟩
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  exact strict_refuses m r e _ (hIn active) (by simp [Trigger.place, t]) strict

/-- Conflicting package disclosures for a cited revision yield `.ambiguous` and are refused in
Enforce and Locked regardless of disclosure order. -/
theorem ambiguous_package_refused (m : Mode) (r : Route) (e : Evidence) (id rev : Nat)
    (claimed : r.assurance.isSome) (src : Source.package id rev ∈ r.sources)
    (hAmb : resolvePackage e id rev = .ambiguous) (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-rule-package-releaser-missing~1",
    "Resolve conflicting package authority disclosures", none, false⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨.package id rev, src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
    exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [hAmb, t]⟩
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ tm), rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- An unnamed extension composer is no releaser: Enforce and Locked refuse the route. -/
theorem blank_extension_refused (m : Mode) (r : Route) (e : Evidence) (id rev : Nat)
    (row : PackageRow) (claimed : r.assurance.isSome) (src : Source.package id rev ∈ r.sources)
    (found : resolvePackage e id rev = .unique row)
    (blank : row.authority = some (.extension "")) (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-rule-package-releaser-missing~1",
    "Name the releasing authority", none, false⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨.package id rev, src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
    refine List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, ?_⟩
    simp [found, blank, Authority.valid, t]
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false]
    have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ tm), rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- Admission in Enforce/Locked entails full compatibility and runnable-context coverage for a
cited package of an assured route (`req~ssr-package-compatibility-contexts~1`). -/
theorem admitted_context_coverage (m : Mode) (r : Route) (e : Evidence)
    (strict : m = .enforce ∨ m = .locked) (claimed : r.assurance.isSome)
    (ok : (buildRoute m r e).error = none) :
    ∃ id rev row c,
      Source.package id rev ∈ r.sources ∧
      resolvePackage e id rev = .unique row ∧
      c ∈ e.compatRecords ∧
      c.witnesses row (routeParts r) (.package id rev) r.contexts = true ∧
      ∀ ctx ∈ r.contexts, ctx ∈ c.contexts ∧ ctx ∉ row.uncovered := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  have noTrig : ∀ t ∈ packageTriggers r e, t.warning = true := by
    intro t ht
    have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
      simp only [inspectRoute, active, ite_false]
      have inner : t.place (.route r.routeId) ∈ (r.uses.flatMap (siteTriggers e) ++
          packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
        List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), rfl⟩
      exact List.mem_append_left _ (List.mem_append_right _ inner)
    cases hw : t.warning with
    | true => rfl
    | false =>
      exact absurd ok (strict_refuses m r e _ fm (by simp [Trigger.place, hw]) strict)
  have some' : r.assurance.isNone = false := by simpa using claimed
  cases hp : citedPackages r with
  | nil =>
    have hMem : Trigger.mk "req~ssr-strict-rule-package-unoffered~1"
        "Cite a supported composition package for this assured route" none false ∈
        packageTriggers r e := by
      simp [packageTriggers, some', hp]
    have := noTrig _ hMem
    simp at this
  | cons pair rest =>
    obtain ⟨id, rev⟩ := pair
    have hMemPkgs : (id, rev) ∈ citedPackages r := by rw [hp]; exact List.mem_cons_self
    have hInSrc : Source.package id rev ∈ r.sources := by
      obtain ⟨src, hsrc, heq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hMemPkgs)
      cases src with
      | part _ _ => simp at heq
      | package i rv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact hsrc
    have hNeEmpty : (citedPackages r).isEmpty = false := by rw [hp]; rfl
    cases hRes : resolvePackage e id rev with
    | missing =>
      have hMem : Trigger.mk "req~ssr-strict-rule-package-unoffered~1"
          "Supply this package revision" none false ∈ packageTriggers r e := by
        simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
        exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [hRes]⟩
      have := noTrig _ hMem; simp at this
    | ambiguous =>
      have hMem : Trigger.mk "req~ssr-strict-rule-package-releaser-missing~1"
          "Resolve conflicting package authority disclosures" none false ∈
          packageTriggers r e := by
        simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
        exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [hRes]⟩
      have := noTrig _ hMem; simp at this
    | unique row =>
      cases hCov : (e.compatibility.contains (.package id rev) &&
          e.compatRecords.any (·.witnesses row (routeParts r) (.package id rev) r.contexts)) with
      | false =>
        have hMem : Trigger.mk "req~ssr-strict-rule-package-compat-missing~1"
            "Supply the compatibility record" none false ∈ packageTriggers r e := by
          simp only [packageTriggers, some', Bool.false_eq_true, ite_false, hNeEmpty]
          refine List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, ?_⟩
          dsimp only
          rw [hRes]
          simp only [hCov, Bool.false_eq_true, ite_false]
          exact List.mem_append_right _ List.mem_cons_self
        have := noTrig _ hMem; simp at this
      | true =>
        simp only [Bool.and_eq_true, List.any_eq_true] at hCov
        obtain ⟨_, c, hcMem, hcWit⟩ := hCov
        refine ⟨id, rev, row, c, hInSrc, hRes, hcMem, hcWit, ?_⟩
        intro ctx hCtx
        simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hcWit
        exact hcWit.2 ctx hCtx

/-- A self-referential record that lists the package itself as a component never witnesses
compatibility (`req~ssr-package-compatibility-coverage~1`). -/
theorem self_compat_not_witness (c : CompatRecord) (row : PackageRow) (parts : List Source)
    (src : Source) (self : src ∈ c.components) (ctxs : List Nat := []) :
    c.witnesses row parts src ctxs = false := by
  simp [CompatRecord.witnesses, self]

/-! ## Shared QoS settings resolve defaults before comparison
(`req~ssr-qos-consistent-declarations~2`, `req~ssr-qos-consistent-overflow~2`,
`req~ssr-qos-consistent-history~2`) -/

/-- Comparison is order-independent: the same settings disagree whichever declaration is first. -/
theorem disagreements_comm (a b : Route) : disagreements a b = disagreements b a := by
  unfold disagreements
  by_cases h : a.routeId = b.routeId
  · simp only [h, ne_eq, not_true_eq_false, ite_false]
    simp only [eq_comm]
  · have h' : b.routeId ≠ a.routeId := fun e => h e.symm
    simp [h, h']

/-- An omitted setting and an explicit documented default resolve identically. -/
theorem omitted_matches_default (d : SharedDefaults) (q : QoS) :
    SharedDecl.resolve d {} q =
      SharedDecl.resolve d ⟨some d.reliable, some d.dropOldest, some d.history⟩ q := rfl

end UPProtocol.Safety
