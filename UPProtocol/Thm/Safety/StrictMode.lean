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
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc
  `req~ssr-mode-entry-route-refused~1`, `req~ssr-mode-entry-refusal-names-route~1`,
  `req~ssr-mode-entry-refusal-names-setting~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-init-failure-names-setter~1`
-/

namespace UPProtocol.Safety

/-! ## Non-blank provenance and evidence names -/

/-- The empty string names nothing. -/
@[simp] theorem nonBlank_empty : nonBlank "" = false := rfl

/-- A string names something exactly when it contains a non-whitespace character
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`). -/
theorem nonBlank_iff (s : String) :
    nonBlank s = true ↔ ∃ c ∈ s.toList, c.isWhitespace = false := by
  simp [nonBlank]

/-- Every string made only of whitespace characters (spaces, tabs, line breaks, ...) names
nothing, for every length (`req~ssr-strict-rule-custom-platform~1`,
`aou~seooc-custom-evidence-named~1`, `req~ssr-strict-rule-package-releaser-missing~1`). -/
theorem whitespace_not_nonBlank (s : String) (ws : ∀ c ∈ s.toList, c.isWhitespace = true) :
    nonBlank s = false := by
  cases h : nonBlank s with
  | false => rfl
  | true =>
    obtain ⟨c, mem, hc⟩ := (nonBlank_iff s).mp h
    simp [ws c mem] at hc

/-- An acknowledgement is complete only when reference, approver and date each name something;
a blank or whitespace-only field never completes it (`req~ssr-strict-ack-revision~1`). -/
theorem ack_complete_iff (a : Ack) :
    a.complete = true ↔
      nonBlank a.reference = true ∧ nonBlank a.approver = true ∧ nonBlank a.date = true := by
  simp [Ack.complete, Bool.and_eq_true, and_assoc]

/-- A whitespace-only reference, approver or date leaves the acknowledgement incomplete, so it
can never discharge a deviation (`req~ssr-strict-ack-revision~1`,
`req~ssr-strict-deviation-refused~2`). -/
theorem blank_ack_never_current (i : Issue) (a : Ack)
    (blank : (∀ c ∈ a.reference.toList, c.isWhitespace = true) ∨
      (∀ c ∈ a.approver.toList, c.isWhitespace = true) ∨
      (∀ c ∈ a.date.toList, c.isWhitespace = true)) :
    a.complete = false ∧ current i a = false := by
  have hc : a.complete = false := by
    rcases blank with h | h | h <;> simp [Ack.complete, whitespace_not_nonBlank _ h]
  exact ⟨hc, by simp [current, hc]⟩

/-- An extension authority is a valid releaser exactly when its composer names something; empty
and whitespace-only composers are rejected (`req~ssr-strict-rule-package-releaser-missing~1`). -/
theorem authority_extension_valid_iff (composer : String) :
    (Authority.extension composer).valid = nonBlank composer := rfl

/-- Every whitespace-only composer is rejected as a releaser
(`req~ssr-strict-rule-package-releaser-missing~1`). -/
theorem blank_extension_invalid (composer : String)
    (ws : ∀ c ∈ composer.toList, c.isWhitespace = true) :
    (Authority.extension composer).valid = false :=
  whitespace_not_nonBlank composer ws

-- Boundary guards: empty, spaces, tabs/line breaks and mixed whitespace name nothing; a valid
-- name, and a valid name with surrounding whitespace, name something.
#guard !nonBlank "" && !nonBlank "   " && !nonBlank "\t\n" && !nonBlank " \t \r\n "
#guard nonBlank "plat-contract-v1" && nonBlank "  plat-contract-v1\t"
#guard !(Authority.extension "").valid && !(Authority.extension "   ").valid &&
  !(Authority.extension "\t\n").valid && (Authority.extension "composer-a").valid &&
  Authority.supported.valid && !Authority.gap.valid
/-- Fully named acknowledgement for the whitespace boundary guards. -/
private def namedAck : Ack :=
  { source := .part 8 3, id := 42, revision := 2, reference := "DEC-7",
    approver := "A. Approver", date := "2026-12-21" }

#guard namedAck.complete && !Ack.complete { namedAck with reference := " " } &&
  !Ack.complete { namedAck with approver := "\t" } &&
  !Ack.complete { namedAck with date := "\n" } &&
  !Ack.complete { namedAck with reference := "", approver := "", date := "" }

/-- The build index rules out all weaker constructors. -/
theorem locked_only (s : Selection true) : s.mode = .locked := by
  cases s
  rfl

/-- An isolated build has no other endpoints. -/
@[simp] theorem assurancePeers_self (r : Route) : assurancePeers r [r] = [] := by
  simp [assurancePeers]

/-- Mandatory refusals survive every policy choice and every strict finding. -/
theorem mandatory_refusal (m : Mode) (r : Route) (e : Evidence) (cause : Cause)
    (h : ordinary r e = some cause) : (buildRoute m r e).error = some cause := by
  simp [buildRoute, h]

/-- The audit's deadline bypass fails before optional claims and policy, even in Off. -/
theorem below_latency_all_modes (m : Mode) (r : Route) (e : Evidence) (t : Timing)
    (declared : r.requested.timing = some t) (short : t.deadline < t.latency) :
    (buildRoute m r e).error = some (.deadline .belowLatency) := by
  apply mandatory_refusal
  simp [ordinary, declared, deadlineError, short]

/-- Report produces no extra refusal, even for a forbidden budget finding. -/
theorem report_preserves_ordinary (r : Route) (e : Evidence) :
    (buildRoute .report r e).error = ordinary r e := by
  have empty (fs : List Finding) : fs.find? (fun _ => false) = none := by
    induction fs <;> simp_all
  simp [buildRoute, dispatch, empty]

/-- Canonical expansion keeps one record per source, kind and identifier in each route. -/
theorem unique_reached (rs : List Route) (e : Evidence) (r : Route)
    (keys : normalized rs = true) (h : uniqueIssues e = true) :
    (rs.map Route.key).Nodup ∧
      ((e.issues.filter (reached (effectiveRoute r e))).map fun i =>
        (i.source, i.failure, i.id)).Nodup := by
  simp [normalized, uniqueIssues] at keys h
  exact ⟨keys, h.sublist (List.filter_sublist.map _)⟩

/-- Unknown scope cannot exclude a failing revision. No acknowledgement can change that. -/
theorem unknown_failure (r : Route) (i : Issue) (acks : List Ack) (used : i.source ∈ r.sources)
    (unknown : r.fact = none) (failure : i.failure = true) :
    reached r i = true ∧ (finding r.routeId acks i).severity = .forbidden := by
  cases q : i.qualifier <;> simp [reached, routeParts, used, q, unknown, finding, failure]

/-- Actual claim use reaches the exact package issue without a route citation. Only an
established mismatch with a stated qualifier excludes the route. -/
theorem claim_package_reach (r : Route) (i : Issue) (id rev : Nat)
    (source : i.source = .package id rev)
    (used : (r.finite.isSome ∧ r.timingSupport.configuration.toOption = some i.source) ∨
      (r.assurance.isSome ∧ r.assuranceSupport.configuration.toOption = some i.source)) :
    reached r i = (match i.qualifier, r.fact with
      | some q, some f => q == f
      | _, _ => true) := by
  have mem : Source.package id rev ∈ r.claimSources := by
    rw [← source]
    rcases used with ⟨req, cfg⟩ | ⟨req, cfg⟩ <;>
      simp [Route.claimSources, ClaimSupport.supplierSources, req, cfg]
  simp only [reached, source, mem, decide_true, Bool.or_true, Bool.true_and]
  cases i.qualifier <;> cases r.fact <;> rfl

/-- Timing and assurance reach the supplier of the record itself, including a distinct
part or package, with exactly the same scope exclusion as the configuration. -/
theorem claim_record_reach (r : Route) (i : Issue) (st : EvidenceState)
    (used : (r.finite.isSome ∧ r.timingSupport.record.toOption = some (i.source, st)) ∨
      (r.assurance.isSome ∧ r.assuranceSupport.record.toOption = some (i.source, st))) :
    reached r i = (match i.qualifier, r.fact with
      | some q, some f => q == f
      | _, _ => true) := by
  have mem : i.source ∈ r.claimSources := by
    rcases used with ⟨req, src⟩ | ⟨req, src⟩ <;>
      simp [Route.claimSources, ClaimSupport.supplierSources, req, src]
  simp only [reached, mem, decide_true, Bool.or_true, Bool.true_and]
  cases i.qualifier <;> cases r.fact <;> rfl

/-- A matching current record anywhere defeats missing or stale alternatives. -/
theorem current_anywhere (r : Nat) (i : Issue) (acks : List Ack) (a : Ack)
    (mem : a ∈ acks) (valid : current i a = true) :
    (finding r acks i).severity = .warning := by
  have ack : acks.any (current i) = true := List.any_eq_true.mpr ⟨a, mem, valid⟩
  have dev : i.failure = false := by
    cases h : i.failure <;> simp_all [current]
  simp [finding, dev, ack]

/-- Even malformed direct calls cannot suppress the current endpoint's checks. -/
theorem endpoint_present (r : Route) (peers : List Route) : r ∈ peersFor r peers := by
  unfold peersFor
  split
  · rename_i h
    have mem : r ∈ peers.filter (·.key == r.key) := by rw [beq_iff_eq.mp h]; simp
    exact (List.mem_filter.mp mem).1
  · simp

/-- A selected adapter in either placement makes the route own values. -/
theorem adapter_owns (r : Route) (e : Evidence) (u : UseSite)
    (use : u ∈ r.uses ∨ u ∈ e.uses) (sel : u.selected) (kind : u.kind = .adapter) :
    (effectiveRoute r e).owns = true := by
  apply Bool.or_eq_true _ _ |>.mpr
  exact .inr (List.any_eq_true.mpr ⟨u, List.mem_append.mpr use, by
    simp [UseSite.serialized, UseSite.participates, kind, sel]⟩)

/-- Observed runtime work imposes ownership independently of selection authorization. -/
theorem runtime_adapter_owns (r : Route) (e : Evidence) (u : UseSite)
    (use : u ∈ r.uses ∨ u ∈ e.uses) (run : u.runtime) (kind : u.kind = .adapter) :
    (effectiveRoute r e).owns = true := by
  apply Bool.or_eq_true _ _ |>.mpr
  exact .inr (List.any_eq_true.mpr ⟨u, List.mem_append.mpr use, by
    simp [UseSite.serialized, UseSite.participates, kind, run]⟩)

/-- Every actual site, including a transport-wide selection, is in the certificate inventory. -/
theorem participant_covered (r : Route) (e : Evidence) (u : UseSite)
    (use : u ∈ r.uses ∨ u ∈ e.uses) (k : ClaimKind) (c : ClaimSupport) (cfg src : Source)
    (cert : certified r e k c cfg src = true) :
    u.part ∈ participatingParts r e ∧
      (∃ ms, e.members = some ms ∧ u.part ∈ ms) ∧
      packageCompatCovered e cfg (participatingParts r e) r.contexts = true := by
  have mem : u.part ∈ participatingParts r e :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u, List.mem_append.mpr use, rfl⟩))
  simp only [certified, claimParts, claimContexts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at cert
  obtain ⟨ms, h, all⟩ := cert.1.1.2
  exact ⟨mem, ⟨ms, h, all _ mem⟩, cert.1.2⟩

/-- Outside accounting never licenses actual safety use, even in a contradictory graph. -/
theorem outside_use_forbidden (e : Evidence) (u : UseSite) (out : u.part ∈ e.outside) :
    ∃ t ∈ siteTriggers e u, t.rule = "req~ssr-strict-declared-graph-finding-unadmitted~1" ∧
      t.site = some u ∧ t.warning = false := by
  refine ⟨⟨_, "Use an admitted component", some u, false, .whole⟩, ?_, rfl, rfl, rfl⟩
  simp [siteTriggers, invalidUse, out]

/-- A disclosure alone cannot introduce a linked component, regardless of graph contents. -/
theorem linked_part_only (e : Evidence) (u : UseSite) (hit : u ∈ linkedSites e) :
    (∃ id rev, u.part = .part id rev) ∧ u.part ∉ e.outside := by
  obtain ⟨p, _, h⟩ := List.mem_filterMap.mp hit
  cases p with
  | package => contradiction
  | part i v =>
    simp only at h
    split at h
    · contradiction
    · rename_i included
      cases h
      exact ⟨⟨i, v, rfl⟩, by simpa using included⟩

/-- A cited explicit gap must fail the unoffered check even if the row exists. -/
theorem explicit_gap_trigger (r : Route) (e : Evidence) (i v : Nat) (p : PackageRow)
    (cited : (i, v) ∈ citedPackages r) (res : resolvePackage e i v = .unique p)
    (gap : p.authority = some .gap) :
    Trigger.mk "req~ssr-strict-rule-package-unoffered~1" "Select an offered combination"
      none false (.package (some r.key) (.route r.routeId) (some (i, v))) ∈
        packageTriggers r e := by
  have active : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at cited
    | cons => rfl
  simp only [packageTriggers, active, Bool.and_false, Bool.false_eq_true, ite_false]
  exact List.mem_flatMap.mpr ⟨(i, v), cited, by
    simp [res, PackageResolution.unoffered, gap]⟩

/-- Every route-level finding refers to the route being built. -/
theorem route_subject (m : Mode) (r : Route) (e : Evidence) (f : Finding)
    (peers : List Route) (h : f ∈ inspectRoute m r e peers) : f.subject = .route r.routeId := by
  have issues (g : Finding) (mem : g ∈ (e.issues.filter (reached (effectiveRoute r e))).map
      (finding r.routeId (resolvedAcks e))) : g.subject = .route r.routeId := by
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
  · rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (issues f) (checks _)
    rcases List.mem_append.mp h with h | h
    · exact checks _ h
    unfold sharedFindings at h
    split at h
    · contradiction
    rcases List.mem_append.mp h with h | h
    · simp only [neitherTriggers] at h
      split at h
      · rw [List.mem_singleton.mp h]
      · contradiction
    · simp only [Option.mem_toList, budgetFinding, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, hf⟩ := h
      split at hf
      · contradiction
      · cases hf; rfl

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
    exact ⟨r, mem, route_subject m r e f _ hf⟩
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
    (declared : p.budgetNs = some limit) :
    ∃ b, routeBudget peers p.routeId = some b ∧ b ≤ limit := by
  have inList : limit ∈ (peers.filter (·.routeId == p.routeId)).filterMap Route.budgetNs :=
    List.mem_filterMap.mpr ⟨p, List.mem_filter.mpr ⟨mem, by simp⟩, declared⟩
  cases h : ((peers.filter (·.routeId == p.routeId)).filterMap Route.budgetNs).min? with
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
  let f : Finding := ⟨.route p.routeId, .forbidden, budgetRule m,
    "Establish a fitting bound", none, none, failingEndpoints peers p.routeId limit, some limit,
    [], none, none, .whole⟩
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

/-- A zero period cannot make a finite deadline appear to fit. -/
theorem zero_period_refused (limit : Nat) (r : Route) (t : Timing)
    (deadline : r.requested.timing = some t) (bad : t.clock.nsPerTick = 0) :
    failsBudget limit r = true := by simp [failsBudget, deadline, bad]

/-- Equality with a valid time base passes. A deadline-less endpoint never fails. -/
theorem budget_equality_passes (limit : Nat) (r : Route) (t : Timing)
    (deadline : r.requested.timing = some t) (fits : t.detection = some limit)
    (valid : t.clock.nsPerTick ≠ 0) :
    failsBudget (limit * t.clock.nsPerTick) r = false ∧
      failsBudget (limit * t.clock.nsPerTick) { r with requested.timing := none } = false := by
  simp [failsBudget, deadline, fits, valid]

/-- Every reached record enters the report, even if a separate mandatory check failed. -/
theorem reached_reported (m : Mode) (r : Route) (e : Evidence) (i : Issue)
    (active : m ≠ .off) (mem : i ∈ e.issues) (hit : reached (effectiveRoute r e) i = true) :
    finding r.routeId (resolvedAcks e) i ∈ (buildRoute m r e).findings := by
  have present := List.mem_map_of_mem (f := finding r.routeId (resolvedAcks e))
    (List.mem_filter.mpr ⟨mem, hit⟩)
  simp only [buildRoute, inspectRoute, active, ite_false]
  exact List.mem_append_left _ (List.mem_append_left _ present)

/-- Every requested functional setting of an admitted route matches the capability. -/
theorem no_downgrade (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) : r.requested = r.offered := by
  cases h : ordinary r e with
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
  have h : ordinary r e = none := by
    cases err : ordinary r e with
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
theorem strict_refuses_in (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (f : Finding) (mem : f ∈ inspectRoute m r e peers) (hard : f.severity ≠ .warning)
    (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e peers).error ≠ none := by
  intro ok
  have hnone : (inspectRoute m r e peers).find? (fun f => (dispatch m f).isSome) = none := by
    cases ho : ordinary r e (assurancePeers r peers) with
    | some c => simp [buildRoute, ho] at ok
    | none =>
      cases h : (inspectRoute m r e peers).find? (fun f => (dispatch m f).isSome) with
      | none => rfl
      | some g => simp [buildRoute, ho, h] at ok
  have := List.find?_eq_none.mp hnone f mem
  simp [dispatch, strict, hard] at this

private theorem strict_refuses (m : Mode) (r : Route) (e : Evidence) (f : Finding)
    (mem : f ∈ inspectRoute m r e) (hard : f.severity ≠ .warning)
    (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none :=
  strict_refuses_in m r e [r] f mem hard strict

/-- Missing dependency membership is fatal even with no use-site or build inventory. -/
theorem unlisted_source_refused (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (id rev : Nat) (graph : List Source) (declared : e.graph = some graph)
    (src : Source.part id rev ∈ r.sources) (absent : Source.part id rev ∉ graph)
    (strict : m = .enforce ∨ m = .locked) : (buildRoute m r e peers).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-declared-graph-finding-unadmitted~1",
    "Use an admitted component",
    some { part := .part id rev, kind := .component, role := 0 }, false, .whole⟩
  have hit : t ∈ sourceTriggers r e :=
    List.mem_filterMap.mpr ⟨_, src, by simp [declared, absent, t]⟩
  apply strict_refuses_in m r e peers (t.place (.route r.routeId)) _
    (by simp [Trigger.place, t]) strict
  simp only [inspectRoute, active, ite_false]
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨_, List.mem_append_left _ hit, rfl⟩))

/-- Ordinary admission, including Off and Report, requires an independent path.
Earlier ordinary failures retain priority. -/
theorem ordinary_path (r : Route) (e : Evidence) (own : (effectiveRoute r e).owns)
    (others : List Route) (ok : ordinary r e others = none) : r.hasIndependentEnding := by
  dsimp only [ordinary] at ok
  split at ok
  · cases h : r.requested.timing.bind deadlineError <;> simp_all
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · cases h : r.recovery <;> simp_all
  split at ok
  · cases h : r.throughput <;> simp_all
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases h : unestablished r e others <;> simp [h, endingError, own] at ok
  exact ok

/-- An accepted build cannot bypass the ordinary path gate in any mode. -/
theorem admitted_path (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (own : (effectiveRoute r e).owns) (ok : (buildRoute m r e peers).error = none) :
    r.hasIndependentEnding := by
  apply ordinary_path r e own (assurancePeers r peers)
  cases h : ordinary r e (assurancePeers r peers) with
  | none => rfl
  | some c => simp [buildRoute, h] at ok

/-- Enforcing builds require an independent setup path for owned values. -/
theorem owned_path_required (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (strict : m = .enforce ∨ m = .locked) (owns : (effectiveRoute r e).owns = true)
    (ok : (buildRoute m r e peers).error = none) : r.hasIndependentEnding = true := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  cases h : r.hasIndependentEnding with
  | true => rfl
  | false =>
    let t : Trigger := ⟨"req~ssr-strict-rule-ending-path~2",
      "Declare independent ending work", none, false, .whole⟩
    have hit : t ∈ endingTriggers (effectiveRoute r e) := by
      have missing : (effectiveRoute r e).hasIndependentEnding = false := h
      simp [endingTriggers, owns, missing, t]
    apply False.elim
    refine strict_refuses_in m r e peers (t.place (.route r.routeId)) ?_ (by simp [t,
      Trigger.place]) strict ok
    simp only [inspectRoute, active, ite_false]
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_append_right _ hit, rfl⟩))

/-- Independent setup evidence resolves to that same applicable path in the report. -/
theorem owned_path_reported (r : Route) (owns : r.owns = true) (ok : r.hasIndependentEnding) :
    ∃ id ctx, r.endingContext = some (id, ctx) ∧ independentEnding ctx = true ∧
      r.endingPath = .given (.declared id) := by
  unfold Route.hasIndependentEnding at ok
  split at ok
  · rename_i id actual ctx setup origin
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨id, ctx, by rw [origin, ok.1], ok.2,
      by simp [Route.endingPath, owns, setup, endingPathField, Option.filter]⟩
  · contradiction

/-- Enforce and Locked refuse a route whose used part is missing from its sources. -/
theorem inconsistent_inventory_refused (m : Mode) (r : Route) (e : Evidence) (u : UseSite)
    (use : u ∈ r.uses) (outside : u.part ∉ r.sources) (strict : m = .enforce ∨ m = .locked) :
    (buildRoute m r e).error ≠ none := by
  have bad : r.uses.any (fun u => u.part ∉ r.sources) = true :=
    List.any_eq_true.mpr ⟨u, use, by simpa using outside⟩
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  let t : Trigger := ⟨"req~ssr-strict-known-failure-scope-no-unproved-exclusion~1",
    "List every part and claim configuration in sources and members", none, false, .whole⟩
  have tm : t ∈ inventoryTriggers r e := by
    simp only [inventoryTriggers, bad, Bool.true_or, ↓reduceIte, t]
    exact List.mem_singleton_self _
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false, assurancePeers_self]
    have inner : t.place (.route r.routeId) ∈
        (r.uses.flatMap (fun u => siteTriggers e u
          (routeClaimsAsil (peersFor r [r]) r.routeId)) ++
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
    "Supply this package revision", none, false,
    .package (some r.key) (.route r.routeId) (some (id, rev))⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr
      ⟨.package id rev, List.mem_append_left _ src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_and, Bool.false_eq_true, ite_false, hNeEmpty]
    exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [absent, t]⟩
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false, assurancePeers_self]
    have inner : t.place (.route r.routeId) ∈
        (r.uses.flatMap (fun u => siteTriggers e u
          (routeClaimsAsil (peersFor r [r]) r.routeId)) ++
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
  constructor <;> intro k <;> simp [siteTriggers, graphAsil, k, asil, none']

/-- A participating ASIL adapter cannot lose ES3 by omitting the process flag. -/
theorem adapter_declaration_required (e : Evidence) (u : UseSite) (claimed : Bool)
    (work : u.serialized = true)
    (asil : (e.asil || transportLevel e.level != .qm || claimed) = true)
    (missing : u.declaredRole = none) :
    "req~ssr-strict-rule-adapter-declaration~1" ∈
      (siteTriggers e u claimed).map Trigger.rule := by
  have kind : u.kind = .adapter := by
    simpa using (Bool.and_eq_true _ _ |>.mp work).2
  simp [siteTriggers, graphAsil, asil, kind, missing]

/-- Passing every ordinary check implies established support for every required claim. -/
private theorem ordinary_unestablished (r : Route) (e : Evidence) (others : List Route)
    (h : ordinary r e others = none) : unestablished r e others = none := by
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
  · cases he : unestablished r e others <;> simp_all

/-- In every mode, an admitted route has established, current support for each
required claim. Support alone does not imply successful admission. -/
theorem admitted_claims_established_in (m : Mode) (r : Route) (e : Evidence)
    (peers : List Route) (ok : (buildRoute m r e peers).error = none) :
    (r.finite.isSome → r.timingSupport.missing r .timing e = none) ∧
      (r.assurance.isSome →
        r.assuranceSupport.missing r .assurance e (assurancePeers r peers) = none) := by
  have h : ordinary r e (assurancePeers r peers) = none := by
    cases err : ordinary r e (assurancePeers r peers) with
    | none => rfl
    | some cause => simp [buildRoute, err] at ok
  have u := ordinary_unestablished r e _ h
  unfold unestablished at u
  constructor
  · intro fin
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp fin
    cases hm : r.timingSupport.missing r .timing e with
    | none => rfl
    | some why => simp [hc, hm] at u
  · intro asr
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp asr
    cases ht : r.finite.bind (fun _ => r.timingSupport.missing r .timing e) with
    | some why => simp [ht] at u
    | none =>
      cases hm : r.assuranceSupport.missing r .assurance e (assurancePeers r peers) with
      | none => rfl
      | some why => simp [ht, hc, hm] at u

/-- Singleton specialization of the route-aware admission implication. -/
theorem admitted_claims_established (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) :
    (r.finite.isSome → r.timingSupport.missing r .timing e = none) ∧
      (r.assurance.isSome → r.assuranceSupport.missing r .assurance e = none) :=
  by simpa using admitted_claims_established_in m r e [r] ok

/-- Absent missing conditions entail the independent support relation. -/
theorem support_bound (r : Route) (kind : ClaimKind) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (none_missing : c.missing r kind e others = none) :
    SupportBound r kind c e others := by
  unfold ClaimSupport.missing at none_missing
  repeat (split at none_missing <;> try contradiction)
  rename_i phase reset faults _ src st rec state installed _ cfg config used supported
  have est : st = .established := by simpa using state
  refine ⟨?_, cfg, by simpa using used, src, by simpa using installed, config, ?_, supported⟩
  · intro h
    subst kind
    simp at phase reset faults
    simp [Option.isSome_iff_ne_none, phase, reset, faults]
  · rw [rec, est]

/-- An admitted route's required claims satisfy the independent support relation, in
every mode: a claim backed by an uninstalled configuration revision is never admitted. -/
theorem admitted_claims_bound_in (m : Mode) (r : Route) (e : Evidence)
    (peers : List Route) (ok : (buildRoute m r e peers).error = none) :
    (r.finite.isSome → SupportBound r .timing r.timingSupport e) ∧
      (r.assurance.isSome →
        SupportBound r .assurance r.assuranceSupport e (assurancePeers r peers)) := by
  have h := admitted_claims_established_in m r e peers ok
  exact ⟨fun f => support_bound _ _ _ _ _ (h.1 f), fun a => support_bound _ _ _ _ _ (h.2 a)⟩

/-- In every mode, one installed composition, one compatibility statement and one
certificate cover the whole route. The requester itself must cite both evidence sources. -/
theorem admitted_peer_coverage (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (ok : (buildRoute m r e peers).error = none) (claim : r.assurance.isSome) :
    let others := assurancePeers r peers
    ∃ cfg ∈ r.sources, ∃ src ∈ r.sources,
      r.assuranceSupport.configuration.toOption = some cfg ∧
      r.assuranceSupport.record.toOption = some (src, .established) ∧
      packageCompatCovered e cfg (claimParts r e others) (claimContexts r others) ∧
      ∃ ms, e.members = some ms ∧ ∃ w ∈ e.certificates,
        w.route = r.routeId ∧ some w.target = r.assurance.map ClaimTarget.assurance ∧
        w.support = r.assuranceSupport ∧
        ∀ p ∈ r :: others, p.contexts ≠ [] ∧
          (∀ part ∈ participatingParts p e, part ∈ ms) ∧
          (∀ ctx ∈ p.contexts, ctx ∈ w.contexts) := by
  obtain ⟨cfg, used, src, cited, config, record, cert⟩ :=
    ((admitted_claims_bound_in m r e peers ok).2 claim).2
  simp only [certified, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
  obtain ⟨⟨⟨nonempty, ms, installed, parts⟩, compat⟩, w, supplied,
    ⟨⟨⟨⟨route, target⟩, support⟩, _⟩, contexts⟩⟩ := cert
  refine ⟨cfg, used, src, cited, config, record, compat, ms, installed, w, supplied,
    route, target, support, ?_⟩
  intro p peer
  exact ⟨by simpa using nonempty p peer,
    fun x hx => parts x (List.mem_flatMap.mpr ⟨p, peer, hx⟩),
    fun x hx => contexts x (List.mem_flatMap.mpr ⟨p, peer, hx⟩)⟩

/-- A consuming ASIL route requires explicit selection and full accounting independently
of the process flag, transport classification and graph inventory. -/
theorem claimed_use_required (e : Evidence) (u : UseSite)
    (kind : u.kind = .helper ∨ u.kind = .adapter)
    (gap : u.selected = false ∨ u.accounted = false) :
    invalidUse e u true ∧ ∃ t ∈ siteTriggers e u true,
      t.rule = "req~ssr-strict-declared-graph-finding-unadmitted~1" ∧
      t.site = some u ∧ t.warning = false := by
  have bad : invalidUse e u true = true := by
    rcases kind with h | h <;> rcases gap with g | g <;> simp [invalidUse, graphAsil, h, g]
  refine ⟨bad, ⟨_, "Use an admitted component", some u, false, .whole⟩, ?_, rfl, rfl, rfl⟩
  simp [siteTriggers, bad]

/-- An isolated route satisfies the same support implication. -/
theorem admitted_claims_bound (m : Mode) (r : Route) (e : Evidence)
    (ok : (buildRoute m r e).error = none) :
    (r.finite.isSome → SupportBound r .timing r.timingSupport e) ∧
      (r.assurance.isSome → SupportBound r .assurance r.assuranceSupport e) :=
  by simpa using admitted_claims_bound_in m r e [r] ok

/-- In active modes every aggregate finding occurs in the affected build. -/
theorem shared_build_finding (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (active : m ≠ .off) (f : Finding)
    (hit : f ∈ sharedFindings m e (peersFor r peers) r.routeId) :
    f ∈ (buildRoute m r e peers).findings := by
  simp only [buildRoute, inspectRoute, active, ite_false]
  exact List.mem_append_right _ (List.mem_append_right _ hit)

/-- Over-budget results reach each affected route build even alongside other errors. -/
theorem budget_build_refused (m : Mode) (r : Route) (e : Evidence) (peers : List Route)
    (f : Finding) (hit : budgetFinding (peersFor r peers) r.routeId m = some f)
    (strict : m = .enforce ∨ m = .locked) :
    f ∈ (buildRoute m r e peers).findings ∧ (buildRoute m r e peers).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  have mem := shared_build_finding m r e peers active f (by simp [sharedFindings, active, hit])
  refine ⟨mem, strict_refuses_in m r e peers f mem ?_ strict⟩
  unfold budgetFinding at hit
  obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hf
  split at hf
  · contradiction
  · cases hf; simp

/-- An ASIL non-detector route with omissions is refused by name in enforcing modes. -/
theorem asil_neither_forbidden_refused (m : Mode) (r : Route) (e : Evidence)
    (peers : List Route) (asil : transportLevel e.level ≠ .qm)
    (nonDet : isDetector (peersFor r peers) r.routeId = false)
    (bad : neitherKeys (peersFor r peers) r.routeId ≠ [])
    (strict : m = .enforce ∨ m = .locked) :
    (∃ f ∈ inspectRoute m r e peers, f.severity = .forbidden ∧
      f.rule = "req~ssr-qos-neither-asil-refused~2" ∧
      f.keys = neitherKeys (peersFor r peers) r.routeId) ∧
    (buildRoute m r e peers).error ≠ none := by
  have active : m ≠ .off := by rcases strict with h | h <;> simp [h]
  have nr : m ≠ .report := by rcases strict with h | h <;> simp [h]
  let f : Finding := {
    subject := .route r.routeId, severity := .forbidden,
    rule := "req~ssr-qos-neither-asil-refused~2", keys := neitherKeys (peersFor r peers) r.routeId,
    fix := "Declare a deadline or event_only() for every listed endpoint" }
  have mem := shared_build_finding m r e peers active f (by
    simp [sharedFindings, neitherTriggers, active, nonDet, asil, bad, nr, f])
  exact ⟨⟨f, mem, rfl, rfl, rfl⟩, strict_refuses_in m r e peers f mem (by simp [f]) strict⟩

/-- Report records the full sorted key vector but does not impose policy refusal. -/
theorem asil_neither_reported (r : Route) (e : Evidence) (peers : List Route)
    (asil : transportLevel e.level ≠ .qm) (nonDet : isDetector (peersFor r peers) r.routeId = false)

    (bad : neitherKeys (peersFor r peers) r.routeId ≠ []) :
    (∃ f ∈ inspectRoute .report r e peers, f.severity = .forbidden ∧
      f.rule = "req~ssr-qos-neither-asil-reported~2" ∧
      f.keys = neitherKeys (peersFor r peers) r.routeId) ∧
      (buildRoute .report r e peers).error = ordinary r e (assurancePeers r peers) := by
  let f : Finding := {
    subject := .route r.routeId, severity := .forbidden,
    rule := "req~ssr-qos-neither-asil-reported~2", keys := neitherKeys (peersFor r peers) r.routeId,
    fix := "Declare a deadline or event_only() for every listed endpoint" }
  have mem := shared_build_finding .report r e peers (by decide) f (by
    simp [sharedFindings, neitherTriggers, nonDet, asil, bad, f])
  refine ⟨⟨f, mem, rfl, rfl, rfl⟩, ?_⟩
  have empty (fs : List Finding) : fs.find? (fun _ => false) = none := by
    induction fs <;> simp_all
  simp [buildRoute, dispatch, empty]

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
    (i : Issue) (mem : i ∈ e.issues) (hit : reached (effectiveRoute r e) i = true) :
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
    · simp [detectorRefusal, isDetector, anyDet, ne]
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
    · simp [detectorRefusal, isDetector, anyDet, ne]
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
      have ho : ordinary r e = some (.deadline err) := by simp [ordinary, ht, hd]
      rw [mandatory_refusal m r e (.deadline err) ho]; simp
    | none =>
      have ho : ordinary r e =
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
      · congr 1; funext pair; simp only [hRes]; rfl
  have cov : packageCompatCovered e = packageCompatCovered { e with packages := ps } := by
    funext src parts ctx
    cases src <;> simp only [packageCompatCovered, hRes]
  have cert : ∀ k c cfg src, certified r e k c cfg src =
      certified r { e with packages := ps } k c cfg src := by
    intro k c cfg src
    simp only [certified, cov]; rfl
  have miss : ∀ k c, ClaimSupport.missing r k c e =
      ClaimSupport.missing r k c { e with packages := ps } := by
    intro k c
    simp only [ClaimSupport.missing, cert]
  refine ⟨hTrig, ?_⟩
  simp only [buildRoute, inspectRoute, assurancePeers_self, hTrig, ordinary, unestablished, miss]
  rfl

/-- An assured route with no package in sources or active claims emits
`req~ssr-strict-rule-package-unoffered~1` in Report and is refused in Enforce and Locked. -/
theorem part_only_assured_refused (m : Mode) (r : Route) (e : Evidence)
    (claimed : r.assurance.isSome)
    (noPkg : ∀ id rev, Source.package id rev ∉ r.sources ++ r.claimConfigurations) :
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
    "Cite a supported composition package for this assured route", none, false,
    .package (some r.key) (.route r.routeId) none⟩
  have hTrig : packageTriggers r e = [t] := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp [packageTriggers, some', hNil, t]
  have hIn (active : m ≠ .off) : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false, assurancePeers_self]
    have inner : t.place (.route r.routeId) ∈
        (r.uses.flatMap (fun u => siteTriggers e u
          (routeClaimsAsil (peersFor r [r]) r.routeId)) ++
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
    "Resolve conflicting package authority disclosures", none, false,
    .package (some r.key) (.route r.routeId) (some (id, rev))⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr
      ⟨.package id rev, List.mem_append_left _ src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_and, Bool.false_eq_true, ite_false, hNeEmpty]
    exact List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, by simp [hAmb, t]⟩
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false, assurancePeers_self]
    have inner : t.place (.route r.routeId) ∈
        (r.uses.flatMap (fun u => siteTriggers e u
          (routeClaimsAsil (peersFor r [r]) r.routeId)) ++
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
    "Name the releasing authority", none, false,
    .package (some r.key) (.route r.routeId) (some (id, rev))⟩
  have hMemPkgs : (id, rev) ∈ citedPackages r :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr
      ⟨.package id rev, List.mem_append_left _ src, rfl⟩)
  have hNeEmpty : (citedPackages r).isEmpty = false := by
    cases h : citedPackages r with
    | nil => simp [h] at hMemPkgs
    | cons _ _ => rfl
  have tm : t ∈ packageTriggers r e := by
    have some' : r.assurance.isNone = false := by simpa using claimed
    simp only [packageTriggers, some', Bool.false_and, Bool.false_eq_true, ite_false, hNeEmpty]
    refine List.mem_flatMap.mpr ⟨(id, rev), hMemPkgs, ?_⟩
    simp [found, blank, Authority.valid, t]
  have fm : t.place (.route r.routeId) ∈ inspectRoute m r e := by
    simp only [inspectRoute, active, ite_false, assurancePeers_self]
    have inner : t.place (.route r.routeId) ∈
        (r.uses.flatMap (fun u => siteTriggers e u
          (routeClaimsAsil (peersFor r [r]) r.routeId)) ++
        packageTriggers r e ++ inventoryTriggers r e).map (Trigger.place (.route r.routeId)) :=
      List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_right _ tm), rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ inner)
  exact strict_refuses m r e _ fm (by simp [Trigger.place, t]) strict

/-- Admission in any mode entails full compatibility and runnable-context coverage for a
cited package of an assured route (`req~ssr-package-compatibility-contexts~1`). -/
theorem admitted_context_coverage (m : Mode) (r : Route) (e : Evidence)
    (claimed : r.assurance.isSome)
    (ok : (buildRoute m r e).error = none) :
    ∃ id rev row c,
      Source.package id rev ∈ r.sources ∧
      resolvePackage e id rev = .unique row ∧
      c ∈ e.compatRecords ∧
      c.witnesses row (participatingParts r e) (.package id rev) r.contexts = true ∧
      ∀ ctx ∈ r.contexts, ctx ∈ c.contexts ∧ ctx ∉ row.uncovered := by
  obtain ⟨cfg, used, src, _, _, _, certified'⟩ :=
    ((admitted_claims_bound m r e ok).2 claimed).2
  have cov := (Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp certified').1).2
  simp only [claimParts, claimContexts, List.flatMap_cons, List.flatMap_nil, List.append_nil] at cov
  cases cfg with
  | part => contradiction
  | package id rev =>
    unfold packageCompatCovered at cov
    cases h : resolvePackage e id rev with
    | missing | ambiguous => simp [h] at cov
    | unique row =>
      simp only [h, Bool.and_eq_true, List.any_eq_true] at cov
      obtain ⟨c, hc, wit⟩ := cov.2
      refine ⟨id, rev, row, c, used, h, hc, wit, ?_⟩
      simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at wit
      exact wit.2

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

/-! ## Named `QoS` capability mismatches
across all seven `QoS` fields -/

/-- `qosMismatches` is empty if and only if every one of the seven `QoS` fields agrees
(`req~ssr-mode-entry-refusal-names-setting~1`). -/
theorem qosMismatches_eq_nil_iff (a b : QoS) : qosMismatches a b = [] ↔ a = b := by
  constructor
  · cases a with
    | mk d₁ p₁ r₁ h₁ o₁ t₁ e₁ =>
      cases b with
      | mk d₂ p₂ r₂ h₂ o₂ t₂ e₂ =>
        intro h
        simp only [qosMismatches, List.append_eq_nil_iff, ite_eq_right_iff,
          List.cons_ne_self, imp_false, Decidable.not_not] at h
        rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rfl
  · rintro rfl
    simp [qosMismatches]

/-- Every `QoSSetting` maps to a distinct configuration setter name
(`req~ssr-mode-init-failure-names-setter~1`). -/
theorem qosSetting_setter_injective (a b : QoSSetting) (h : a.setter = b.setter) : a = b := by
  cases a <;> cases b <;> simp [QoSSetting.setter] at h <;> rfl

/-- Whenever `r.requested ≠ r.offered` is reached in `ordinary`, the refusal carries a nonempty
list of differing `QoS` settings in `Cause.qosMismatch` (leaving `Cause.capability` untouched)
and survives `buildRoute` in every strict-mode state (`req~ssr-mode-entry-route-refused~1`,
`req~ssr-mode-entry-refusal-names-route~1`, `req~ssr-mode-entry-refusal-names-setting~1`). -/
theorem ordinary_qos_mismatch_named (m : Mode) (r : Route) (e : Evidence)
    (hDead : (r.requested.timing.bind deadlineError).isSome = false)
    (hBoth : (r.requested.timing.isSome && r.requested.eventOnly) = false)
    (hDepth : r.requested.depth ≠ 0) (hNe : r.requested ≠ r.offered) :
    ordinary r e = some (.qosMismatch (qosMismatches r.requested r.offered)) ∧
    qosMismatches r.requested r.offered ≠ [] ∧
    (buildRoute m r e).error = some (.qosMismatch (qosMismatches r.requested r.offered)) := by
  have hOrd : ordinary r e = some (.qosMismatch (qosMismatches r.requested r.offered)) := by
    simp [ordinary, hDead, hBoth, hDepth, hNe]
  have hNonEmpty : qosMismatches r.requested r.offered ≠ [] := fun hNil =>
    hNe ((qosMismatches_eq_nil_iff r.requested r.offered).mp hNil)
  exact ⟨hOrd, hNonEmpty, mandatory_refusal m r e _ hOrd⟩

/-- Distinct single-field `QoSSetting` values yield distinct `Cause.qosMismatch` refusals, and
every `Cause.qosMismatch` stays distinct from nullary `Cause.capability`
(`req~ssr-mode-entry-refusal-names-setting~1`). -/
theorem qos_mismatch_injective_and_distinct_from_capability (s₁ s₂ : QoSSetting) (hNe : s₁ ≠ s₂) :
    Cause.qosMismatch [s₁] ≠ Cause.qosMismatch [s₂] ∧
    Cause.qosMismatch [s₁] ≠ Cause.capability := by
  refine ⟨?_, ?_⟩
  · intro h; cases h; exact hNe rfl
  · intro h; cases h

/-! ## Universal laws for `selectMode`, `Ack.revisions`, `Ack.singleRevision`,
`Route.claimConfigurations`, `conflicts`, `UseSite.wrongBinding`, `earlyClock`,
and `ClaimSupport.missing` -/

/-- Exact unlocked `selectMode` table for every explicit `Mode`, pinning `.off`, `.report`,
`.enforce` and refusing `.locked`. -/
theorem selectMode_unlocked_all (m : Mode) :
    selectMode false (some m) =
      match m with
      | .off => some .off
      | .report => some .report
      | .enforce => some .enforce
      | .locked => none := by
  cases m <;> rfl

/-- Exact locked `selectMode` table for every explicit `Mode`, accepting only `.locked` and
refusing `.off`, `.report`, `.enforce`. -/
theorem selectMode_locked_all (m : Mode) :
    selectMode true (some m) =
      match m with
      | .locked => some .locked
      | .off | .report | .enforce => none := by
  cases m <;> rfl

/-- On an unlocked build, an omitted request selects `.off` uniquely. -/
theorem selectMode_unlocked_none (s : Selection false) :
    selectMode false none = some s ↔ s = .off := by
  cases s <;> simp [selectMode]

/-- On a locked build, an omitted request selects `.locked` uniquely. -/
theorem selectMode_locked_none (s : Selection true) :
    selectMode true none = some s ↔ s = .locked := by
  cases s <;> simp [selectMode]

/-- Whenever `selectMode` accepts an explicit `some m`, the resulting selection recovers `m`. -/
theorem selectMode_some_mode_eq (locked : Bool) (m : Mode) (s : Selection locked)
    (h : selectMode locked (some m) = some s) :
    s.mode = m := by
  cases locked <;> cases m <;> simp [selectMode] at h <;> subst h <;> rfl

/-- Explicit `suppliedRevisions` are projected verbatim by `Ack.revisions`. -/
theorem ack_revisions_supplied (a : Ack) (rs : List (Option Nat))
    (h : a.suppliedRevisions = some rs) :
    Ack.revisions a = rs := by
  simp [Ack.revisions, h]

/-- With omitted `suppliedIds` and `suppliedRevisions`, `Ack.revisions` is `[some a.revision]`. -/
theorem ack_revisions_default_single (a : Ack)
    (hids : a.suppliedIds = none) (hrevs : a.suppliedRevisions = none) :
    Ack.revisions a = [some a.revision] := by
  simp [Ack.revisions, Ack.ids, hids, hrevs]

/-- With explicit `suppliedIds` and omitted `suppliedRevisions`, `Ack.revisions` pairs each id
with `some a.revision`. -/
theorem ack_revisions_default_suppliedIds (a : Ack) (ids : List (Option Source × Nat))
    (hids : a.suppliedIds = some ids) (hrevs : a.suppliedRevisions = none) :
    Ack.revisions a = ids.map (fun _ => some a.revision) := by
  simp [Ack.revisions, Ack.ids, hids, hrevs]

/-- When `suppliedRevisions = none`, `Ack.revisions` has the same length as `a.ids`. -/
theorem ack_revisions_default_length (a : Ack) (hrevs : a.suppliedRevisions = none) :
    (Ack.revisions a).length = a.ids.length := by
  simp [Ack.revisions, hrevs]

/-- Default single-deviation record yields `Ack.singleRevision a = some a.revision`. -/
theorem ack_singleRevision_default (a : Ack)
    (hids : a.suppliedIds = none) (hrevs : a.suppliedRevisions = none) :
    Ack.singleRevision a = some a.revision := by
  simp [Ack.singleRevision, Ack.revisions, Ack.ids, hids, hrevs]

/-- Explicit single `some r` revision is returned by `Ack.singleRevision`. -/
theorem ack_singleRevision_singleton_some (a : Ack) (r : Nat)
    (h : a.suppliedRevisions = some [some r]) :
    Ack.singleRevision a = some r := by
  simp [Ack.singleRevision, Ack.revisions, h]

/-- Explicit single missing revision `[none]` yields `Ack.singleRevision = none`. -/
theorem ack_singleRevision_singleton_none (a : Ack)
    (h : a.suppliedRevisions = some [none]) :
    Ack.singleRevision a = none := by
  simp [Ack.singleRevision, Ack.revisions, h]

/-- Empty `suppliedRevisions = some []` yields `Ack.singleRevision = none`. -/
theorem ack_singleRevision_empty (a : Ack) (h : a.suppliedRevisions = some []) :
    Ack.singleRevision a = none := by
  simp [Ack.singleRevision, Ack.revisions, h]

/-- Bundled revisions (length `≥ 2`) always yield `Ack.singleRevision = none`. -/
theorem ack_singleRevision_bundled (a : Ack) (x y : Option Nat) (xs : List (Option Nat))
    (h : a.suppliedRevisions = some (x :: y :: xs)) :
    Ack.singleRevision a = none := by
  simp [Ack.singleRevision, Ack.revisions, h]

/-- Exact characterization of `Ack.singleRevision a = some r`. -/
theorem ack_singleRevision_eq_some_iff (a : Ack) (r : Nat) :
    Ack.singleRevision a = some r ↔ Ack.revisions a = [some r] := by
  unfold Ack.singleRevision
  cases h : Ack.revisions a with
  | nil => simp
  | cons x xs =>
    cases x with
    | none => simp
    | some v =>
      cases xs with
      | nil => simp
      | cons y ys => simp

/-- When neither `finite` nor `assurance` is requested, `Route.claimConfigurations` is empty. -/
theorem route_claimConfigurations_none (r : Route)
    (hf : r.finite = none) (ha : r.assurance = none) :
    Route.claimConfigurations r = [] := by
  simp [Route.claimConfigurations, hf, ha]

/-- Active timing claim alone projects only `timingSupport.configuration`. -/
theorem route_claimConfigurations_timing_only (r : Route) (c : Claim) (cfg : Source)
    (hf : r.finite = some c) (ha : r.assurance = none)
    (hc : r.timingSupport.configuration = .given cfg) :
    Route.claimConfigurations r = [cfg] := by
  simp [Route.claimConfigurations, hf, ha, hc, Field.toOption]

/-- Active assurance claim alone projects only `assuranceSupport.configuration`. -/
theorem route_claimConfigurations_assurance_only (r : Route) (lv : SafetyLevel) (cfg : Source)
    (hf : r.finite = none) (ha : r.assurance = some lv)
    (hc : r.assuranceSupport.configuration = .given cfg) :
    Route.claimConfigurations r = [cfg] := by
  simp [Route.claimConfigurations, hf, ha, hc, Field.toOption]

/-- Both active timing and assurance claims project both configurations in order. -/
theorem route_claimConfigurations_both_given (r : Route) (c : Claim) (lv : SafetyLevel)
    (cfgT cfgA : Source) (hf : r.finite = some c) (ha : r.assurance = some lv)
    (hct : r.timingSupport.configuration = .given cfgT)
    (hca : r.assuranceSupport.configuration = .given cfgA) :
    Route.claimConfigurations r = [cfgT, cfgA] := by
  simp [Route.claimConfigurations, hf, ha, hct, hca, Field.toOption]

/-- Absent timing and assurance configurations always yield an empty `Route.claimConfigurations`. -/
theorem route_claimConfigurations_absent_empty (r : Route) (aT aA : Absence)
    (hct : r.timingSupport.configuration = .absent aT)
    (hca : r.assuranceSupport.configuration = .absent aA) :
    Route.claimConfigurations r = [] := by
  cases r.finite <;> cases r.assurance <;>
    simp [Route.claimConfigurations, hct, hca, Field.toOption]

/-- A single route has no pairwise `conflicts`. -/
theorem conflicts_singleton (a : Route) : conflicts [a] = [] := by
  simp [conflicts, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- Two routes with distinct `routeId`s produce no `conflicts`. -/
theorem conflicts_pair_distinct_routeId (a b : Route) (hne : a.routeId ≠ b.routeId) :
    conflicts [a, b] = [] := by
  simp [conflicts, disagreements, hne, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- Two routes with identical requested `QoS` produce no `conflicts`. -/
theorem conflicts_pair_same_qos (a b : Route) (hq : a.requested = b.requested) :
    conflicts [a, b] = [] := by
  by_cases hid : a.routeId = b.routeId
  · simp [conflicts, disagreements, hid, hq, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop]
  · simp [conflicts, disagreements, hid, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- Every disagreement between two routes with the same `routeId` appears in `conflicts [a, b]`. -/
theorem conflicts_pair_same_routeId_mem (a b : Route) (k : Shared)
    (hk : k ∈ disagreements a b) :
    (a.routeId, k) ∈ conflicts [a, b] := by
  simp only [conflicts, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  left
  exact ⟨b, rfl, k, hk, rfl⟩

/-- Prepending another route preserves every conflict already present in `conflicts rest`. -/
theorem conflicts_cons_tail_mem (a : Route) (rest : List Route) (x : Nat × Shared)
    (hx : x ∈ conflicts rest) :
    x ∈ conflicts (a :: rest) := by
  simp only [conflicts, List.mem_eraseDups, List.mem_append]
  exact Or.inr hx

/-- `UseSite.wrongBinding` is `true` whenever `u.role` is not in `u.permitted`. -/
theorem useSite_wrongBinding_true_of_unpermitted (u : UseSite) (h : u.role ∉ u.permitted) :
    UseSite.wrongBinding u = true := by
  simp [UseSite.wrongBinding, h]

/-- `UseSite.wrongBinding` is `true` whenever `declaredRole` names a role different from `role`. -/
theorem useSite_wrongBinding_true_of_declared_mismatch (u : UseSite) (d : Nat)
    (hd : u.declaredRole = some d) (hne : d ≠ u.role) :
    UseSite.wrongBinding u = true := by
  simp [UseSite.wrongBinding, hd, hne]

/-- `UseSite.wrongBinding` is `false` when `u.role ∈ u.permitted` and `declaredRole = none`. -/
theorem useSite_wrongBinding_false_of_permitted_none (u : UseSite)
    (hp : u.role ∈ u.permitted) (hd : u.declaredRole = none) :
    UseSite.wrongBinding u = false := by
  simp [UseSite.wrongBinding, hp, hd]

/-- `UseSite.wrongBinding` is `false` when `u.role ∈ u.permitted` and `declaredRole = some role`. -/
theorem useSite_wrongBinding_false_of_permitted_matching (u : UseSite)
    (hp : u.role ∈ u.permitted) (hd : u.declaredRole = some u.role) :
    UseSite.wrongBinding u = false := by
  simp [UseSite.wrongBinding, hp, hd]

/-- Exact characterization of `UseSite.wrongBinding u = false`. -/
theorem useSite_wrongBinding_eq_false_iff (u : UseSite) :
    UseSite.wrongBinding u = false ↔
      u.role ∈ u.permitted ∧ ∀ d, u.declaredRole = some d → d = u.role := by
  cases hd : u.declaredRole with
  | none => simp [UseSite.wrongBinding, hd]
  | some d => simp [UseSite.wrongBinding, hd]

/-- Unfolded form of `earlyClock` over `Option.any`. -/
theorem earlyClock_eq_any (utcNs : Option Nat) (d : Nat) :
    earlyClock utcNs d = utcNs.any (fun t => t < d * 86400000000000) := rfl

/-- An absent wall clock never triggers `earlyClock`. -/
theorem earlyClock_none (d : Nat) : earlyClock none d = false := rfl

/-- Any UTC timestamp strictly before midnight of `releaseDay` triggers `earlyClock`. -/
theorem earlyClock_some_lt_true (t d : Nat) (hlt : t < d * 86400000000000) :
    earlyClock (some t) d = true := by
  rw [earlyClock_eq_any, Option.any_some]
  exact decide_eq_true hlt

/-- Any UTC timestamp at or after midnight of `releaseDay` does not trigger `earlyClock`. -/
theorem earlyClock_some_ge_false (t d : Nat) (hle : d * 86400000000000 ≤ t) :
    earlyClock (some t) d = false := by
  rw [earlyClock_eq_any, Option.any_some]
  exact decide_eq_false (Nat.not_lt.mpr hle)

/-- Exact midnight boundary for `earlyClock`: `d * 86400000000000 - 1` is early (`true`) while
`d * 86400000000000` is not (`false`) for every `0 < d`. -/
theorem earlyClock_exact_boundary (d : Nat) (hd : 0 < d) :
    earlyClock (some (d * 86400000000000 - 1)) d = true ∧
      earlyClock (some (d * 86400000000000)) d = false := by
  have hpos : 0 < d * 86400000000000 := Nat.mul_pos hd (by omega)
  have hlt : d * 86400000000000 - 1 < d * 86400000000000 := Nat.sub_lt hpos (by omega)
  exact ⟨earlyClock_some_lt_true _ d hlt, earlyClock_some_ge_false _ d (Nat.le_refl _)⟩

/-- For epoch day `0`, `earlyClock` is always `false`. -/
theorem earlyClock_day_zero (utcNs : Option Nat) : earlyClock utcNs 0 = false := by
  cases utcNs <;> simp [earlyClock]

/-- Timing claim with absent `phases` pins `ClaimSupport.missing = some .phases`. -/
theorem claimSupport_missing_phases (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (a : Absence) (hp : c.phases = .absent a) :
    ClaimSupport.missing r .timing c e others = some .phases := by
  simp [ClaimSupport.missing, hp, Field.toOption]

/-- Timing claim with present `phases` and absent `reset` pins `some .reset`. -/
theorem claimSupport_missing_reset (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (ps : List Nat) (a : Absence)
    (hp : c.phases = .given ps) (hr : c.reset = .absent a) :
    ClaimSupport.missing r .timing c e others = some .reset := by
  simp [ClaimSupport.missing, hp, hr, Field.toOption]

/-- Timing claim with present `phases`/`reset` and absent `faults` pins `some .faults`. -/
theorem claimSupport_missing_faults (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (ps : List Nat) (dom : Domain) (a : Absence)
    (hp : c.phases = .given ps) (hr : c.reset = .given dom) (hf : c.faults = .absent a) :
    ClaimSupport.missing r .timing c e others = some .faults := by
  simp [ClaimSupport.missing, hp, hr, hf, Field.toOption]

/-- Assurance claim with absent `record` pins `some .record` directly. -/
theorem claimSupport_missing_record_assurance (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (a : Absence) (hrec : c.record = .absent a) :
    ClaimSupport.missing r .assurance c e others = some .record := by
  simp [ClaimSupport.missing, hrec, Field.toOption]

/-- Timing claim with present `phases`/`reset`/`faults` and absent `record` pins `some .record`. -/
theorem claimSupport_missing_record_timing (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (ps fs : List Nat) (dom : Domain) (a : Absence)
    (hp : c.phases = .given ps) (hr : c.reset = .given dom)
    (hf : c.faults = .given fs) (hrec : c.record = .absent a) :
    ClaimSupport.missing r .timing c e others = some .record := by
  simp [ClaimSupport.missing, hp, hr, hf, hrec, Field.toOption]

/-- Non-established record state pins `some (.state st)`. -/
theorem claimSupport_missing_state (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src : Source) (st : EvidenceState)
    (hrec : c.record = .given (src, st)) (hst : st ≠ .established) :
    ClaimSupport.missing r .assurance c e others = some (.state st) := by
  simp [ClaimSupport.missing, hrec, hst, Field.toOption]

/-- Established record whose source is not in `r.sources` pins `some (.stale src)`. -/
theorem claimSupport_missing_stale (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src : Source)
    (hrec : c.record = .given (src, .established)) (hmem : src ∉ r.sources) :
    ClaimSupport.missing r .assurance c e others = some (.stale src) := by
  simp [ClaimSupport.missing, hrec, hmem, Field.toOption]

/-- Established in-source record with absent `configuration` pins `some .configuration`. -/
theorem claimSupport_missing_configuration (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src : Source) (a : Absence)
    (hrec : c.record = .given (src, .established)) (hmem : src ∈ r.sources)
    (hcfg : c.configuration = .absent a) :
    ClaimSupport.missing r .assurance c e others = some .configuration := by
  simp [ClaimSupport.missing, hrec, hmem, hcfg, Field.toOption]

/-- Configuration absent from `r.sources` pins `some (.uninstalled cfg)`. -/
theorem claimSupport_missing_uninstalled (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src cfg : Source)
    (hrec : c.record = .given (src, .established)) (hsrc : src ∈ r.sources)
    (hcfg : c.configuration = .given cfg) (hcfgMem : cfg ∉ r.sources) :
    ClaimSupport.missing r .assurance c e others = some (.uninstalled cfg) := by
  simp [ClaimSupport.missing, hrec, hsrc, hcfg, hcfgMem, Field.toOption]

/-- Installed record and configuration failing `certified` pins `some .unsupported`. -/
theorem claimSupport_missing_unsupported (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src cfg : Source)
    (hrec : c.record = .given (src, .established)) (hsrc : src ∈ r.sources)
    (hcfg : c.configuration = .given cfg) (hcfgMem : cfg ∈ r.sources)
    (hcert : certified r e .assurance c cfg src others = false) :
    ClaimSupport.missing r .assurance c e others = some .unsupported := by
  simp [ClaimSupport.missing, hrec, hsrc, hcfg, hcfgMem, hcert, Field.toOption]

/-- Certified assurance support yields `ClaimSupport.missing = none`. -/
theorem claimSupport_missing_none_assurance (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (src cfg : Source)
    (hrec : c.record = .given (src, .established)) (hsrc : src ∈ r.sources)
    (hcfg : c.configuration = .given cfg) (hcfgMem : cfg ∈ r.sources)
    (hcert : certified r e .assurance c cfg src others = true) :
    ClaimSupport.missing r .assurance c e others = none := by
  simp [ClaimSupport.missing, hrec, hsrc, hcfg, hcfgMem, hcert, Field.toOption]

/-- Certified timing support with present `phases`, `reset`, and `faults` yields `none`. -/
theorem claimSupport_missing_none_timing (r : Route) (c : ClaimSupport) (e : Evidence)
    (others : List Route) (ps fs : List Nat) (dom : Domain) (src cfg : Source)
    (hp : c.phases = .given ps) (hr : c.reset = .given dom) (hf : c.faults = .given fs)
    (hrec : c.record = .given (src, .established)) (hsrc : src ∈ r.sources)
    (hcfg : c.configuration = .given cfg) (hcfgMem : cfg ∈ r.sources)
    (hcert : certified r e .timing c cfg src others = true) :
    ClaimSupport.missing r .timing c e others = none := by
  simp [ClaimSupport.missing, hp, hr, hf, hrec, hsrc, hcfg, hcfgMem, hcert, Field.toOption]

/-! ### `Finding.requirements`: every rule branch -/

/-- A refused neither-ASIL finding carries the refusal classification and both naming rules. -/
theorem requirements_neither_refused (f : Finding)
    (h : f.rule = "req~ssr-qos-neither-asil-refused~2") :
    f.requirements = [f.rule, "req~ssr-qos-neither-asil-refusal-forbidden~1",
      "req~ssr-qos-neither-asil-refusal-names-route~1",
      "req~ssr-qos-neither-asil-refusal-names-endpoint~1"] := by
  simp [Finding.requirements, h]

/-- A reported neither-ASIL finding carries both naming rules and no refusal rule. -/
theorem requirements_neither_reported (f : Finding)
    (h : f.rule = "req~ssr-qos-neither-asil-reported~2") :
    f.requirements = [f.rule, "req~ssr-qos-neither-asil-finding-names-route~1",
      "req~ssr-qos-neither-asil-finding-names-endpoint~1"] := by
  simp [Finding.requirements, h]

/-- A report-mode detection-bound finding names its endpoint and is not refused. -/
theorem requirements_budget_report (f : Finding) (h : f.rule = budgetRule .report) :
    f.requirements = [f.rule, "req~ssr-detection-bound-finding-names-endpoint~2",
      "req~ssr-detection-bound-finding-not-refused~2"] := by
  simp [Finding.requirements, h, budgetRule]

/-- A locked-mode detection-bound finding names its endpoint and carries nothing else. -/
theorem requirements_budget_locked (f : Finding) (h : f.rule = budgetRule .locked) :
    f.requirements = [f.rule, "req~ssr-detection-bound-finding-names-endpoint~2"] := by
  simp [Finding.requirements, h, budgetRule]

/-- An ending-path finding serves the declared-graph ending-path rule. -/
theorem requirements_ending_path (f : Finding)
    (h : f.rule = "req~ssr-strict-rule-ending-path~2") :
    f.requirements = [f.rule, "req~ssr-strict-rules-declared-graph-ending-path~3"] := by
  simp [Finding.requirements, h, budgetRule]

/-- Any other rule serves only itself. -/
theorem requirements_other (f : Finding)
    (h1 : f.rule ≠ "req~ssr-qos-neither-asil-refused~2")
    (h2 : f.rule ≠ "req~ssr-qos-neither-asil-reported~2")
    (h3 : f.rule ≠ budgetRule .report) (h4 : f.rule ≠ budgetRule .locked)
    (h5 : f.rule ≠ "req~ssr-strict-rule-ending-path~2") :
    f.requirements = [f.rule] := by
  simp [Finding.requirements, h1, h2, h3, h4, h5]

end UPProtocol.Safety
