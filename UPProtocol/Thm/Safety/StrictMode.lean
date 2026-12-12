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
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc `req~ssr-strict-report~1`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-unestablished-refused~1`, `req~ssr-detection-bound-refused~1`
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
  cases q : i.qualifier <;> simp [reached, used, q, unknown, finding, failure]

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
  split at h
  · rcases List.mem_cons.mp h with eq | tail
    · rw [eq]
    · exact (List.mem_append.mp tail).elim (issues f) (checks _)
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

/-- In active states the same budget rule runs and is enforced only where required. -/
theorem active_budget (m : Mode) (r : Route) (e : Evidence)
    (active : m ≠ .off) (bad : overBudget r = true) :
    ∃ f ∈ inspectRoute m r e, f.severity = .forbidden ∧
      (dispatch m f = some (.route r.routeId) ↔ m = .enforce ∨ m = .locked) := by
  simp only [inspectRoute, active, bad, ite_false, ite_true]
  refine ⟨_, List.mem_cons_self, rfl, ?_⟩
  cases m <;> simp [dispatch]

/-- Every reached record enters the report, even if a separate mandatory check failed. -/
theorem reached_reported (m : Mode) (r : Route) (e : Evidence) (i : Issue)
    (active : m ≠ .off) (mem : i ∈ e.issues) (hit : reached r i = true) :
    finding r.routeId e.acks i ∈ (buildRoute m r e).findings := by
  have present := List.mem_map_of_mem (f := finding r.routeId e.acks)
    (List.mem_filter.mpr ⟨mem, hit⟩)
  simp only [buildRoute, inspectRoute, active, ite_false]
  split
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ present)
  · exact List.mem_append_left _ present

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

end UPProtocol.Safety
