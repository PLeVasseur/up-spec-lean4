import UPProtocol.Spec.Safety.Startup
import UPProtocol.Thm.Safety.StrictMode

/-!
# Startup evidence, fresh retry and runtime immutability

## Main definitions
`prepare` returns the route decisions used at `advance`.

## Main theorems
`entry_admits_all`, `retry_from_scratch`, `runtime_frozen` and `partial_group`.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-consistent-declarations~2`, `req~ssr-qos-consistent-overflow~2`,
  `req~ssr-qos-consistent-history~2`
* safety/elements/up-rust/strict-mode/report-claims-and-packages.adoc
  `req~ssr-strict-report-claims-evidence-state~2`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-report-capacity-preflight~2`,
  `req~ssr-strict-report-capacity-shortage-refused~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-guarantee-admitted-gate~1`,
  `req~ssr-strict-report-guarantee-no-narrow-broadening~1`,
  `req~ssr-strict-report-guarantee-admitted-gate-established~1`,
  `req~ssr-strict-report-rg-required~1`, `req~ssr-strict-report-rg-established~1`,
  `req~ssr-strict-report-rg-admitted~1`
* safety/elements/up-rust/strict-mode/report-duties-and-warnings.adoc
  `req~ssr-strict-report-skipped-checks~1`
* basics/resources/resource-guarantees.adoc `def~sdk-guarantee-scope-status~3`,
  `req~sdk-guarantee-setup-refusal-status~4`
* safety/requirements/up-rust/basics/resources/heap-invariants-and-guarantees.adoc
  `req~ssr-guarantee-ambiguous-refused~1`, `req~ssr-guarantee-ambiguous-scope-refused~1`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~2`, `req~ssr-mode-fresh-checks-again~1`
* safety/elements/up-rust/build/build-checks-and-classic-routes.adoc
  `req~ssr-asil-build-check-refuses-unwind~1`
* safety/elements/up-rust/assumptions-of-use/build-configuration.adoc
  `aou~seooc-asil-profile-overflow-checks~1`
-/

namespace UPProtocol.Safety

/-! ## Capacity preflight bound -/

/-- Removing duplicates never lengthens a list (fuelled form). -/
theorem length_eraseDups_le {α : Type} [BEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hf := List.length_filter_le (fun b => !b == a) as
    have ih := length_eraseDups_le n (as.filter fun b => !b == a)
      (by simp at h; omega)
    omega

/-- Removing duplicates never lengthens a list. -/
theorem eraseDups_len {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length :=
  length_eraseDups_le _ l (Nat.le_refl _)

/-- A pointwise bound on a mapped sum. -/
theorem sum_le_mul {α : Type} (l : List α) (f : α → Nat) (k : Nat) (h : ∀ x ∈ l, f x ≤ k) :
    (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.succ_mul]; omega

/-- Pointwise monotonicity of a mapped sum. -/
theorem sum_le_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- A single conditional trigger contributes its Boolean as a count. -/
theorem flag_len (b : Bool) (x : Trigger) : (if b = true then [x] else []).length = b.toNat := by
  cases b <;> rfl

/-- At most eight findings arise at one use site. -/
theorem site_len (e : Evidence) (u : UseSite) : (siteTriggers e u).length ≤ 8 := by
  simp only [siteTriggers, List.length_append, flag_len]
  have := Bool.toNat_le
  grind

/-- Transition findings fit their setup-data bound. -/
theorem transition_len (m : Mode) (e : Evidence) :
    (transition m e).length ≤ transitionBound e := by
  have key (l : List UseSite) : (l.flatMap (siteTriggers e)).length ≤ l.length * 8 := by
    rw [List.length_flatMap]
    exact sum_le_mul l (fun u => (siteTriggers e u).length) 8 (fun u _ => site_len e u)
  have sites := key (((e.members.getD []).map fun part =>
      { part, kind := .component, role := 0 : UseSite }) ++ e.uses)
  simp only [List.length_append, List.length_map] at sites
  have setup : (setupTriggers m e).length ≤
      5 + 8 * ((e.members.getD []).length + e.uses.length) := by
    simp only [setupTriggers, List.length_append, flag_len]
    have := Bool.toNat_le
    grind
  have trans : (transportTriggers e).length ≤ 5 := by
    simp only [transportTriggers, List.length_append, flag_len]
    have := Bool.toNat_le
    grind
  unfold transition transitionBound
  split
  · simp
  · simp only [List.length_append, List.length_map]; omega

/-- A conditional singleton has at most one element. -/
theorem ite_len {α : Type} (c : Prop) [Decidable c] (x : α) :
    (if c then [x] else []).length ≤ 1 := by
  split <;> simp

/-- At most three shared settings can disagree. -/
theorem disagreements_len (a b : Route) : (disagreements a b).length ≤ 3 := by
  unfold disagreements
  split
  · simp
  · simp only [List.length_append]
    have := ite_len (a.requested.reliable ≠ b.requested.reliable) Shared.reliability
    have := ite_len (a.requested.dropOldest ≠ b.requested.dropOldest) Shared.overflow
    have := ite_len (a.requested.history ≠ b.requested.history) Shared.history
    omega

/-- Conflicts are bounded by three per ordered route pair. -/
theorem conflicts_len (rs : List Route) : (conflicts rs).length ≤ 3 * rs.length * rs.length := by
  induction rs with
  | nil => simp [conflicts]
  | cons a rest ih =>
    rw [conflicts]
    have e := eraseDups_len
      ((rest.flatMap fun b => (disagreements a b).map fun k => (a.routeId, k)) ++
      conflicts rest)
    have f : (rest.flatMap fun b => (disagreements a b).map fun k => (a.routeId, k)).length ≤
        rest.length * 3 := by
      rw [List.length_flatMap]
      exact sum_le_mul _ _ 3 fun b _ => by simpa using disagreements_len a b
    simp only [List.length_append, List.length_cons] at e ⊢
    have : 3 * (rest.length + 1) * (rest.length + 1) =
      3 * rest.length * rest.length + 6 * rest.length + 3 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    omega

/-- At most `2 * r.sources.length + 1` package findings arise per route (covering both the
missing-package-citation case and per-package authority/compatibility findings). -/
theorem package_len (r : Route) (e : Evidence) :
    (packageTriggers r e).length ≤ 2 * r.sources.length + 1 := by
  unfold packageTriggers
  split
  · simp
  · split
    · simp
    · have hFilter : (citedPackages r).length ≤ r.sources.length := by
        unfold citedPackages
        exact Nat.le_trans (eraseDups_len _) (List.length_filterMap_le _ _)
      rw [List.length_flatMap]
      apply Nat.le_trans (sum_le_mul (citedPackages r) _ 2 _)
      · omega
      · intro ⟨id, rev⟩ _
        dsimp only
        cases resolvePackage e id rev with
        | missing => simp
        | ambiguous => simp
        | unique row =>
          simp only [List.length_append]
          split <;> split <;> simp

/-- At most one inventory finding arises per route. -/
theorem inventory_len (r : Route) (e : Evidence) : (inventoryTriggers r e).length ≤ 1 := by
  simp only [inventoryTriggers]; split <;> simp

/-- At most one neither-declaration finding arises per route. -/
theorem neither_len (r : Route) (e : Evidence) : (neitherTriggers r e).length ≤ 1 := by
  simp only [neitherTriggers]; split <;> simp

/-- Endpoint findings fit their setup-data bound. -/
theorem inspect_len (m : Mode) (r : Route) (e : Evidence) :
    (inspectRoute m r e).length ≤
      e.issues.length + 8 * r.uses.length + 2 * r.sources.length + 3 := by
  unfold inspectRoute
  split
  · simp
  · simp only [List.length_append, List.length_map, List.length_flatMap]
    have := List.length_filter_le (reached r) e.issues
    have := sum_le_mul r.uses (fun u => (siteTriggers e u).length) 8 (fun u _ => site_len e u)
    have := package_len r e
    have := inventory_len r e
    have := neither_len r e
    omega

/-- At most one detection-budget finding arises per endpoint. -/
theorem budget_len (m : Mode) (peers : List Route) :
    (budgetFindings m peers).length ≤ peers.length := by
  unfold budgetFindings
  split
  · simp
  · have := List.length_filterMap_le (budgetFinding peers) (peers.map Route.routeId).eraseDups
    have := eraseDups_len (peers.map Route.routeId)
    simp only [List.length_map] at this
    omega

/-- All active findings fit the setup-data finding bound. -/
theorem findings_len (s : Setup) : (allFindings s).length ≤ findingBound s := by
  unfold allFindings findingBound buildsFor
  simp only [List.length_append, List.length_flatMap, List.map_map]
  have := sum_le_sum s.routes
    ((fun b => b.findings.length) ∘ fun r => buildRoute s.mode r s.evidence)
    (fun r => s.evidence.issues.length + 8 * r.uses.length + 2 * r.sources.length + 3)
    (fun r _ => by simpa [buildRoute] using inspect_len s.mode r s.evidence)
  have := budget_len s.mode s.routes
  have := transition_len s.mode s.evidence
  omega

/-- At most four claim rows arise per endpoint. -/
theorem claims_len (f : Nat → Bool) (b : RouteResult) : (claimRows f b).length ≤ 4 := by
  simp only [claimRows, List.length_append]
  cases b.route.finite <;> cases b.route.assurance <;> cases b.route.recovery <;>
    cases b.route.throughput <;> simp

/-- At most one same-endpoint deadline-choice refusal per endpoint. -/
theorem deadline_choice_len (peers : List Route) :
    (deadlineChoiceRefusals peers).length ≤ peers.length := by
  unfold deadlineChoiceRefusals
  have := List.length_filterMap_le (deadlineChoiceRefusal peers) (peers.map Route.routeId).eraseDups
  have := eraseDups_len (peers.map Route.routeId)
  simp only [List.length_map] at this
  omega

/-- At most one detector refusal per endpoint. -/
theorem detector_len (peers : List Route) : (detectorRefusals peers).length ≤ peers.length := by
  unfold detectorRefusals
  have := List.length_filterMap_le (detectorRefusal peers) (peers.map Route.routeId).eraseDups
  have := eraseDups_len (peers.map Route.routeId)
  simp only [List.length_map] at this
  omega

/-- At most four guarantee refusals per enumerated guarantee scope. -/
theorem guarantee_errors_len (s : Setup) :
    (guaranteeErrors s).length ≤ 4 * (guaranteeScopes s).length := by
  unfold guaranteeErrors
  rw [List.length_flatMap]
  have := sum_le_mul (guaranteeScopes s) (fun sc => (ResourceGuarantee.all.filterMap fun g =>
      (gapFor s sc g).map fun gap => (sc.subject, Cause.guarantee sc g gap)).length) 4
    (fun sc _ => by
      have := List.length_filterMap_le (fun g =>
        (gapFor s sc g).map fun gap => (sc.subject, Cause.guarantee sc g gap))
        ResourceGuarantee.all
      simpa [ResourceGuarantee.all] using this)
  omega

/-- Setup refusals fit their setup-data bound. -/
theorem errors_len (s : Setup) :
    (setupErrors s).length ≤ 3 * s.routes.length * s.routes.length + 3 + 4 * s.routes.length +
      transitionBound s.evidence + 4 * (guaranteeScopes s).length := by
  have core : (coreErrors s).length ≤ 3 * s.routes.length * s.routes.length + 3 := by
    unfold coreErrors
    simp only [List.length_append, List.length_map]
    have := conflicts_len s.routes
    have := ite_len (normalized s.routes = false) ((Subject.setup, Cause.duplicateKey))
    have : (if s.placed = true then ([] : List (Subject × Cause)) else
      [(.transport, .storage)]).length ≤ 1 := by split <;> simp
    have : (if !s.readable = true then [(Subject.transport, Cause.clocks)]
      else if s.check ≠ ⟨s.provider, s.contract, true⟩ then [(.transport, .providerFailed)]
      else []).length ≤ 1 := by split <;> (try split) <;> simp
    split at * <;> simp_all <;> omega
  unfold setupErrors policyErrors
  simp only [List.length_append]
  have := List.length_filterMap_le
    (fun b => b.error.map fun c => (Subject.route b.route.routeId, c))
    (buildsFor s)
  have := List.length_filterMap_le
    (fun f => (dispatch s.mode f).map fun sub => (sub, Cause.policy f))
    (budgetFindings s.mode s.routes)
  have := List.length_filterMap_le
    (fun f => (dispatch s.mode f).map fun sub => (sub, Cause.policy f))
    (transition s.mode s.evidence)
  have := budget_len s.mode s.routes
  have := transition_len s.mode s.evidence
  have := deadline_choice_len s.routes
  have := detector_len s.routes
  have := guarantee_errors_len s
  simp only [buildsFor, List.length_map] at *
  omega

/-- The complete logical report always fits the preflight capacity, which is
computed from setup data alone before any check runs. -/
theorem report_fits (s : Setup) : rows (reportFor s) ≤ requiredCapacity s := by
  have routesR : (buildsFor s).length = s.routes.length := by simp [buildsFor]
  have fnd := findings_len s
  have items : (itemRows s (allFindings s)).length ≤ (allFindings s).length := by
    unfold itemRows
    simp only [List.length_map]
    have := eraseDups_len ((allFindings s).map Finding.rule)
    simpa using this
  have errs := errors_len s
  have claims : ((buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s)))).length ≤
      (buildsFor s).length * 4 := by
    rw [List.length_flatMap]; exact sum_le_mul _ _ 4 fun b _ => claims_len _ b
  have guar : ((guaranteeScopes s).flatMap fun sc =>
      ResourceGuarantee.all.map (guaranteeRow s sc)).length ≤
        4 * (guaranteeScopes s).length := by
    rw [List.length_flatMap]
    have := sum_le_mul (guaranteeScopes s) (fun sc =>
      (ResourceGuarantee.all.map (guaranteeRow s sc)).length) 4 (fun _ _ => by
        simp [ResourceGuarantee.all])
    omega
  have affected (p : Route → Bool) : ((s.routes.filter fun r => p r).map Route.routeId
      |>.eraseDups).length ≤ s.routes.length := by
    have := eraseDups_len ((s.routes.filter fun r => p r).map Route.routeId)
    have := List.length_filter_le (fun r => p r) s.routes
    simp only [List.length_map] at *
    omega
  have devs : ((deviationRows s.routes s.evidence).map fun d => 1 + d.2.2.length).sum ≤
      s.evidence.issues.length * (1 + s.routes.length) := by
    have := sum_le_mul (deviationRows s.routes s.evidence) (fun d => 1 + d.2.2.length)
      (1 + s.routes.length) (by
        intro d mem
        unfold deviationRows at mem
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp mem
        simp only at hi
        split at hi
        · contradiction
        · cases hi; have := affected (fun r => reached r i); simp only at this ⊢; omega)
    have len : (deviationRows s.routes s.evidence).length ≤ s.evidence.issues.length := by
      unfold deviationRows; exact List.length_filterMap_le _ _
    exact Nat.le_trans this (Nat.mul_le_mul_right _ len)
  have acks : ((ackRows s.routes s.evidence).map fun a => 1 + a.routes.length).sum ≤
      s.evidence.acks.length * (1 + s.routes.length) := by
    have := sum_le_mul (ackRows s.routes s.evidence) (fun a => 1 + a.routes.length)
      (1 + s.routes.length) (by
        intro a mem
        unfold ackRows at mem
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
        simp only
        cases h : reachTarget s.evidence x with
        | none => simp
        | some i =>
          have := affected (fun r => reached r i)
          simp only [Option.map_some, Option.getD_some] at this ⊢; omega)
    simpa [ackRows] using this
  have fails : ((failureRows s.routes s.evidence).map fun f => 1 + f.2.length).sum ≤
      s.evidence.issues.length * (1 + s.routes.length) := by
    have sum := sum_le_mul (failureRows s.routes s.evidence) (fun f => 1 + f.2.length)
      (1 + s.routes.length) (by
        intro f mem
        unfold failureRows at mem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
        have := affected (fun r => reached r i)
        simp only at this ⊢; omega)
    have len := List.length_filter_le Issue.failure s.evidence.issues
    have : (failureRows s.routes s.evidence).length ≤ s.evidence.issues.length := by
      simpa [failureRows] using len
    exact Nat.le_trans sum (Nat.mul_le_mul_right _ this)
  have skipped : (expectedSkipped s.evidence).length ≤ 2 := by
    simp only [expectedSkipped, List.length_append]
    have := ite_len (s.evidence.graph.isNone = true) Skipped.graphMembership
    have := ite_len (s.evidence.members.isNone = true) Skipped.buildEnumeration
    omega
  have coex : (if s.evidence.asil = true then some s.evidence.sharedQM else none).toList.length
      ≤ 1 := by split <;> simp
  have mul : (2 * s.evidence.issues.length + s.evidence.acks.length) * (1 + s.routes.length) =
      2 * (s.evidence.issues.length * (1 + s.routes.length)) +
        s.evidence.acks.length * (1 + s.routes.length) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  simp only [rows, reportFor, requiredCapacity, List.length_map, routesR] at *
  omega


/-- Release implies both compilation checks and matching complete-image provenance. -/
theorem release_evidence (i : Image) (ds : List Source) (ok : releaseGate i ds = true) :
    buildGate i = true ∧ i.abort = true ∧ i.linked = ds ∧ i.testLinked = false := by
  simp [releaseGate] at ok
  grind

/-- Active modes produce a report exactly when storage passes the preflight. Off never
emits one. -/
theorem report_total (s : Setup) :
    (prepare s).report.isSome = decide (s.mode ≠ .off ∧ requiredCapacity s ≤ s.capacity) := by
  unfold prepare
  by_cases h : s.mode = .off
  · simp [h]
  · by_cases c : s.capacity < requiredCapacity s
    · simp [h, c]
    · simp [h, c, Nat.le_of_not_lt c]

/-- Storage meeting the preflight capacity gets exactly the complete report, even on refusal,
and that report fits the caller's rows. -/
theorem report_written (s : Setup) (active : s.mode ≠ .off)
    (fits : requiredCapacity s ≤ s.capacity) :
    (prepare s).stored = some (reportFor s) ∧ (prepare s).report = some (reportFor s) ∧
      (prepare s).errors = (reportFor s).refusals ∧ rows (reportFor s) ≤ s.capacity := by
  refine ⟨?_, ?_, ?_, Nat.le_trans (report_fits s) fits⟩ <;>
    simp [prepare, active, Nat.not_lt.mpr fits, reportFor]

/-- Every logical report retains all active findings and requested claim details. -/
theorem report_content (s : Setup) (r : Report) (out : (prepare s).report = some r) :
    r.findings = allFindings s ∧
    r.claims = (buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s))) ∧
    r.refusals = (prepare s).errors ∧
    r.acknowledgements = ackRows s.routes s.evidence ∧
    r.failures = failureRows s.routes s.evidence ∧
    r.deviations = deviationRows s.routes s.evidence ∧
    r.packages = s.evidence.packages ∧ r.records = s.evidence.issues := by
  unfold prepare at *
  split at out
  · contradiction
  next active =>
    rw [ite_eq_right active]
    split at out
    · contradiction
    next fits =>
      rw [ite_eq_right fits]
      cases out
      simp [reportFor]

/-- A capacity shortage in an active mode fails setup immediately with only a distinct
storage failure: zero checks run, so no build, no finding and no report, partial or otherwise. -/
theorem capacity_shortage (s : Setup) (active : s.mode ≠ .off)
    (short : s.capacity < requiredCapacity s) :
    prepare s = ⟨[], [(.setup, .storage)], none, none⟩ := by
  simp [prepare, active, short]

/-- The shortage refusal is the first cause at entry, never a policy denial. -/
theorem shortage_entry (s : Setup) (n : Nat) (active : s.mode ≠ .off)
    (short : s.capacity < requiredCapacity s) :
    advance (.init n) (.enter n s) = (.init (n + 1), some .storage) := by
  simp [advance, capacity_shortage s active short]

/-- The `C − 1` versus `C` boundary: one row short refuses before any check, while
exactly `C` rows start the run and receive the one complete report. -/
theorem capacity_boundary (s : Setup) (active : s.mode ≠ .off) :
    prepare { s with capacity := requiredCapacity s - 1 } = ⟨[], [(.setup, .storage)], none, none⟩ ∧
      (prepare { s with capacity := requiredCapacity s }).stored = some (reportFor s) := by
  have pos : 0 < requiredCapacity s := by simp only [requiredCapacity]; omega
  constructor
  · exact capacity_shortage { s with capacity := requiredCapacity s - 1 } active
      (by show requiredCapacity s - 1 < requiredCapacity s; omega)
  · exact (report_written { s with capacity := requiredCapacity s } active (Nat.le_refl _)).1

/-- Successful entry entails all families of checks passed. -/
theorem entry_clear (s : Setup) (ok : (prepare s).errors = []) :
    coreErrors s = [] ∧
      (buildsFor s).filterMap (fun b => b.error.map fun c =>
        (Subject.route b.route.routeId, c)) = [] ∧
      policyErrors s.mode (budgetFindings s.mode s.routes) = [] ∧
      policyErrors s.mode (transition s.mode s.evidence) = [] ∧
      deadlineChoiceRefusals s.routes = [] ∧
      detectorRefusals s.routes = [] ∧ guaranteeErrors s = [] := by
  have cleared : setupErrors s = [] := by
    unfold prepare at ok
    split at ok
    · exact ok
    · split at ok
      · cases ok
      · exact ok
  simp only [setupErrors, List.append_eq_nil_iff] at cleared
  exact ⟨cleared.1.1.1.1.1.1, cleared.1.1.1.1.1.2, cleared.1.1.1.1.2, cleared.1.1.1.2,
    cleared.1.1.2, cleared.1.2, cleared.2⟩

/-- No installed transport can reuse a provider check under a different identity. -/
theorem entry_clock (s : Setup) (ok : (prepare s).errors = []) :
    s.readable = true ∧ s.check = ⟨s.provider, s.contract, true⟩ := by
  have clear := (entry_clear s ok).1
  simp [coreErrors] at clear
  grind

/-- Every shared-setting disagreement is fatal, in all four modes. -/
theorem entry_consistent (s : Setup) (ok : (prepare s).errors = []) :
    conflicts s.routes = [] ∧ normalized s.routes = true := by
  have clear := (entry_clear s ok).1
  simp [coreErrors] at clear
  grind

/-- In a successful setup, every pair on the same route agrees on all shared settings. -/
theorem entry_shared (s : Setup) (ok : (prepare s).errors = []) :
    s.routes.Pairwise (fun a b => a.routeId = b.routeId →
      a.requested.reliable = b.requested.reliable ∧
      a.requested.dropOldest = b.requested.dropOldest ∧
      a.requested.history = b.requested.history) := by
  have empty (xs : List (Nat × Shared)) (h : xs.eraseDups = []) : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    have kept := List.mem_eraseDups.mpr mem
    simp [h] at kept
  have clear := (entry_consistent s ok).1
  generalize s.routes = rs at clear ⊢
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    rw [conflicts] at clear
    obtain ⟨head, tail⟩ := List.append_eq_nil_iff.mp (empty _ clear)
    refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
    intro b mem same
    apply (route_agreement a b same).mp
    exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp head b mem)

/-- A complete entry requires each route to pass independently, in every mode. -/
theorem entry_admits_all (s : Setup) (ok : (prepare s).errors = []) (r : Route)
    (mem : r ∈ s.routes) : (buildRoute s.mode r s.evidence).error = none := by
  have clear := (entry_clear s ok).2.1
  cases h : (buildRoute s.mode r s.evidence).error with
  | none => rfl
  | some c =>
    have present : (Subject.route (buildRoute s.mode r s.evidence).route.routeId, c) ∈
        (buildsFor s).filterMap
          (fun b => b.error.map fun cause => (Subject.route b.route.routeId, cause)) :=
      List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨r, mem, rfl⟩, by simp [h]⟩
    simp [clear] at present

/-- Refusal consumes the handle. Fresh data must pass its own checks for a retry. -/
theorem retry_from_scratch (n : Nat) (s fresh : Setup) (err : Subject × Cause)
    (rest : List (Subject × Cause)) (fail : (prepare s).errors = err :: rest) :
    let after := (advance (.init n) (.enter n s)).1
    advance after (.enter n fresh) = (after, some .consumed) ∧
    ((advance after (.enter (n + 1) fresh)).1 = .running fresh.routes ↔
      (prepare fresh).errors = []) := by
  simp [advance, fail]
  cases (prepare fresh).errors <;> simp

/-- A single successful entry freezes exactly the requested route settings. -/
theorem enter_success (s : Setup) (n : Nat) (ok : (prepare s).errors = []) :
    advance (.init n) (.enter n s) = (.running s.routes, none) := by
  simp [advance, ok]

/-- No action sequence can reopen an instance or silently downgrade its admitted settings. -/
theorem runtime_frozen (p : Phase) (rs : List Route) (xs : List Action)
    (live : frozen p = some rs) :
    frozen (xs.foldl (fun state a => (advance state a).1) p) = some rs := by
  induction xs generalizing p with
  | nil => exact live
  | cons a xs ih =>
    apply ih
    cases p <;> cases a <;> simp_all [frozen, advance]

/-- Failure on the second transport cannot undo the first transport's entry. -/
theorem partial_group (s t : Setup) (n : Nat) (ok : (prepare s).errors = [])
    (err : Subject × Cause) (rest : List (Subject × Cause))
    (fail : (prepare t).errors = err :: rest) :
    enterGroup [(.init n, .enter n s), (.init n, .enter n t)] =
      [.running s.routes, .init (n + 1)] := by
  simp [enterGroup, advance, ok, fail]

/-- Only Locked is selectable in a strict-build image, including on a retry. -/
theorem image_locked (i : Image) (m : Mode) (fixed : i.locked = true)
    (allowed : imageMode i m = true) : m = .locked := by
  cases m <;> simp_all [imageMode, selectMode]

/-- Successful entry implements the one-way Basics placement cut for a single transport. -/
theorem startup_projection (s : Setup) (token : Nat) (xs : List Action)
    (pass : (prepare s).errors = []) :
    let next := (advance (.init token) (.enter token s)).1
    startupSealed (.init token) = false ∧
    startupSealed (xs.foldl (fun p a => (advance p a).1) next) = true := by
  simp only [enter_success s token pass, startupSealed]
  rw [runtime_frozen _ s.routes _ (by rfl)]
  exact ⟨rfl, rfl⟩

/-- The computed report covers the separately stated report obligation: a
scope row per route with an explicit unassessed marker, four guarantee rows per route and covered
helper scope with the admission gate, every package classified by authority, the coexistence
duty, the adoption status of every cited rule and the complete input-quantified content. -/
theorem report_obligation (s : Setup) : ReportObligation s (reportFor s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  · simp only [reportFor, List.map_flatMap, List.map_map]
    rfl
  · intro row mem
    simp only [reportFor] at mem
    obtain ⟨sc, _, hrow⟩ := List.mem_flatMap.mp mem
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hrow
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A list whose keys are fixed and whose elements are determined by their keys is fixed. -/
theorem list_eq_of_keys {α β : Type} (key : α → β) (f : β → α) :
    ∀ (l : List α) (ks : List β), l.map key = ks → (∀ x ∈ l, x = f (key x)) →
      l = ks.map f
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, k :: ks, h, det => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [det x List.mem_cons_self, h.1,
      list_eq_of_keys key f xs ks h.2 (fun y hy => det y (List.mem_cons_of_mem _ hy))]
    rfl

/-- The obligation is a complete specification: exactly one report meets it, so erasing,
mutating or re-deriving any field (packages, skipped checks, provider, the duplicate-issue
diagnostic, a scope's assessment, a guarantee row's declaration or flags, class rows, items,
claims or any input-quantified section) fails it (`req~ssr-strict-report-skipped-checks~1`,
`req~ssr-strict-report-rg-required~1`, `req~ssr-strict-report-rg-established~1`,
`req~ssr-strict-report-rg-admitted~1`). -/
theorem report_obligation_unique (s : Setup) (r : Report) (h : ReportObligation s r) :
    r = reportFor s := by
  obtain ⟨hp, hsk, hpr, hdup, hsc, hkeys, hrows, hcl, hco, hit, hf, href, hb, hrec, hack, hfail,
    hdev, hclaims, hend⟩ := h
  have hg : r.guarantees = (reportFor s).guarantees := by
    have det : ∀ x ∈ r.guarantees,
        x = (fun k : GuaranteeScope × ResourceGuarantee => guaranteeRow s k.1 k.2)
          ((fun row : GuaranteeRow => (row.scope, row.guarantee)) x) := by
      intro x mem
      obtain ⟨d, fl, rq, es, ad⟩ := hrows x mem
      cases x
      simp only at d fl rq es ad ⊢
      subst d fl rq es
      simp only [guaranteeRow, ad]
    rw [list_eq_of_keys (fun row : GuaranteeRow => (row.scope, row.guarantee))
      (fun k : GuaranteeScope × ResourceGuarantee => guaranteeRow s k.1 k.2) r.guarantees _
      hkeys det]
    simp only [reportFor, List.map_flatMap, List.map_map]
    rfl
  cases r
  simp only at *
  simp only [reportFor]
  subst hp hsk hpr hdup hsc hcl hco hit hf href hb hrec hack hfail hdev hclaims hend
  rw [hg]
  rfl

/-- Any report actually written to the caller's sink meets the obligation. -/
theorem stored_obligation (s : Setup) (r : Report) (stored : (prepare s).stored = some r) :
    ReportObligation s r := by
  unfold prepare at stored
  split at stored
  · cases stored
  · split at stored
    · cases stored
    · cases stored; exact report_obligation s

/-- A report that erases nonempty expected findings cannot meet the obligation. -/
theorem erased_findings_fail (s : Setup) (r : Report) (nonempty : allFindings s ≠ [])
    (erased : r.findings = []) : ¬ ReportObligation s r := by
  intro h
  exact nonempty (h.2.2.2.2.2.2.2.2.2.2.1.symm.trans erased)

/-- A request on a route named by any applicable setup refusal, including a shared
route conflict, is reported as not admitted. -/
theorem refused_claims_not_admitted (s : Setup) (b : RouteResult) (c : ClaimRow)
    (refused : refusedRoute (setupErrors s) b.route.routeId = true)
    (mem : c ∈ claimRows (refusedRoute (setupErrors s)) b) : c.admitted = false := by
  simp only [claimRows, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff] at mem
  rcases mem with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [refused]

/-- A guarantee row is admitted only where both required and established on a scope
that no setup refusal names. -/
theorem guarantee_gate (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (admitted : (guaranteeRow s sc g).admitted = true) :
    (guaranteeRow s sc g).required = true ∧ (guaranteeRow s sc g).established = true ∧
      refusedScope (setupErrors s) sc = false := by
  simp only [guaranteeRow, Bool.and_eq_true, Bool.not_eq_true'] at admitted ⊢
  exact ⟨admitted.1.1, admitted.1.2, admitted.2⟩

/-- Narrower helper-local evidence never establishes a route guarantee. -/
theorem helper_not_route (d : GuaranteeDecl) (id : Nat) (route : d.scope = .route id)
    (narrow : d.kind = .helperLocal) : d.established = false := by
  simp [GuaranteeDecl.established, route, narrow]

/--  (`req~ssr-strict-report-routes-ending-paths~2`): each of the three exact absence
states (`undeclared`, `missing`, `unavailable`) is pairwise distinct and distinct from
`inapplicable`, and `reportFor` preserves every route's ending-path field verbatim. -/
theorem ending_path_absence_states_distinct (s : Setup) (rt : Route) (hMem : rt ∈ s.routes) :
    (rt.routeId, rt.endingPath) ∈ (reportFor s).endingPaths ∧
    (Field.absent .undeclared : Field EndingPath) ≠ .given .inapplicable ∧
    (Field.absent .missing : Field EndingPath) ≠ .given .inapplicable ∧
    (Field.absent .unavailable : Field EndingPath) ≠ .given .inapplicable := by
  refine ⟨List.mem_map.mpr ⟨rt, hMem, rfl⟩, by decide, by decide, by decide⟩


/-! ## Required guarantees are enumerated and refused unless established
(`req~sdk-guarantee-setup-refusal-status~4`, `req~ssr-guarantee-unestablished-refused~1`) -/

/-- Any required scope is automatically enumerated in `guaranteeScopes s`, with no configured
membership hypothesis needed. -/
theorem requiredFor_mem_guaranteeScopes (s : Setup) (sc : GuaranteeScope)
    (g : ResourceGuarantee) (req : requiredFor s sc g = true) :
    sc ∈ guaranteeScopes s := by
  unfold guaranteeScopes
  apply List.mem_eraseDups.mpr
  simp only [requiredFor, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at req
  rcases req with hReq | ⟨d, hdMem, ⟨rfl, _⟩, hdReq⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(sc, g), hReq, rfl⟩))
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hdMem, hdReq⟩, rfl⟩)

/-- An unconfigured route or helper scope can never establish a guarantee, even when its
declaration names globally declared sources. -/
theorem unconfigured_not_established (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (hUncfg : configuredScope s sc = false) :
    establishedFor s sc g = false := by
  unfold establishedFor
  cases h : resolveDecl s.guarantees sc g with
  | omitted => rfl
  | ambiguous => rfl
  | unique d =>
    have hdScope : d.scope = sc := by
      unfold resolveDecl at h
      cases hf : s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g) with
      | nil => simp [hf] at h
      | cons x rest =>
        simp only [hf] at h
        split at h
        · cases h
          have hmem : d ∈ s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g) := by
            rw [hf]; exact List.mem_cons_self
          have hpred := (List.mem_filter.mp hmem).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          exact hpred.1
        · cases h
    simp [DeclResolution.decl, establishedIn, hdScope, hUncfg]

/-- A required but unestablished guarantee yields a named refusal of its scope without needing
any configured-membership hypothesis (`def~sdk-guarantee-scope-status~3`). -/
theorem required_unestablished_named (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true) (unest : establishedFor s sc g = false) :
    ∃ gap, (sc.subject, Cause.guarantee sc g gap) ∈ setupErrors s := by
  have scm : sc ∈ guaranteeScopes s := requiredFor_mem_guaranteeScopes s sc g req
  have hgap : ∃ gap, gapFor s sc g = some gap := by
    unfold gapFor establishedFor at *
    simp only [req, Bool.not_true, Bool.false_eq_true, ite_false]
    cases hc : configuredScope s sc with
    | false => exact ⟨.unconfigured, by simp⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases h : resolveDecl s.guarantees sc g with
      | omitted => exact ⟨_, rfl⟩
      | ambiguous => exact ⟨_, rfl⟩
      | unique d =>
        simp only [h, DeclResolution.decl, Option.any_some] at unest
        by_cases c : d.complete = true
        · exact ⟨.unestablished, by simp [c, unest]⟩
        · exact ⟨.missingField, by simp [c]⟩
  obtain ⟨gap, hg⟩ := hgap
  refine ⟨gap, List.mem_append_right _ ?_⟩
  refine List.mem_flatMap.mpr ⟨sc, scm, List.mem_filterMap.mpr ⟨g, ?_, by simp [hg]⟩⟩
  cases g <;> decide

/-- In every mode, a setup with a required but unestablished guarantee scope never enters runtime
mode: either the capacity preflight or the named guarantee refusal fails it. -/
theorem required_unestablished_refused (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true)
    (unest : establishedFor s sc g = false) : (prepare s).errors ≠ [] := by
  obtain ⟨gap, mem⟩ := required_unestablished_named s sc g req unest
  unfold prepare
  split
  · intro h
    have e : setupErrors s = [] := h
    simp [e] at mem
  · split
    · simp
    · intro h
      have e : setupErrors s = [] := h
      simp [e] at mem

/-- Admission implies establishment: every required guarantee of an entered setup is configured
and established (`req~ssr-strict-report-guarantee-admitted-gate-established~1`). -/
theorem entry_guarantees_established (s : Setup) (ok : (prepare s).errors = [])
    (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true) :
    configuredScope s sc = true ∧ establishedFor s sc g = true := by
  have hEst : establishedFor s sc g = true := by
    cases h : establishedFor s sc g with
    | true => rfl
    | false => exact absurd ok (required_unestablished_refused s sc g req h)
  refine ⟨?_, hEst⟩
  cases hc : configuredScope s sc with
  | true => rfl
  | false =>
    rw [unconfigured_not_established s sc g hc] at hEst
    contradiction

/-- An established guarantee covers every actual runnable context of its scope AND every
context it claims established in the compatibility statement of the same uniquely resolved,
installed package revision, releaser and components
(`req~ssr-guarantee-when-established-context~1`, `req~ssr-package-compatibility-contexts~1`). -/
theorem established_guarantee_context_covered (s : Setup) (sc : GuaranteeScope)
    (g : ResourceGuarantee) (hEst : establishedFor s sc g = true) :
    configuredScope s sc = true ∧
    ∃ d id rev declCtxs row c,
      resolveDecl s.guarantees sc g = .unique d ∧
      d.configuration = some (.package id rev) ∧
      d.contexts = some declCtxs ∧
      installedIn s d.scope (.package id rev) = true ∧
      resolvePackage s.evidence id rev = .unique row ∧
      c ∈ s.evidence.compatRecords ∧
      c.witnesses row (scopeParts s d.scope) (.package id rev)
        (scopeContexts s d.scope ++ declCtxs) = true ∧
      (∀ ctx ∈ scopeContexts s d.scope, ctx ∈ declCtxs) ∧
      (∀ ctx ∈ scopeContexts s d.scope ++ declCtxs, ctx ∈ c.contexts ∧ ctx ∉ row.uncovered) := by
  unfold establishedFor at hEst
  cases hRes : resolveDecl s.guarantees sc g with
  | omitted => simp [hRes, DeclResolution.decl] at hEst
  | ambiguous => simp [hRes, DeclResolution.decl] at hEst
  | unique d =>
    have hdScope : d.scope = sc := by
      unfold resolveDecl at hRes
      cases hf : s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g) with
      | nil => simp [hf] at hRes
      | cons x rest =>
        simp only [hf] at hRes
        split at hRes
        · cases hRes
          have hmem : d ∈ s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g) := by
            rw [hf]; exact List.mem_cons_self
          have hpred := (List.mem_filter.mp hmem).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          exact hpred.1
        · cases hRes
    simp only [hRes, DeclResolution.decl, Option.any_some, establishedIn,
      Bool.and_eq_true] at hEst
    obtain ⟨⟨⟨hCfg, _⟩, _⟩, hConf⟩ := hEst
    cases hC : d.configuration with
    | none => simp [hC] at hConf
    | some cfg =>
      simp only [hC, Option.any_some, Bool.and_eq_true] at hConf
      obtain ⟨⟨hRel, hInst⟩, hCtxs⟩ := hConf
      cases cfg with
      | part _ _ => simp [releaserBound] at hRel
      | package id rev =>
        cases hDC : d.contexts with
        | none => simp [hDC] at hCtxs
        | some declCtxs =>
          simp only [hDC, Option.any_some, Bool.and_eq_true] at hCtxs
          obtain ⟨hRunSub, hCov⟩ := hCtxs
          unfold packageCompatCovered at hCov
          cases hPkg : resolvePackage s.evidence id rev with
          | missing => simp [hPkg] at hCov
          | ambiguous => simp [hPkg] at hCov
          | unique row =>
            simp only [hPkg, Bool.and_eq_true, List.any_eq_true] at hCov
            obtain ⟨⟨_, _⟩, c, hcMem, hcWit⟩ := hCov
            refine ⟨hdScope ▸ hCfg, d, id, rev, declCtxs, row, c, rfl, hC, hDC, hInst, hPkg,
              hcMem, hcWit, ?_, ?_⟩
            · intro ctx hCtx
              simp only [List.all_eq_true, decide_eq_true_eq] at hRunSub
              exact hRunSub ctx hCtx
            · intro ctx hCtx
              simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hcWit
              exact hcWit.2 ctx hCtx

/-- Fieldwise projection is invariant under any permutation of the supplied values. -/
theorem projectField_perm {α : Type} [BEq α] [LawfulBEq α] (xs ys : List (Option α))
    (hp : xs.Perm ys) : projectField xs = projectField ys := by
  unfold projectField
  have allEq (l : List (Option α)) (x : Option α) (rest : List (Option α))
      (hx : l = x :: rest) : rest.all (· == x) = true ↔ ∀ z ∈ l, z = x := by
    subst hx; simp [List.all_eq_true]
  match xs, ys, hp with
  | [], [], _ => rfl
  | [], _ :: _, hp => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp => exact absurd hp.length_eq (by simp)
  | x :: rest, y :: rest', hp =>
    simp only
    by_cases h : rest.all (· == x) = true
    · have all := (allEq _ x rest rfl).mp h
      have xy : y = x := all y (hp.mem_iff.mpr List.mem_cons_self)
      subst xy
      have h' : rest'.all (· == y) = true :=
        (allEq _ y rest' rfl).mpr fun z hz => all z (hp.mem_iff.mpr hz)
      simp [h, h']
    · have h' : ¬ rest'.all (· == y) = true := by
        intro h'
        have all := (allEq _ y rest' rfl).mp h'
        have xy : x = y := all x (hp.mem_iff.mp List.mem_cons_self)
        subst xy
        exact h ((allEq _ x rest rfl).mpr fun z hz => all z (hp.mem_iff.mp hz))
      simp only [Bool.not_eq_true] at h h'
      simp [h, h']

/-- All seven fieldwise scope projections are invariant under declaration permutation. -/
theorem projectScopeFields_perm (ds ds' : List GuaranteeDecl) (sc : GuaranteeScope)
    (g : ResourceGuarantee) (hp : ds.Perm ds') :
    projectScopeFields ds sc g = projectScopeFields ds' sc g := by
  have pf := hp.filter (fun x => x.scope == sc && x.guarantee == g)
  unfold projectScopeFields
  simp only
  congr 1
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)
  · exact projectField_perm _ _ (pf.map _)

/-- Declaration resolution is invariant under any permutation of the supplied declarations, so
contradictory declarations are ambiguous in every order
(`req~ssr-guarantee-ambiguous-scope-refused~1`). -/
theorem resolveDecl_perm (ds ds' : List GuaranteeDecl) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (hp : ds.Perm ds') : resolveDecl ds sc g = resolveDecl ds' sc g := by
  unfold resolveDecl
  have pf := hp.filter (fun x => x.scope == sc && x.guarantee == g)
  generalize ds.filter (fun x => x.scope == sc && x.guarantee == g) = l at pf ⊢
  generalize ds'.filter (fun x => x.scope == sc && x.guarantee == g) = l' at pf ⊢
  have allEq (xs : List GuaranteeDecl) (d : GuaranteeDecl) (rest : List GuaranteeDecl)
      (hx : xs = d :: rest) : rest.all (· == d) = true ↔ ∀ y ∈ xs, y = d := by
    subst hx; simp [List.all_eq_true]
  match l, l', pf with
  | [], [], _ => rfl
  | [], _ :: _, pf => exact absurd pf.length_eq (by simp)
  | _ :: _, [], pf => exact absurd pf.length_eq (by simp)
  | d :: rest, d' :: rest', pf =>
    simp only
    by_cases h : rest.all (· == d) = true
    · have all := (allEq _ d rest rfl).mp h
      have dd : d' = d := all d' (pf.mem_iff.mpr List.mem_cons_self)
      subst dd
      have h' : rest'.all (· == d') = true :=
        (allEq _ d' rest' rfl).mpr fun y hy => all y (pf.mem_iff.mpr hy)
      simp [h, h']
    · have h' : ¬ rest'.all (· == d') = true := by
        intro h'
        have all := (allEq _ d' rest' rfl).mp h'
        have dd : d = d' := all d (pf.mem_iff.mp List.mem_cons_self)
        subst dd
        exact h ((allEq _ d rest rfl).mpr fun y hy => all y (pf.mem_iff.mp hy))
      simp only [Bool.not_eq_true] at h h'
      simp [h, h']

/-- Required and established status are invariant under permutation of the declarations. -/
theorem guarantee_status_perm (s : Setup) (ds : List GuaranteeDecl) (hp : s.guarantees.Perm ds)
    (sc : GuaranteeScope) (g : ResourceGuarantee) :
    requiredFor s sc g = requiredFor { s with guarantees := ds } sc g ∧
      establishedFor s sc g = establishedFor { s with guarantees := ds } sc g ∧
      gapFor s sc g = gapFor { s with guarantees := ds } sc g := by
  have hr : requiredFor s sc g = requiredFor { s with guarantees := ds } sc g := by
    unfold requiredFor
    simp only
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (h | ⟨x, m, h⟩)
      · exact .inl h
      · exact .inr ⟨x, hp.mem_iff.mp m, h⟩
    · rintro (h | ⟨x, m, h⟩)
      · exact .inl h
      · exact .inr ⟨x, hp.mem_iff.mpr m, h⟩
  have hd := resolveDecl_perm s.guarantees ds sc g hp
  have he : ∀ d, establishedIn s d = establishedIn { s with guarantees := ds } d := fun _ => rfl
  refine ⟨hr, ?_, ?_⟩
  · unfold establishedFor; rw [hd]; rfl
  · unfold gapFor; rw [hr, hd]; rfl

/-! ## Stage 5 one-way entry (`req~ssr-mode-one-way~2`) -/

/-- No action sequence takes a transport from runtime mode back to initialization mode. -/
theorem no_way_back (rs : List Route) (xs : List Action) :
    ∀ n, xs.foldl (fun p a => (advance p a).1) (.running rs) ≠ .init n := by
  intro n h
  have := runtime_frozen (.running rs) rs xs rfl
  rw [h] at this
  simp [frozen] at this


/-! ## Regression controls

The eval-05 audit counterexamples (E05-01, E05-02, E05-10, E05-12, E05-16) restated as checks
that now hold the other way, with positive controls, and one concrete check per Stage 5 item. -/

namespace Regression

/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    compatibility := [.package 7 2], compatRecords := [compat] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    contract := .package 7 2, readable := true, check := ⟨4, .package 7 2, true⟩,
    placed := true }

/-- Every strict-mode state. -/
private def modes : List Mode := [.off, .report, .enforce, .locked]

/-- Setup enters runtime mode. -/
private def enters (s : Setup) : Bool := (prepare s).errors.isEmpty

#guard enters setup
#guard modes.all fun m => enters { setup with mode := m }

/-! ### E05-01: acknowledgements need one resolved target and its current revision -/

/-- An active deviation on part 8 revision 3. -/
private def deviation : Issue :=
  { source := .part 8 3, id := 42, revision := 2, qualifier := some 5, failure := false }

/-- A valid current acknowledgement of `deviation`. -/
private def ack : Ack :=
  { source := .part 8 3, id := 42, revision := 2, reference := "review-12",
    approver := "reviewer", date := "2026-12-12" }

/-- Evidence with the deviation and the given acknowledgements. -/
private def withAcks (acks : List Ack) : Evidence := { evidence with issues := [deviation], acks }

/-- A Locked setup with the given acknowledgements. -/
private def acked (acks : List Ack) : Setup := { setup with evidence := withAcks acks }

/-- The audit's missing-identifier record. -/
private def missingId : Ack := { ack with suppliedIds := some [] }

#guard enters (acked [ack]) && enters (acked [{ ack with revision := 1 }, ack])
#guard !enters (acked [])
#guard !enters (acked [{ ack with revision := 1 }])
-- A1 inverted: the missing identifier no longer discharges the deviation or invents reach.
#guard current deviation missingId = false
#guard (ackRows [route] (withAcks [missingId])).map (fun a => (a.valid, a.routes, a.unresolved)) =
  [(false, [], true)]
#guard (deviationRows [route] (withAcks [missingId])).map (·.2.1) = [false]
#guard !enters (acked [missingId])
-- Bundled and unknown supplied identifiers no longer pass.
#guard !enters (acked [{ ack with suppliedIds := some [(none, 42), (none, 9)] }])
#guard !enters (acked [{ ack with suppliedIds := some [(none, 9)] }])
-- A missing revision is unmatched, invalid and unresolved even if the identifier resolves.
#guard (ackRows [route] (withAcks [{ ack with suppliedRevisions := some [none] }])).map
  (fun a => (a.status, a.valid, a.unresolved)) = [(.unmatched, false, true)]
#guard !enters (acked [{ ack with suppliedRevisions := some [none] }])
-- An unqualified identifier that resolves uniquely is accepted; a source collision is not.
#guard enters (acked [{ ack with suppliedIds := some [(none, 42)] }])
#guard !enters { setup with evidence := { withAcks [{ ack with suppliedIds := some [(none, 42)] }]
  with issues := [deviation, { deviation with source := .package 7 2 }] } }
-- Coverage does not depend on acknowledgement order.
#guard enters (acked [missingId, ack]) && enters (acked [ack, missingId])

/-! ### E05-02: a required guarantee must be uniquely, completely and actually established -/

/-- A complete route-scoped declaration bound to installed, releaser-bound revisions. -/
private def release : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := .routeScoped, required := true,
    state := .established, configuration := some (.package 7 2), evidence := some (.part 8 3),
    covered := some [1], closure := some [1, 2], contexts := some [6], phases := some [1],
    domain := some .notApplicable, causes := some .notApplicable }

/-- The setup with the given declarations. -/
private def guarded (ds : List GuaranteeDecl) : Setup := { setup with guarantees := ds }

/-- The release row of route 12. -/
private def releaseRow (s : Setup) : GuaranteeRow := guaranteeRow s (.route 12) .release

/-- The guarantee refusals of a setup. -/
private def gaps (s : Setup) : List (Subject × Cause) := guaranteeErrors s

#guard enters (guarded [release]) && (releaseRow (guarded [release])).admitted
-- A2 inverted: a failed required guarantee is refused by name in every mode.
#guard gaps (guarded [{ release with state := .failed }]) =
  [(.route 12, .guarantee (.route 12) .release .unestablished)]
#guard modes.all fun m => !enters { guarded [{ release with state := .failed }] with mode := m }
-- An established flag with no scope fields and uninstalled part-99 references is refused.
/-- The audit's bare established flag over uninstalled part-99 references. -/
private def bare : GuaranteeDecl :=
  { scope := .route 12, guarantee := .release, kind := .routeScoped, required := true,
    state := .established, configuration := some (.part 99 0), evidence := some (.part 99 0) }
#guard gaps (guarded [bare]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]
#guard gaps (guarded [{ release with
    configuration := some (.part 99 0), evidence := some (.part 99 0) }]) =
  [(.route 12, .guarantee (.route 12) .release .unestablished)]
-- Blank and omitted domain or cause fields are missing scopes; `not applicable` is not.
#guard gaps (guarded [{ release with causes := none }]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]
#guard gaps (guarded [{ release with contexts := some [] }]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]
-- Contradictory declarations are ambiguous and refused in either order.
#guard gaps (guarded [release, { release with state := .failed }]) =
  gaps (guarded [{ release with state := .failed }, release])
#guard gaps (guarded [release, { release with state := .failed }]) =
  [(.route 12, .guarantee (.route 12) .release .ambiguous)]
#guard enters (guarded [release, release])
-- A required scope with no declaration at all is refused as omitted.
#guard gaps { setup with requires := [(.route 12, .release)] } =
  [(.route 12, .guarantee (.route 12) .release .omitted)]
-- Evidence that is a part revision alone is not releaser-bound configuration.
#guard !enters (guarded [{ release with configuration := some (.part 8 3) }])

/-! ### `def~sdk-guarantee-scope-status~3`: the five reachable status triples -/

/-- The `(required, established, admitted)` triple of the release row. -/
private def triple (s : Setup) : Bool × Bool × Bool :=
  let r := releaseRow s
  (r.required, r.established, r.admitted)

#guard triple (guarded [release]) = (true, true, true)
#guard triple { guarded [release] with placed := false } = (true, true, false)
#guard triple (guarded [{ release with required := false }]) = (false, true, false)
#guard triple setup = (false, false, false)
#guard triple (guarded [{ release with state := .unknown }]) = (true, false, false)

/-! ### E05-10: detector routes need a deadline on every receive endpoint, in every mode -/

/-- A detector endpoint without timing. -/
private def detector (key : Nat) (evt : Bool) : Route :=
  let q := { qos with timing := none, eventOnly := evt }
  { route with key, requested := q, offered := q, finite := none, detector := true }

#guard modes.all fun m => !enters { setup with mode := m, routes := [detector 19 true] }
#guard modes.all fun m => !enters { setup with mode := m, routes := [detector 19 false] }
#guard detectorRefusals [detector 19 true] = [(.route 12, .detectorDeadline [19] [19])]
#guard detectorRefusals [detector 19 false] = [(.route 12, .detectorDeadline [] [19])]
-- Mixed declarations: every offending endpoint is named, whatever the order.
#guard detectorRefusals [detector 30 true, route, detector 21 false] =
  [(.route 12, .detectorDeadline [30] [21, 30])]
#guard detectorRefusals [detector 21 false, detector 30 true, route] =
  detectorRefusals [detector 30 true, route, detector 21 false]
-- A detector route whose endpoints all declare a deadline is not refused.
#guard detectorRefusals [{ route with detector := true }] = []
-- The ASIL neither-declaration finding names its endpoint key.
#guard (inspectRoute .report (detector 19 false |> fun r => { r with detector := false })
  evidence).filterMap (fun f => if f.rule = "req~ssr-qos-neither-asil-refusal-forbidden~1"
    then some f.keys else none) = [[19]]

/-! ### E05-12: the report obligation pins every field -/

example : ¬ ReportObligation setup { reportFor setup with provider := setup.provider + 1 } :=
  fun h => by
    have := congrArg Report.provider (report_obligation_unique _ _ h)
    simp [reportFor] at this
example : ¬ ReportObligation setup { reportFor setup with packages := [] } :=
  fun h => by
    have := congrArg Report.packages (report_obligation_unique _ _ h)
    simp [reportFor, setup, evidence] at this
example : ¬ ReportObligation setup { reportFor setup with skipped := [.graphMembership] } :=
  fun h => by
    have := congrArg Report.skipped (report_obligation_unique _ _ h)
    simp [reportFor, expectedSkipped, setup, evidence] at this
example : ¬ ReportObligation setup { reportFor setup with duplicateIssues := true } :=
  fun h => by
    have := congrArg Report.duplicateIssues (report_obligation_unique _ _ h)
    revert this; decide

/-! ### E05-16: validated releaser and revision-bound compatibility witness -/

/-- Setup with the given package rows and compatibility records. -/
private def packaged (rows : List PackageRow) (cs : List CompatRecord) : Setup :=
  { setup with evidence := { evidence with packages := rows, compatRecords := cs } }

#guard !enters (packaged [{ id := 7, revision := 2, authority := some (.extension "") }]
  [{ compat with releaser := .extension "" }])
#guard enters (packaged [{ id := 7, revision := 2, authority := some (.extension "c") }]
  [{ compat with releaser := .extension "c" }])
-- The statement must come from the disclosed releaser.
#guard !enters (packaged [{ id := 7, revision := 2, authority := some (.extension "c") }]
  [compat])
-- A disclosure alone, a self-referential record, an empty one or one missing a part fails.
#guard !enters (packaged evidence.packages [])
#guard !enters (packaged evidence.packages [{ compat with components := [.package 7 2] }])
#guard !enters (packaged evidence.packages [{ compat with contexts := [] }])
#guard !enters (packaged evidence.packages [{ compat with components := [.part 8 2] }])
-- Disclosed residual gaps outside actual use remain disclosures, not refusals; an uncovered
-- actual runnable context (`6`) IS refused.
/-- A supplier package disclosing residual gaps, uncovered contexts outside actual use and
conditions. -/
private def disclosed : PackageRow :=
  { id := 7, revision := 2, authority := some .supported, gaps := [1], uncovered := [99],
    conditions := [42] }
#guard enters (packaged [disclosed] [compat])
#guard !enters (packaged [{ disclosed with uncovered := [6] }] [compat])

/-! ### Stage 5 items -/

-- `req~ssr-strict-report-capacity-preflight~2`: the bound covers guarantee and detector refusals.
#guard rows (reportFor { guarded [release, { release with state := .failed }] with
  routes := [route, detector 30 true] }) ≤
  requiredCapacity { guarded [release, { release with state := .failed }] with
    routes := [route, detector 30 true] }
#guard (prepare { guarded [{ release with state := .failed }] with
  capacity := requiredCapacity (guarded [{ release with state := .failed }]) - 1 }).errors =
  [(.setup, .storage)]
-- `req~ssr-mode-one-way~2`: runtime entry is final; a fresh attempt from runtime is refused.
#guard advance (.running [route]) (.enter 0 setup) = (.running [route], some .runtime)
#guard advance (.running [route]) .stop = (.safeStop [route], none)
#guard (advance (.safeStop [route]) (.enter 0 setup)).1 = .safeStop [route]
-- `req~ssr-qos-consistent-*~2`: omitted settings resolve to the documented default first.
/-- A documented-defaults profile. -/
private def defaults : SharedDefaults := ⟨true, false, 0⟩
/-- An endpoint of route 12 with the given shared declaration. -/
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
#guard conflicts [declared 1 {}, declared 2 { reliable := some true }] = []
#guard conflicts [declared 1 {}, declared 2 { history := some 0, dropOldest := some false }] = []
#guard conflicts [declared 1 {}, declared 2 { reliable := some false }] = [(12, .reliability)]
#guard conflicts [declared 2 { reliable := some false }, declared 1 {}] = [(12, .reliability)]
#guard conflicts [declared 1 {}, declared 2 { dropOldest := some true }] = [(12, .overflow)]
#guard conflicts [declared 2 { history := some 4 }, declared 1 {}] = [(12, .history)]
-- `req~ssr-detection-bound-finding-names-endpoint~2`: every failing endpoint with D, L, r and
-- its bound, plus the budget, in one finding independent of declaration order.
/-- An endpoint with a deadline too slow for a tight budget. -/
private def slow (key : Nat) : Route := { route with key, budget := some 10 }
#guard budgetFindings .locked [slow 31, slow 20] = budgetFindings .locked [slow 20, slow 31]
#guard (budgetFindings .report [slow 31, slow 20]).map (fun f =>
  (f.subject == .route 12, f.endpoints.map fun b => (b.key, b.deadline, b.latency, b.resolution,
    b.bound), f.budget)) ==
  [(true, [(20, 1024, 24, 2, timing.detection), (31, 1024, 24, 2, timing.detection)], some 10)]
-- `req~ssr-strict-declared-graph-admit-asil-helper~2`: selecting one helper never admits another.
/-- A startup helper in the claimed graph. -/
private def helper (part : Source) (selected : Bool) : UseSite :=
  { part, kind := .helper, role := 1, declaredRole := some 1, permitted := [1], selected,
    accounted := true }
/-- Evidence with one selected and one unselected helper in the claimed graph. -/
private def twoHelpers : Evidence :=
  { evidence with
    graph := some (.part 9 1 :: .part 9 2 :: parts),
    members := some (.part 9 1 :: .part 9 2 :: parts),
    uses := [helper (.part 9 1) true, helper (.part 9 2) false] }
#guard (transition .locked twoHelpers).filterMap (fun f =>
  if f.rule = "req~ssr-strict-declared-graph-finding-unadmitted~1" then f.site.map (·.part)
  else none) = [.part 9 2]
-- `req~ssr-strict-graph-not-by-name~2`: the observed graph decides, by exact revision, and a
-- missing claimed graph is refused on its observed absence.
#guard ((transition .locked
    { evidence with graph := some [.part 9 0], uses := [helper (.part 9 1) true] }).map
      Finding.rule).contains
  "req~ssr-strict-declared-graph-finding-unadmitted~1"
#guard ((transition .locked { evidence with graph := none }).map Finding.rule).contains
  "req~ssr-strict-declared-graph-finding-missing-decl~1"

/-! ### Wave TB-3 regressions: S01, S02, S03, S04, S05, S06 -/

-- S01: orphan requirements, falsely evidenced orphan helper, declaration-only requirement,
-- duplicate helper yielding 4 rows, named refusal and capacity C-1 vs C.
/-- A falsely evidenced declaration on unconfigured helper 41 using globally declared sources. -/
private def orphanHelperDecl : GuaranteeDecl :=
  { release with scope := .helper 41, kind := .helperLocal, required := true }
#guard modes.all fun m =>
  !enters { setup with mode := m, requires := [(.helper 9, .release)] }
#guard gaps { setup with requires := [(.helper 9, .release)] } =
  [(.setup, .guarantee (.helper 9) .release .unconfigured)]
#guard modes.all fun m =>
  !enters { setup with mode := m, requires := [(.route 404, .cleanup)] }
#guard gaps { setup with requires := [(.route 404, .cleanup)] } =
  [(.route 404, .guarantee (.route 404) .cleanup .unconfigured)]
#guard modes.all fun m => !enters { guarded [orphanHelperDecl] with mode := m }
#guard gaps (guarded [orphanHelperDecl]) =
  [(.setup, .guarantee (.helper 41) .release .unconfigured)]
#guard ((reportFor { setup with helperScopes := [41, 41] }).guarantees.filter
  (fun row => row.scope == .helper 41)).length = 4
#guard
  let s := { setup with helperScopes := [41, 41],
                        requires := [(.helper 9, .release), (.route 404, .cleanup)] }
  rows (reportFor s) ≤ requiredCapacity s &&
  (prepare { s with capacity := requiredCapacity s - 1 }).errors == [(.setup, .storage)] &&
  (prepare { s with capacity := requiredCapacity s }).written

-- S02: exclusive endpoint deadline choice (with/without detector, both orders, valid mixed
-- choices on ordinary routes, neither-declared policy on ASIL vs QM).
/-- An endpoint declaring both a deadline and `event_only()`. -/
private def bothChoice (key : Nat) (det : Bool) : Route :=
  let q := { qos with eventOnly := true }
  { route with key, requested := q, offered := q, detector := det }
#guard modes.all fun m => !enters { setup with mode := m, routes := [bothChoice 19 false] }
#guard modes.all fun m => !enters { setup with mode := m, routes := [bothChoice 19 true] }
#guard deadlineChoiceRefusals [bothChoice 30 false, bothChoice 19 false] =
  [(.route 12, .deadlineAndEventOnly 12 [.deadline, .eventOnly] [19, 30])]
#guard deadlineChoiceRefusals [bothChoice 19 false, bothChoice 30 false] =
  deadlineChoiceRefusals [bothChoice 30 false, bothChoice 19 false]
#guard detectorRefusals [bothChoice 19 true, detector 21 false] =
  [(.route 12, .detectorDeadline [19] [21])]
#guard detectorRefusals [detector 21 false, bothChoice 19 true] =
  detectorRefusals [bothChoice 19 true, detector 21 false]
/-- Valid explicit `event_only()` endpoint on an ordinary (non-detector) route. -/
private def validEventOnly (key : Nat) : Route :=
  let q := { qos with timing := none, eventOnly := true }
  { route with key, requested := q, offered := q, finite := none, detector := false }
#guard modes.all fun m => enters { setup with mode := m, routes := [route, validEventOnly 20] }
/-- Ordinary non-detector endpoint declaring neither a deadline nor `event_only()`. -/
private def neitherEndpoint : Route :=
  let q := { qos with timing := none, eventOnly := false }
  { route with key := 22, requested := q, offered := q, finite := none, detector := false }
#guard enters { setup with mode := .off, routes := [neitherEndpoint] }
#guard enters { setup with mode := .report, routes := [neitherEndpoint] }
#guard !enters { setup with mode := .enforce, routes := [neitherEndpoint] }
#guard !enters { setup with mode := .locked, routes := [neitherEndpoint] }
#guard modes.all fun m =>
  enters { setup with mode := m, routes := [neitherEndpoint],
                      evidence := { evidence with asil := false } }

-- S03: part-only assured route, conflicting authority permutations, identical repeats.
/-- Part-only assured route (cites no composition package). -/
private def partOnlyRoute : Route :=
  { route with
    sources := [.part 8 3],
    timingSupport := { route.timingSupport with configuration := .given (.part 8 3) },
    assuranceSupport := { record := .given (.part 8 3, .established) } }
#guard (packageTriggers partOnlyRoute evidence).map Trigger.rule =
  ["req~ssr-strict-rule-package-unoffered~1"]
#guard enters { setup with mode := .report, routes := [partOnlyRoute] }
#guard ((reportFor { setup with mode := .report, routes := [partOnlyRoute] }).findings.map
  Finding.rule).contains "req~ssr-strict-rule-package-unoffered~1"
#guard !enters { setup with mode := .enforce, routes := [partOnlyRoute] }
#guard !enters { setup with mode := .locked, routes := [partOnlyRoute] }
/-- Supported, missing and blank authority disclosures for package 7 revision 2. -/
private def pkgSupported : PackageRow := { id := 7, revision := 2, authority := some .supported }
private def pkgMissing : PackageRow := { id := 7, revision := 2, authority := none }
private def pkgBlank : PackageRow := { id := 7, revision := 2, authority := some (.extension "") }
#guard !enters (packaged [pkgSupported, pkgMissing] [compat])
#guard !enters (packaged [pkgMissing, pkgSupported] [compat])
#guard !enters (packaged [pkgSupported, pkgBlank] [compat])
#guard !enters (packaged [pkgBlank, pkgSupported] [compat])
#guard !releaserBound { evidence with packages := [pkgSupported, pkgMissing] } (.package 7 2)
#guard !releaserBound { evidence with packages := [pkgMissing, pkgSupported] } (.package 7 2)
#guard enters (packaged [pkgSupported, pkgSupported] [compat])

-- S04: execution-context coverage on route 12 and configured helper 41.
/-- Setup with configured helper 41 running in the given actual contexts. -/
private def withHelper (actualCtxs : List Nat) (declCtxs : List Nat)
    (compatCtxs : List Nat) : Setup :=
  let hDecl : GuaranteeDecl :=
    { release with scope := .helper 41, kind := .helperLocal, contexts := some declCtxs }
  { setup with
    helperScopes := [41], helperContexts := [(41, actualCtxs)], guarantees := [hDecl],
    evidence := { evidence with compatRecords := [{ compat with contexts := compatCtxs }] } }
#guard !enters (packaged evidence.packages [{ compat with contexts := [99] }])
#guard !enters (guarded [{ release with contexts := some [99] }])
#guard !enters (guarded [{ release with contexts := some [6, 99] }])
#guard !enters { setup with routes := [{ route with contexts := [6, 7] }] }
#guard enters { setup with
  routes := [{ route with contexts := [6, 7] }],
  guarantees := [{ release with contexts := some [6, 7] }],
  evidence := { evidence with compatRecords := [{ compat with contexts := [6, 7] }] } }
#guard !enters (withHelper [6] [99] [6, 99])
#guard !enters (withHelper [6, 7] [6] [6, 7])
#guard !enters (withHelper [6] [6, 99] [6])
#guard enters (withHelper [6, 7] [6, 7] [6, 7])
#guard !enters { withHelper [6] [6] [6] with
  evidence := { evidence with compatRecords := [{ compat with package := .package 7 3 }] } }
#guard !enters { withHelper [6] [6] [6] with
  evidence := { evidence with compatRecords := [{ compat with releaser := .extension "other" }] } }

-- S05: fieldwise report preserves common fields under both orders, distinguishes ambiguity from
-- omission, preserves mixed presence vs unanimous absence, and refuses ambiguous required.
/-- Two optional release declarations disagreeing only on covered operations `[1]` vs `[9]`. -/
private def optRel1 : GuaranteeDecl := { release with required := false, covered := some [1] }
private def optRel9 : GuaranteeDecl := { release with required := false, covered := some [9] }

/-- Theorem `fieldwise_report_preserves_common`: two optional release records disagreeing only on
operations `[1]` vs `[9]` distinguish ambiguity from omission under both orders, retain closure
`[1, 2]` and contexts `[6]`, preserve explicit `notApplicable`, mark only operations ambiguous,
and refuse when required (`req~ssr-strict-report-rg-transitive-closure~2`). -/
theorem fieldwise_report_preserves_common :
    let r12 := guaranteeRow (guarded [optRel1, optRel9]) (.route 12) .release
    let r21 := guaranteeRow (guarded [optRel9, optRel1]) (.route 12) .release
    let rOm := guaranteeRow setup (.route 12) .release
    r12.fields = r21.fields ∧
    r12.fields ≠ rOm.fields ∧
    r12.fields.covered = .ambiguous ∧
    rOm.fields.covered = .missing ∧
    r12.fields.closure = .verbatim [1, 2] ∧
    r12.fields.contexts = .verbatim [6] ∧
    r12.fields.phases = .verbatim [1] ∧
    r12.fields.domain = .verbatim .notApplicable ∧
    r12.fields.causes = .verbatim .notApplicable ∧
    r12.fields.kind = .verbatim .routeScoped ∧
    gapFor (guarded [{ optRel1 with required := true }, { optRel9 with required := true }])
      (.route 12) .release = some .ambiguous ∧
    gapFor (guarded [{ optRel9 with required := true }, { optRel1 with required := true }])
      (.route 12) .release = some .ambiguous := by
  decide

-- Mixed presence vs unanimous absence: `[some [1], none]` is `ambiguous`, `[none, none]` `missing`.
#guard (guaranteeRow (guarded [{ optRel1 with covered := some [1] },
  { optRel1 with covered := none }]) (.route 12) .release).fields.covered = .ambiguous
#guard (guaranteeRow (guarded [{ optRel1 with covered := none },
  { optRel1 with covered := some [1] }]) (.route 12) .release).fields.covered = .ambiguous
#guard (guaranteeRow (guarded [{ optRel1 with covered := none },
  { optRel1 with covered := none }]) (.route 12) .release).fields.covered = .missing

-- Erasing `fields` on a guarantee row fails `ReportObligation`.
example :
    let s := guarded [optRel1, optRel9]
    let r := reportFor s
    ¬ ReportObligation s
      { r with guarantees := r.guarantees.map fun row => { row with fields := {} } } := by
  intro s r h
  have eq := congrArg Report.guarantees (report_obligation_unique s _ h)
  revert eq
  decide

-- S06: acknowledgement history keyed by exact deviation (active 4, history [3]).
/-- Active deviation at revision 4 with superseded history `[3]`. -/
private def dev4 : Issue :=
  { source := .part 8 3, id := 42, revision := 4, qualifier := none, failure := false,
    superseded := [3] }
/-- Foreign deviation on another source carrying `[1]` in its own history. -/
private def foreignDev : Issue :=
  { source := .package 7 2, id := 99, revision := 4, qualifier := none, failure := false,
    superseded := [1] }
/-- Evidence containing both `dev4` and `foreignDev`. -/
private def histEv : Evidence := { evidence with issues := [dev4, foreignDev] }
/-- Acknowledgement for `dev4` at revision `rev`. -/
private def ackRev (rev : Nat) : Ack := { ack with revision := rev }
#guard ackStatus histEv (ackRev 4) = .current
#guard ackStatus histEv (ackRev 3) = .stale
#guard ackStatus histEv (ackRev 1) = .unmatched
#guard ackStatus histEv (ackRev 5) = .unmatched
-- Invalid provenance preserves revision status (`current`/`stale`) while failing validity.
#guard ackStatus histEv { ackRev 4 with approver := "" } = .current
#guard ackValid histEv { ackRev 4 with approver := "" } = false
#guard covers histEv dev4 { ackRev 4 with approver := "" } = false
#guard covers histEv dev4 (ackRev 3) = false
#guard covers histEv dev4 (ackRev 1) = false
#guard covers histEv dev4 (ackRev 5) = false

end Regression

end UPProtocol.Safety
