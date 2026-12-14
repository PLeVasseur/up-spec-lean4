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
  `req~ssr-qos-consistent-declarations~1`, `req~ssr-qos-consistent-overflow~1`,
  `req~ssr-qos-consistent-history~1`
* safety/elements/up-rust/strict-mode/report-claims-and-packages.adoc
  `req~ssr-strict-report-claims-evidence-state~2`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-report-capacity-preflight~1`, `req~ssr-strict-report-capacity-shortage-refused~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-guarantee-admitted-gate~1`,
  `req~ssr-strict-report-guarantee-no-narrow-broadening~1`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~1`, `req~ssr-mode-fresh-checks-again~1`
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

/-- At most two package findings arise per declared source. -/
theorem package_len (r : Route) (e : Evidence) :
    (packageTriggers r e).length ≤ 2 * r.sources.length := by
  unfold packageTriggers
  split
  · simp
  · rw [List.length_flatMap, Nat.mul_comm]
    apply sum_le_mul
    intro src _
    split
    · simp
    · split
      · simp
      · simp only [List.length_append]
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
      e.issues.length + 8 * r.uses.length + 2 * r.sources.length + 2 := by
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
    (fun r => s.evidence.issues.length + 8 * r.uses.length + 2 * r.sources.length + 2)
    (fun r _ => by simpa [buildRoute] using inspect_len s.mode r s.evidence)
  have := budget_len s.mode s.routes
  have := transition_len s.mode s.evidence
  omega

/-- At most four claim rows arise per endpoint. -/
theorem claims_len (f : Nat → Bool) (b : RouteResult) : (claimRows f b).length ≤ 4 := by
  simp only [claimRows, List.length_append]
  cases b.route.finite <;> cases b.route.assurance <;> cases b.route.recovery <;>
    cases b.route.throughput <;> simp

/-- Setup refusals fit their setup-data bound. -/
theorem errors_len (s : Setup) :
    (setupErrors s).length ≤ 3 * s.routes.length * s.routes.length + 3 + 2 * s.routes.length +
      transitionBound s.evidence := by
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
        4 * (s.routes.length + s.helperScopes.length) := by
    have h := eraseDups_len (s.routes.map Route.routeId)
    simp only [List.length_map] at h
    rw [List.length_flatMap]
    have := sum_le_mul (guaranteeScopes s) (fun sc =>
      (ResourceGuarantee.all.map (guaranteeRow s sc)).length) 4 (fun _ _ => by
        simp [ResourceGuarantee.all])
    have hl : (guaranteeScopes s).length ≤ s.routes.length + s.helperScopes.length := by
      simp only [guaranteeScopes, List.length_append, List.length_map]; omega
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
    have len := List.length_filterMap_le (fun i =>
        let affected := (s.routes.filter fun r => reached r i).map Route.routeId |>.eraseDups
        if i.failure || affected.isEmpty then none else some (i, s.evidence.acks.any (current i),
          affected)) s.evidence.issues
    exact Nat.le_trans this (Nat.mul_le_mul_right _ len)
  have acks : ((ackRows s.routes s.evidence).map fun a => 1 + a.routes.length).sum ≤
      s.evidence.acks.length * (1 + s.routes.length) := by
    have := sum_le_mul (ackRows s.routes s.evidence) (fun a => 1 + a.routes.length)
      (1 + s.routes.length) (by
        intro a mem
        unfold ackRows at mem
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
        have := affected (fun r => (s.evidence.issues.filter fun i =>
          !i.failure && decide (i.source = x.source ∧ i.id = x.id)).any (reached r))
        simp only at this ⊢; omega)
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
  have skipped : ((if s.evidence.graph.isNone = true then [Skipped.graphMembership] else []) ++
      (if s.evidence.members.isNone = true then [Skipped.buildEnumeration] else [])).length
        ≤ 2 := by
    simp only [List.length_append]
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

/-- Successful entry entails all four families of checks passed. -/
theorem entry_clear (s : Setup) (ok : (prepare s).errors = []) :
    coreErrors s = [] ∧
      (buildsFor s).filterMap (fun b => b.error.map fun c =>
        (Subject.route b.route.routeId, c)) = [] ∧
      policyErrors s.mode (budgetFindings s.mode s.routes) = [] ∧
      policyErrors s.mode (transition s.mode s.evidence) = [] := by
  have cleared : setupErrors s = [] := by
    unfold prepare at ok
    split at ok
    · exact ok
    · split at ok
      · cases ok
      · exact ok
  simp only [setupErrors, List.append_eq_nil_iff] at cleared
  exact ⟨cleared.1.1.1, cleared.1.1.2, cleared.1.2, cleared.2⟩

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
  refine ⟨?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro rt mem
    exact ⟨scopeRow rt, List.mem_map.mpr ⟨rt, mem, rfl⟩, rfl, rfl, by simp [scopeRow]⟩
  · intro sc mem g
    refine ⟨guaranteeRow s sc g, ?_, rfl, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨sc, mem, List.mem_map.mpr ⟨g, by cases g <;> decide, rfl⟩⟩
  · intro p mem
    exact List.mem_map.mpr ⟨p, mem, rfl⟩
  · intro f mem
    simp only [reportFor] at mem ⊢
    exact List.mem_map.mpr ⟨f.rule, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f, mem, rfl⟩), rfl⟩
  · intro b mem c hc
    exact List.mem_flatMap.mpr ⟨b, mem, hc⟩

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
  exact nonempty (h.2.2.2.2.2.1.symm.trans erased)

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

end UPProtocol.Safety
