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
  `req~ssr-strict-report-capacity-shortage-refused~1`, `req~ssr-strict-lock~1`,
  `req~ssr-strict-lock-deployment-data-refused~1`
* safety/elements/up-rust/strict-mode/states.adoc
  `req~ssr-strict-default-state-locked~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-guarantee-admitted-gate~1`,
  `req~ssr-strict-report-guarantee-no-narrow-broadening~1`,
  `req~ssr-strict-report-guarantee-admitted-gate-established~1`,
  `req~ssr-strict-report-rg-required~1`, `req~ssr-strict-report-rg-established~1`,
  `req~ssr-strict-report-rg-admitted~1`
* safety/elements/up-rust/strict-mode/report-duties-and-warnings.adoc
  `req~ssr-strict-report-skipped-checks~1`, `req~ssr-strict-report-ran-check-findings~1`,
  `req~ssr-strict-report-duties-custom-platform~1`,
  `req~ssr-strict-report-duties-custom-platform-contract-test~1`
* safety/elements/up-rust/strict-mode/enforce-capability-and-selections.adoc
  `req~ssr-strict-rule-custom-platform~1`
* safety/elements/up-rust/strict-mode/enforce-authority-and-report-state.adoc
  `req~ssr-strict-rules-report-state~1`, `req~ssr-strict-rules-report-no-refusal~1`
* safety/elements/up-rust/assumptions-of-use/application-reactions-and-platforms.adoc
  `aou~seooc-custom-evidence-named~1`
* basics/resources/resource-guarantees.adoc `def~sdk-guarantee-scope-status~3`,
  `req~sdk-guarantee-setup-refusal-status~4`
* safety/requirements/up-rust/basics/resources/heap-invariants-and-guarantees.adoc
  `req~ssr-guarantee-ambiguous-refused~1`, `req~ssr-guarantee-ambiguous-scope-refused~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc
  `req~ssr-strict-report-named-refusals~1`
* safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc
  `req~ssr-recovery-claim-refused~1`, `req~ssr-recovery-claim-refusal-named-element~1`,
  `req~ssr-throughput-claim-refused-element~1`, `req~ssr-throughput-claim-refusal-named-element~1`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`,
  `req~ssr-mode-entry-route-refused~1`,
  `req~ssr-mode-entry-refusal-names-route~1`,
  `req~ssr-mode-entry-refusal-names-setting~1`,
  `req~ssr-mode-entry-clock-unreadable-refused~1`,
  `req~ssr-mode-entry-clock-unreadable-error~1`,
  `req~ssr-mode-entry-provider-failed-refused~1`,
  `req~ssr-mode-entry-provider-failed-error~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~2`, `req~ssr-mode-ends-with-process~1`,
  `req~ssr-mode-fresh-checks-again~1`, `req~ssr-mode-fresh-places-again~1`,
  `req~ssr-mode-fresh-no-reuse-runtime-value~1`, `req~ssr-mode-init-failure-consumes-value~1`,
  `req~ssr-mode-init-failure-names-cause~1`, `req~ssr-mode-init-failure-names-route~1`,
  `req~ssr-mode-init-failure-names-setter~1`
* safety/requirements/up-rust/up-l1/runtime/setup-refusal-dispositions.adoc
  `req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-first~1`,
  `req~ssr-init-disposition-established-before-acquisition~1`,
  `req~ssr-init-disposition-happens~1`, `req~ssr-init-destroyed-at-most-once~2`,
  `req~ssr-init-destroyed-on-refusing-path~2`, `req~ssr-init-retain-startup-only~1`,
  `req~ssr-init-no-release-service~1`, `req~ssr-init-no-pending-cleanup-queue~2`
* safety/requirements/up-rust/up-l1/runtime/setup-refusal-and-restart.adoc
  `req~ssr-init-refusal-returned-after-dispositions~1`,
  `req~ssr-init-refusal-reachable-storage-kept~1`, `req~ssr-mode-restart~1`
* safety/elements/up-rust/assumptions-of-use/supervision-and-isolation.adoc
  `aou~seooc-supervisor-restart~1`, `aou~seooc-supervisor-restarts-or-safe-state~1`,
  `aou~seooc-no-runtime-recovery~1`, `aou~seooc-whole-domain-restart~1`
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

/-- At most nine findings arise at one use site. -/
theorem site_len (e : Evidence) (u : UseSite) (claimed : Bool := false) :
    (siteTriggers e u claimed).length ≤ 9 := by
  simp only [siteTriggers, List.length_append, flag_len]
  have := Bool.toNat_le
  grind

/-- Transition findings fit their setup-data bound. -/
theorem transition_len (m : Mode) (e : Evidence) (utc : Option Nat) (day : Nat)
    (claimed : Bool := false) :
    (transition m e utc day claimed).length ≤ transitionBound e := by
  have key (l : List UseSite) :
      (l.flatMap fun u => siteTriggers e u claimed).length ≤ l.length * 9 := by
    rw [List.length_flatMap]
    exact sum_le_mul l (fun u => (siteTriggers e u claimed).length) 9
      (fun u _ => site_len e u claimed)
  have linked : (linkedSites e).length ≤ (e.members.getD []).length :=
    List.length_filterMap_le _ _
  have selected : (if e.compareMembers then linkedSites e else []).length ≤
      (e.members.getD []).length := by split <;> simp [linked]
  have sites := key ((if e.compareMembers then linkedSites e else []) ++ e.uses)
  rw [List.length_append] at sites
  have setup : (setupTriggers m e claimed).length ≤
      5 + 9 * ((e.members.getD []).length + e.uses.length) := by
    simp only [setupTriggers, List.length_append, flag_len]
    have := Bool.toNat_le
    grind
  have trans : (transportTriggers e utc day).length ≤ 5 := by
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

/-- Conflicts are bounded by three per unordered pair of distinct routes, which leaves room for
the duplicate-key refusal inside the `3 * n * n` reservation whenever a route exists. -/
theorem conflicts_len_pairs (rs : List Route) :
    (conflicts rs).length ≤ 3 * rs.length * (rs.length - 1) := by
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
    simp only [List.length_append, List.length_cons, Nat.add_sub_cancel] at e ⊢
    have grow : 3 * rest.length * (rest.length - 1) + 3 * rest.length ≤
        3 * (rest.length + 1) * rest.length := by
      cases rest.length with
      | zero => simp
      | succ k =>
        have : 3 * (k + 1 + 1) * (k + 1) = 3 * (k + 1) * k + 3 * (k + 1) + 3 * (k + 1) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
        simp only [Nat.add_sub_cancel]
        omega
    omega

/-- With no route there is no duplicate key, so the duplicate-key refusal and all route conflicts
together fit the `3 * n * n` reservation. -/
theorem route_refusals_len (rs : List Route) :
    (conflicts rs).length + (if normalized rs = true then 0 else 1) ≤
      3 * rs.length * rs.length := by
  have hc := conflicts_len_pairs rs
  cases rs with
  | nil => simp [conflicts, normalized]
  | cons a rest =>
    simp only [List.length_cons, Nat.add_sub_cancel] at hc ⊢
    have : 3 * (rest.length + 1) * (rest.length + 1) =
        3 * (rest.length + 1) * rest.length + 3 * (rest.length + 1) := by
      simp only [Nat.mul_add, Nat.mul_one]
    split <;> omega

/-- Reserve up to three findings per requested revision, including an uncited claim. -/
theorem package_len (r : Route) (e : Evidence) (others : List Route) :
    (packageTriggers r e others).length ≤ 3 * (citedPackages r).length + 1 := by
  unfold packageTriggers
  split
  · simp
  · split
    · simp
    · rw [List.length_flatMap]
      apply Nat.le_trans (sum_le_mul (citedPackages r) _ 3 _)
      · omega
      · intro ⟨id, rev⟩ _
        dsimp only
        cases resolvePackage e id rev with
        | missing => simp
        | ambiguous => simp
        | unique row =>
          simp only [List.length_append]
          split <;> split <;> split <;> split <;> simp

/-- At most one inventory finding arises per route. -/
theorem inventory_len (r : Route) (e : Evidence) : (inventoryTriggers r e).length ≤ 1 := by
  simp only [inventoryTriggers]; split <;> simp

/-- At most one neither-declaration finding arises per route. -/
theorem neither_len (m : Mode) (level : Level) (peers : List Route) (id : Nat) :
    (neitherTriggers m level peers id).length ≤ 1 := by
  simp only [neitherTriggers]
  split <;> simp

/-- Endpoint findings include direct dependencies, ending paths and shared-route checks. -/
theorem inspect_len (m : Mode) (r : Route) (e : Evidence) (peers : List Route) :
    (inspectRoute m r e peers).length ≤
      e.issues.length + 9 * r.uses.length + r.sources.length +
        3 * (citedPackages r).length + 5 := by
  have extra : (sharedFindings m e (peersFor r peers) r.routeId).length ≤ 2 := by
    generalize peersFor r peers = peers
    unfold sharedFindings
    split
    · simp
    · have := neither_len m (transportLevel e.level) peers r.routeId
      rw [List.length_append]
      cases budgetFinding peers r.routeId m <;> simp only [Option.toList, List.length_cons,
        List.length_nil] <;> omega
  have source : (sourceTriggers r e).length ≤ r.sources.length := List.length_filterMap_le _ _
  have path : (endingTriggers (effectiveRoute r e)).length ≤ 1 := by
    unfold endingTriggers; split <;> simp
  unfold inspectRoute
  split
  · simp
  · simp only [List.length_append, List.length_map, List.length_flatMap]
    have := List.length_filter_le (reached (effectiveRoute r e)) e.issues
    have := sum_le_mul r.uses
      (fun u => (siteTriggers e u (routeClaimsAsil (peersFor r peers) r.routeId)).length) 9
      (fun u _ => site_len e u (routeClaimsAsil (peersFor r peers) r.routeId))
    have := package_len r e (assurancePeers r peers)
    have := inventory_len r e
    omega

/-- At most one detection-budget finding arises per distinct route. -/
theorem budget_len (m : Mode) (peers : List Route) :
    (budgetFindings m peers).length ≤ (peers.map Route.routeId).eraseDups.length := by
  unfold budgetFindings
  split
  · simp
  · exact List.length_filterMap_le _ _

/-- Route builds never exceed the declared routes; under a strict-build lock conflict none run
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem buildsFor_length_le (s : Setup) : (buildsFor s).length ≤ s.routes.length := by
  unfold buildsFor; split <;> simp

/-- Away from a strict-build lock conflict every declared route is built. -/
theorem buildsFor_unlocked (s : Setup) (free : strictLockConflict s = false) :
    buildsFor s = s.routes.map fun r =>
      { buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes with route := r } := by
  simp [buildsFor, free]

/-- Under a strict-build lock conflict no route build executes in any mode
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem buildsFor_locked (s : Setup) (conflict : strictLockConflict s = true) :
    buildsFor s = [] := by
  simp [buildsFor, conflict]

/-- Every recorded execution was scheduled and ready. -/
theorem mem_checkKeys {s : Setup} {k : CheckKey} (mem : k ∈ checkKeys s) :
    k ∈ plannedKeys s ∧ executed s k = true := by
  unfold checkKeys at mem
  split at mem
  · simp at mem
  · exact List.mem_filter.mp (List.mem_eraseDups.mp mem)

/-- Executions never exceed the schedule. -/
theorem checkKeys_length_le (s : Setup) : (checkKeys s).length ≤ (plannedKeys s).length := by
  unfold checkKeys
  split
  · simp
  · exact Nat.le_trans (eraseDups_len _) (List.length_filter_le _ _)

/-- Away from a strict-build lock conflict every scheduled, ready check executes. -/
theorem checkKeys_unlocked (s : Setup) (free : strictLockConflict s = false) :
    checkKeys s = ((plannedKeys s).filter (executed s)).eraseDups := by
  simp [checkKeys, free]

/-- Away from a strict-build lock conflict every declared route has its build.
-/
theorem mem_buildsFor {s : Setup} (free : strictLockConflict s = false) {r : Route}
    (mem : r ∈ s.routes) :
    { buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes with route := r } ∈
      buildsFor s := by
  rw [buildsFor_unlocked s free]
  exact List.mem_map.mpr ⟨r, mem, rfl⟩

/-- Route-build findings are findings of the setup. -/
theorem mem_allFindings_of_build {s : Setup} {f : Finding} (h : f ∈ buildFindings s) :
    f ∈ allFindings s :=
  List.mem_append_left _ (List.mem_append_left _ h)

/-- Transition findings are findings of the setup. -/
theorem mem_allFindings_of_transition {s : Setup} {f : Finding} (h : f ∈ transitionFindings s) :
    f ∈ allFindings s :=
  List.mem_append_left _ (List.mem_append_right _ h)

/-- A strict-build lock conflict is always named in the setup refusals
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem setupErrors_lock (s : Setup) (conflict : strictLockConflict s = true) :
    (Subject.setup, Cause.policy strictLockFinding) ∈ setupErrors s := by
  simp [setupErrors, coreErrors, strictLockErrors, conflict]

/-- A strict-build lock conflict always refuses `prepare`, in every mode and on every capacity
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem prepare_lock_refused (s : Setup) (conflict : strictLockConflict s = true) :
    (prepare s).errors ≠ [] := by
  have mem := setupErrors_lock s conflict
  unfold prepare
  split
  · exact List.ne_nil_of_mem mem
  · split
    · simp
    · exact List.ne_nil_of_mem mem

/-- An admitted setup has no strict-build lock conflict. -/
theorem prepare_ok_unlocked (s : Setup) (ok : (prepare s).errors = []) :
    strictLockConflict s = false := by
  cases h : strictLockConflict s with
  | false => rfl
  | true => exact absurd ok (prepare_lock_refused s h)

/-- All active findings fit the setup-data finding bound. -/
theorem findings_len (s : Setup) : (allFindings s).length ≤ findingBound s := by
  unfold allFindings findingBound buildFindings transitionFindings strictLockFindings
  simp only [List.length_append]
  have composition : (compositionFindings s).length ≤
      2 * (requiredChecks s).length +
        (3 * (helperRequests s).length + (admissionPlan s).length + 1) := by
    unfold compositionFindings
    split
    · simp
    have scope : ((requiredChecks s).flatMap (scopeFindings s)).length ≤
        (requiredChecks s).length * 2 := by
      rw [List.length_flatMap]
      apply sum_le_mul
      intro k _
      simp only [scopeFindings, List.length_append]
      split <;> split <;> simp
    have creds : ((helperRequests s).flatMap (helperCredentials s)).length ≤
        (helperRequests s).length * 2 := by
      rw [List.length_flatMap]
      apply sum_le_mul
      intro k _
      dsimp only [helperCredentials]
      split
      · simp
      split
      · simp
      split <;> split <;> simp
    have orphan : (orphanFindings s).length ≤ 1 := by
      unfold orphanFindings
      split <;> cases unboundAdapter s <;> simp
    have := List.length_filterMap_le (helperFinding s) (helperRequests s)
    have := List.length_filterMap_le runAdmission (admissionPlan s)
    simp only [List.length_append]
    omega
  have custom : (customPlatformFindings s).length ≤
      if s.customPlatform && s.mode != .off then 1 else 0 := by
    unfold customPlatformFindings
    cases s.mode <;> cases s.customPlatform <;> simp <;> split <;> simp
  have lock : (if strictLockConflict s then [strictLockFinding] else []).length ≤
      if strictLockConflict s then 1 else 0 := by
    split <;> simp
  have bound := transition_len s.mode (observedGraph s) s.utcNs s.releaseDay
    (s.routes.any Route.claimsAsil)
  have hRoutes : ((buildsFor s).flatMap RouteResult.findings).eraseDups.length ≤
      (s.routes.map fun r =>
        s.evidence.issues.length + 9 * r.uses.length + r.sources.length +
          3 * (citedPackages r).length + 5).sum := by
    apply Nat.le_trans (eraseDups_len _)
    unfold buildsFor
    split
    · simp
    · simp only [List.length_flatMap, List.map_map]
      exact sum_le_sum s.routes _ _ fun r _ =>
        inspect_len s.mode (s.resolve r) s.evidence s.resolvedRoutes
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
    (setupErrors s).length ≤ 3 * s.routes.length * s.routes.length + 4 +
      (if s.locked then 1 else 0) + 5 * s.routes.length +
      findingBound s + 4 * (guaranteeScopes s).length + (helperRequests s).length := by
  have core : (coreErrors s).length ≤
      3 * s.routes.length * s.routes.length + 4 + (if s.locked then 1 else 0) := by
    unfold coreErrors
    simp only [List.length_append, List.length_map]
    have hLock : (strictLockErrors s).length ≤ if s.locked then 1 else 0 := by
      unfold strictLockErrors strictLockConflict
      cases s.locked <;> simp
      split <;> simp
    have := route_refusals_len s.routes
    have : (if normalized s.routes = true then ([] : List (Subject × Cause)) else
      [(.setup, .duplicateKey)]).length = if normalized s.routes = true then 0 else 1 := by
      split <;> simp
    have : (if s.placed = true then ([] : List (Subject × Cause)) else
      [(.transport, .storage)]).length ≤ 1 := by split <;> simp
    have : (if !s.readable = true then
        [(Subject.transport, Cause.clocks s.provider s.clockReadDiagnosis)]
      else []).length ≤ 1 := by split <;> simp
    have : (if s.check ≠ ⟨s.provider, s.contract, true⟩ then
        [(Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis)]
      else []).length ≤ 1 := by split <;> simp
    cases h : unboundAdapter s <;> simp_all <;> omega
  have policy (fs : List Finding) : (policyErrors s.mode fs).length ≤ fs.length :=
    List.length_filterMap_le _ _
  have claimLen : ((buildsFor s).flatMap fun b =>
      (b.route.recovery.map fun t => (Subject.route b.route.routeId, Cause.recovery t)).toList ++
        (b.route.throughput.map fun k =>
          (Subject.route b.route.routeId, Cause.throughput k)).toList).length ≤
      2 * s.routes.length := by
    rw [List.length_flatMap]
    have h := sum_le_mul (buildsFor s) (fun b =>
      ((b.route.recovery.map fun t => (Subject.route b.route.routeId, Cause.recovery t)).toList ++
        (b.route.throughput.map fun k =>
          (Subject.route b.route.routeId, Cause.throughput k)).toList).length) 2
      (fun b _ => by
        simp only [List.length_append]
        cases b.route.recovery <;> cases b.route.throughput <;> simp)
    have hlen := buildsFor_length_le s
    omega
  have primary : (buildErrors s).length ≤ 3 * s.routes.length + (buildFindings s).length := by
    unfold buildErrors
    refine Nat.le_trans (eraseDups_len _) ?_
    rw [List.length_append, List.length_append, List.length_map]
    have h1 : ((buildsFor s).filterMap fun b =>
        b.error.map fun c => (Subject.route b.route.routeId, c)).length ≤ s.routes.length :=
      Nat.le_trans (List.length_filterMap_le _ _) (buildsFor_length_le s)
    have h2 := policy (buildFindings s)
    omega
  have := policy (transitionFindings s)
  have fs := findings_len s
  simp only [allFindings, List.length_append] at fs
  have := deadline_choice_len s.routes
  have := detector_len s.routes
  have := guarantee_errors_len s
  have conflicts : (choiceConflicts s).length ≤ (helperRequests s).length :=
    Nat.le_trans (eraseDups_len _) (List.length_filterMap_le _ _)
  simp only [setupErrors, List.length_append, List.length_map]
  omega

/-- The complete logical report always fits the preflight capacity, which is
computed from setup data alone before any check runs. -/
theorem report_fits (s : Setup) : rows (reportFor s) ≤ requiredCapacity s := by
  have routesR := buildsFor_length_le s
  have fnd := findings_len s
  have checkBound : (recordedKeys s).length ≤
      (checkKeys s).length + (allFindings s).length := by
    unfold recordedKeys
    refine Nat.le_trans (eraseDups_len _) ?_
    simp
  have items : (itemRows s (allFindings s)).length ≤
      (checkKeys s).length + (skippedKeys s).length + (checklist s).length +
      (allFindings s).length * 5 := by
    unfold itemRows
    rw [List.length_map]
    refine Nat.le_trans (eraseDups_len _) ?_
    simp only [List.length_append, List.length_map, List.length_flatMap]
    apply Nat.add_le_add_left
    apply sum_le_mul
    intro f _
    unfold Finding.requirements
    repeat' first | split | simp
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
  have affected (p : Route → Bool) : ((s.resolvedRoutes.filter fun r => p r).map Route.routeId
      |>.eraseDups).length ≤ s.routes.length := by
    have := eraseDups_len ((s.resolvedRoutes.filter fun r => p r).map Route.routeId)
    have := List.length_filter_le (fun r => p r) s.resolvedRoutes
    have len : s.resolvedRoutes.length = s.routes.length := List.length_map _
    simp only [List.length_map] at *
    omega
  have devs : ((deviationRows s.resolvedRoutes s.evidence).map fun d => 1 + d.2.2.length).sum ≤
      s.evidence.issues.length * (1 + s.routes.length) := by
    have := sum_le_mul (deviationRows s.resolvedRoutes s.evidence) (fun d => 1 + d.2.2.length)
      (1 + s.routes.length) (by
        intro d mem
        unfold deviationRows at mem
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp mem
        simp only at hi
        split at hi
        · contradiction
        · cases hi
          have := affected (fun r => reached (effectiveRoute r s.evidence) i)
          simp only at this ⊢
          omega)
    have len : (deviationRows s.resolvedRoutes s.evidence).length ≤ s.evidence.issues.length := by
      unfold deviationRows; exact List.length_filterMap_le _ _
    exact Nat.le_trans this (Nat.mul_le_mul_right _ len)
  have acks : ((ackRows s.resolvedRoutes s.evidence).map fun a => 1 + a.routes.length).sum ≤
      s.evidence.acks.length * (1 + s.routes.length) := by
    have := sum_le_mul (ackRows s.resolvedRoutes s.evidence) (fun a => 1 + a.routes.length)
      (1 + s.routes.length) (by
        intro a mem
        unfold ackRows at mem
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
        simp only
        cases h : reachTarget s.evidence x with
        | none => simp
        | some i =>
          have := affected (fun r => reached (effectiveRoute r s.evidence) i)
          simp only [Option.map_some, Option.getD_some] at this ⊢; omega)
    simpa [ackRows] using this
  have fails : ((failureRows s.resolvedRoutes s.evidence).map fun f => 1 + f.2.length).sum ≤
      s.evidence.issues.length * (1 + s.routes.length) := by
    have sum := sum_le_mul (failureRows s.resolvedRoutes s.evidence) (fun f => 1 + f.2.length)
      (1 + s.routes.length) (by
        intro f mem
        unfold failureRows at mem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
        have := affected (fun r => reached (effectiveRoute r s.evidence) i)
        simp only at this ⊢; omega)
    have len := List.length_filter_le Issue.failure s.evidence.issues
    have : (failureRows s.resolvedRoutes s.evidence).length ≤ s.evidence.issues.length := by
      simpa [failureRows] using len
    exact Nat.le_trans sum (Nat.mul_le_mul_right _ this)
  have skipped : (expectedSkipped s.evidence).length ≤ 2 := by
    simp only [expectedSkipped, List.length_append]
    have := ite_len (s.evidence.graph.isNone = true) Skipped.graphMembership
    have := ite_len (s.evidence.members.isNone = true) Skipped.buildEnumeration
    omega
  have coex : (if s.processAsil = true then some (qmPresent s.evidence) else none).toList.length
      ≤ 1 := by split <;> simp
  have mul : (2 * s.evidence.issues.length + s.evidence.acks.length) * (1 + s.routes.length) =
      2 * (s.evidence.issues.length * (1 + s.routes.length)) +
        s.evidence.acks.length * (1 + s.routes.length) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have run := checkKeys_length_le s
  have unrun : (skippedKeys s).length ≤ (plannedKeys s).length :=
    Nat.le_trans (eraseDups_len _) (List.length_filter_le _ _)
  have lockRow : (if s.locked then 1 else 0) ≤
      (if s.locked || s.mode == .locked then 1 else 0) := by
    cases s.locked <;> simp
  simp only [rows, reportFor, requiredCapacity, List.length_map] at *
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
    r.acknowledgements = ackRows s.resolvedRoutes s.evidence ∧
    r.failures = failureRows s.resolvedRoutes s.evidence ∧
    r.deviations = deviationRows s.resolvedRoutes s.evidence ∧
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
storage failure: zero checks run, so no build, no finding and no report, partial or otherwise,
while completing pre-established refusal-path dispositions for any owned resources. -/
theorem capacity_shortage (s : Setup) (active : s.mode ≠ .off)
    (short : s.capacity < requiredCapacity s) :
    prepare s = ⟨[], [(.setup, .storage)], none, none, disposeOwned s.ownedResources⟩ := by
  simp [prepare, refusalDispositions, active, short]

/-- The shortage refusal is the first cause at entry, preserving setup subject, the
report-capacity setter diagnosis, and completed refusal-path dispositions, never a policy
denial or physical placement failure. -/
theorem shortage_entry (s : Setup) (n : Nat) (active : s.mode ≠ .off)
    (short : s.capacity < requiredCapacity s) :
    advance (.init n) (.enter n s) =
      (.init (n + 1), some ⟨.setup, .storage, none, .setter .reportCapacity,
        disposeOwned s.ownedResources⟩) := by
  simp [advance, advanceError, initDiagnosis, capacity_shortage s active short]

/-- The `C − 1` versus `C` boundary: one row short refuses before any check, while
exactly `C` rows start the run and receive the one complete report. -/
theorem capacity_boundary (s : Setup) (active : s.mode ≠ .off) :
    prepare { s with capacity := requiredCapacity s - 1 } =
        ⟨[], [(.setup, .storage)], none, none, disposeOwned s.ownedResources⟩ ∧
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
      policyErrors s.mode (buildFindings s) = [] ∧
      policyErrors s.mode (transitionFindings s) = [] ∧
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
  have cleared := cleared.1
  have route := cleared.1.1.1.1.2
  unfold buildErrors at route
  have empty (xs : List (Subject × Cause)) (nil : xs.eraseDups = []) : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have := List.mem_eraseDups.mpr hx
    simp [nil] at this
  obtain ⟨primaryAndClaims, policy⟩ := List.append_eq_nil_iff.mp (empty _ route)
  obtain ⟨primary, _⟩ := List.append_eq_nil_iff.mp primaryAndClaims
  exact ⟨cleared.1.1.1.1.1, List.map_eq_nil_iff.mp primary, policy, cleared.1.1.1.2,
    cleared.1.1.2, cleared.1.2,
    cleared.2⟩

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
    (mem : r ∈ s.routes) :
    (buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes).error = none := by
  have clear := (entry_clear s ok).2.1
  cases h : (buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes).error with
  | none => rfl
  | some c =>
    have present : (Subject.route r.routeId, c) ∈
        (buildsFor s).filterMap
          (fun b => b.error.map fun cause => (Subject.route b.route.routeId, cause)) :=
      List.mem_filterMap.mpr ⟨_, mem_buildsFor (prepare_ok_unlocked s ok) mem, by
            change ((buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes).error.map
              fun e => (Subject.route r.routeId, e)) = _
            rw [h]; rfl⟩
    simp [clear] at present

/-- Refusal consumes the handle. Fresh data must pass its own checks for a retry. -/
theorem retry_from_scratch (n : Nat) (s fresh : Setup) (err : Subject × Cause)
    (rest : List (Subject × Cause)) (fail : (prepare s).errors = err :: rest) :
    let after := (advance (.init n) (.enter n s)).1
    advance after (.enter n fresh) =
      (after, some ⟨.setup, .consumed, none, .nonSetter .handleConsumed, []⟩) ∧
    ((advance after (.enter (n + 1) fresh)).1 = .running fresh.routes ↔
      (prepare fresh).errors = []) := by
  simp [advance, advanceError, initDiagnosis, fail]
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

/-- Partial returns preserve the entered prefix and all individual causes. -/
theorem partial_group (a b : GroupMember) (tail : List GroupMember)
    (ha : a.token = a.next) (hb : b.token = b.next) (ok : (prepare a.setup).errors = [])
    (err : Subject × Cause) (rest : List (Subject × Cause))
    (fail : (prepare b.setup).errors = err :: rest) :
    runMembers true (a :: b :: tail) =
      ⟨a.id, true, .running a.setup.routes, [], (prepare a.setup).stored⟩ ::
      ⟨b.id, true, .init (b.next + 1), err :: rest, (prepare b.setup).stored⟩ ::
      runMembers false tail := by
  simp [runMembers, attemptMember, ha, hb, ok, fail]

/-- A preflight shortage leaves no member outcome or partial report. -/
theorem group_shortage (g : GroupCall) (active : g.mode ≠ .off)
    (short : g.capacity < requiredGroupCapacity g) :
    enterGroup g = ⟨[], false, some .storage, none⟩ := by
  simp [enterGroup, active, short]

/-- The checked prefix and untouched suffix together fit the reserved member budget. -/
theorem members_fit (ms : List GroupMember) (go : Bool) :
    ((runMembers go ms).map fun o => 1 + ((o.stored.map rows).getD 0)).sum ≤
      (ms.map fun m => 1 + requiredCapacity m.setup).sum := by
  induction ms generalizing go with
  | nil => simp [runMembers]
  | cons m ms ih =>
    simp only [runMembers, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (ih _)
    cases go
    · simp
    · simp only [ite_true, attemptMember]
      split
      · simp
      · unfold prepare
        split
        · simp
        · split
          · simp
          · simpa using report_fits m.setup

/-- Every possible survivor, omitted setups included, has room for both a finding and a
named refusal. Additional rows hold checks, duties and citation status. -/
theorem group_report_fits (g : GroupCall) (r : GroupReport) (out : (enterGroup g).report = some r) :
    groupRows r ≤ requiredGroupCapacity g ∧ requiredGroupCapacity g ≤ g.capacity := by
  unfold enterGroup at out
  split at out
  · contradiction
  rename_i fits
  split at out
  · contradiction
  split at out
  · contradiction
  unfold finalizeGroup at out
  simp only at out
  split at out
  · contradiction
  rename_i active
  have bound : requiredGroupCapacity g ≤ g.capacity := by
    simp [active] at fits
    exact fits.1
  refine ⟨?_, bound⟩
  have hm := members_fit g.members true
  have hs : (survivors g (runMembers true g.members)).length ≤ g.inventory.length :=
    List.length_filter_le _ _
  cases out
  simp only [groupRows, requiredGroupCapacity, List.length_map]
  split <;> simp only [List.length_map, List.length_nil] <;> omega

/-- Every surviving setup gets a forbidden finding. Report does not impose a refusal. -/
theorem survivor_named (g : GroupCall) (os : List GroupOutcome) (id : Nat)
    (active : g.mode ≠ .off) (live : id ∈ survivors g os) :
    ∃ r, (finalizeGroup g os).report = some r ∧ (id, survivorFinding) ∈ r.findings ∧
      (g.mode = .report → r.refusals = []) ∧
      (g.mode ≠ .report → (id, Cause.policy survivorFinding) ∈ r.refusals ∧
        (finalizeGroup g os).success = false) := by
  simp only [finalizeGroup, active, ite_false]
  refine ⟨_, rfl, List.mem_map.mpr ⟨_, live, rfl⟩, by simp_all, ?_⟩
  intro hard
  have ne : survivors g os ≠ [] := fun h => by simp [h] at live
  simp [hard, live, ne]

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

/-- Every finding has a failed, executed row carrying the exact finding. -/
theorem finding_covered (s : Setup) (f : Finding) (hit : f ∈ (reportFor s).findings) :
    ∃ c ∈ (reportFor s).checks, c.key = findingKey s f ∧
      f ∈ c.findings ∧ c.outcome = .failed := by
  let key := findingKey s f
  have mem : key ∈ recordedKeys s :=
    List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_, hit, rfl⟩))
  let fs := (allFindings s).filter fun x => checkEmitted s x key
  have seen : f ∈ fs := List.mem_filter.mpr ⟨hit, by simp [checkEmitted, key]⟩
  refine ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, rfl, seen, ?_⟩
  change (if fs.isEmpty then CheckOutcome.passed else .failed) = .failed
  cases h : fs with
  | nil => simp [h] at seen
  | cons => rfl

/-- Executed and skipped checks are disjoint. Every executed graph comparison had
its graph, and the linked-member comparison also had its build inventory. -/
theorem check_prerequisites (s : Setup) (c : CheckRow) (hit : c ∈ (reportFor s).checks) :
    c.key ∉ (reportFor s).unrun ∧
    (c.key.2 = membershipRule → s.evidence.graph.isSome ∧
      (c.key.1 = .setup → s.evidence.members.isSome)) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
  have ready : readyFor s.evidence k = true := by
    rcases List.mem_append.mp (List.mem_eraseDups.mp hk) with clean | failed
    · exact (Bool.and_eq_true _ _ |>.mp
        (mem_checkKeys clean).2).1
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp failed
      simp only [findingKey]
      have direct : readyFor s.evidence (⟨f.subject, .whole⟩, useRule) = true := by rfl
      split
      · exact direct
      · split
        · assumption
        · exact direct
  refine ⟨fun skipped => ?_, ?_⟩
  · have no : (!(recordedKeys s).contains k) = true :=
      (List.mem_filter.mp (List.mem_eraseDups.mp skipped)).2
    simp [hk] at no
  · change k.2 = membershipRule → _
    intro rule
    by_cases setup : k.1 = .setup <;>
      simp [checkRow, readyFor, rule, setup, Evidence.compareMembers] at ready ⊢ <;> exact ready

/-- A missing graph is always named and can never yield a clean linked-member comparison. -/
theorem graph_skip_named (s : Setup) (active : s.mode ≠ .off) (missing : s.evidence.graph = none) :
    (CheckTarget.setup, membershipRule) ∈ (reportFor s).unrun ∧
      ∀ c ∈ (reportFor s).checks, c.key ≠ (.setup, membershipRule) := by
  have key : (CheckTarget.setup, membershipRule) ∈ plannedKeys s := by
    simp [plannedKeys, active, List.mem_map]
    split
    · simp
    · split <;> simp [siteRules]
  have absent : ∀ c ∈ (reportFor s).checks, c.key ≠ (.setup, membershipRule) := by
    intro c mem eq
    have bad := (check_prerequisites s c mem).2 (by rw [eq])
    simp [missing] at bad
  refine ⟨List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨key, ?_⟩), absent⟩
  simp
  intro hit
  exact absent _ (List.mem_map.mpr ⟨_, hit, rfl⟩) rfl

/-- Positive credit requires a scheduled, runnable predicate. Evidence of a failure can add a
row to the execution log but can never supply a pass for an unexecuted check. -/
theorem positive_execution (s : Setup) (c : CheckRow) (hit : c ∈ (reportFor s).checks)
    (pass : c.outcome = .passed) :
    c.key ∈ plannedKeys s ∧ executed s c.key ∧ c.findings = [] := by
  obtain ⟨key, mem, rfl⟩ := List.mem_map.mp hit
  have empty : ((allFindings s).filter fun f => checkEmitted s f key) = [] := by
    simp [checkRow] at pass
    simpa using pass
  rcases List.mem_append.mp (List.mem_eraseDups.mp mem) with run | failed
  · have pair := mem_checkKeys run
    exact ⟨pair.1, pair.2, empty⟩
  · obtain ⟨f, seen, rfl⟩ := List.mem_map.mp failed
    have h : f ∈ (allFindings s).filter (fun x =>
        checkEmitted s x (findingKey s f)) :=
      List.mem_filter.mpr ⟨seen, by simp [checkEmitted]⟩
    rw [empty] at h
    contradiction

/-- A passed binding row always has its own declaration, even in a mixed placement. -/
theorem binding_declared (s : Setup) (c : CheckRow) (hit : c ∈ (reportFor s).checks)
    (pass : c.outcome = .passed) (u : UseSite) (key : c.key.1.input = .binding u) :
    u.declaredRole.isSome := by
  have ran := (positive_execution s c hit pass).2.1
  simp only [executed, Bool.and_eq_true] at ran
  simpa only [bindingReady, key] using ran.2.2.1

/-- Every scheduled invocation is accounted for independently of every peer's readiness. -/
theorem invocation_covered (s : Setup) (k : CheckKey) (scheduled : k ∈ plannedKeys s) :
    k ∈ (reportFor s).checks.map CheckRow.key ∨ k ∈ (reportFor s).unrun := by
  by_cases ran : k ∈ recordedKeys s
  · exact Or.inl (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, ran, rfl⟩, rfl⟩)
  · exact Or.inr (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨scheduled, by simp [ran]⟩))

/-- An observed setup use always runs direct validation, even if graph membership must
skip. Helper admission tasks have distinct inputs and cannot gate this whole-setup check. A
strict-build lock conflict instead refuses before any check runs (`strict_lock_report_blocked`). -/
theorem resolved_use_recorded (s : Setup) (active : s.mode ≠ .off)
    (free : strictLockConflict s = false) (used : (observedGraph s).uses ≠ []) :
    (CheckTarget.setup, useRule) ∈ (reportFor s).checks.map CheckRow.key := by
  let key : CheckKey := (.setup, useRule)
  have planned : key ∈ plannedKeys s := by
    have nonempty := List.isEmpty_eq_false_iff.mpr used
    simp [plannedKeys, active, nonempty, key]
    split <;> simp [siteRules]
  have ready : executed s key = true := by
    refine Bool.and_eq_true _ _ |>.mpr ⟨rfl, ?_⟩
    refine Bool.and_eq_true _ _ |>.mpr ⟨rfl, ?_⟩
    refine Bool.and_eq_true _ _ |>.mpr ⟨rfl, List.all_eq_true.mpr ?_⟩
    intro task mem
    obtain ⟨site, _, checks⟩ := List.mem_flatMap.mp mem
    obtain ⟨g, _, check⟩ := List.mem_flatMap.mp checks
    have other : task.1 ≠ key := by
      simp only [admissionChecks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at check
      rcases check with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> simp [key, CheckTarget.setup]
    simp [other]
  have ran : key ∈ checkKeys s := by
    rw [checkKeys_unlocked s free]
    exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨planned, ready⟩)
  have recd : key ∈ recordedKeys s := List.mem_eraseDups.mpr (List.mem_append_left _ ran)
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨key, recd, rfl⟩, rfl⟩

/-- The evaluator meets the input and finding conditions independently of report uniqueness. -/
theorem checked_coverage (s : Setup) : CheckCoverage s (reportFor s) :=
  ⟨invocation_covered s, positive_execution s, binding_declared s, check_prerequisites s,
    finding_covered s,
    fun active no => (graph_skip_named s active no).1, resolved_use_recorded s,
    by simp [reportFor, checklist, basicDuties]⟩

/-- The computed report covers the separately stated report obligation: a
scope row per route with an explicit unassessed marker, four guarantee rows per route and covered
helper scope with the admission gate, every package classified by authority, the coexistence
duty, the adoption status of every cited rule and the complete input-quantified content. -/
theorem report_obligation (s : Setup) : ReportObligation s (reportFor s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, checked_coverage s⟩
  · simp only [reportFor, List.map_flatMap, List.map_map]
    rfl
  · intro row mem
    simp only [reportFor] at mem
    obtain ⟨sc, _, hrow⟩ := List.mem_flatMap.mp mem
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hrow
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [reportFor, List.map_map]
    exact List.map_id _
  · intro row mem
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl⟩
  · simp [reportFor, checklist, basicDuties]
  · simp [reportFor, checklist, basicDuties]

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
    hdev, hclaims, hend, hproc, hcheck, hlink, hdep, hunrun, hobs, hduties, _, _, _⟩ := h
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
  have hc : r.checks = (reportFor s).checks := by
    have det : ∀ x ∈ r.checks, x = checkRow s (allFindings s) x.key := by
      intro x mem
      obtain ⟨fs, status⟩ := hlink x mem
      rw [hf] at fs
      cases x
      simp only at fs status ⊢
      subst fs
      rw [status]
      rfl
    exact list_eq_of_keys CheckRow.key (checkRow s (allFindings s)) r.checks _ hcheck det
  cases r
  simp only at *
  simp only [reportFor]
  subst hp hsk hpr hdup hsc hcl hco hit hf href hb hrec hack hfail hdev hclaims hend
  subst hproc hdep hunrun hobs hduties
  rw [hg, hc]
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

/-- Removing the direct-use status alone defeats both coverage and the full obligation.
The premise concerns the physical uses seen by the transition, independent of its schedule, on a
setup whose deployment state the strict-build lock does not refuse. -/
theorem erased_resolved_use_fails (s : Setup) (r : Report) (active : s.mode ≠ .off)
    (free : strictLockConflict s = false) (used : (observedGraph s).uses ≠ []) :
    let cut := {r with checks := r.checks.filter (·.key != (.setup, useRule))}
    ¬ CheckCoverage s cut ∧ ¬ ReportObligation s cut := by
  intro cut
  have missing : (CheckTarget.setup, useRule) ∉ cut.checks.map CheckRow.key := by
    simp [cut]
  have bad : ¬ CheckCoverage s cut := by
    rintro ⟨_, _, _, _, _, _, required, _⟩
    exact missing (required active free used)
  refine ⟨bad, fun valid => bad ?_⟩
  rw [report_obligation_unique s cut valid]
  exact checked_coverage s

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
      refusedScope s sc g = false := by
  simp only [guaranteeRow, Bool.and_eq_true, Bool.not_eq_true'] at admitted ⊢
  exact ⟨admitted.1.1, admitted.1.2, admitted.2⟩

/-- Narrower helper-local evidence never establishes a route guarantee. -/
theorem helper_not_route (d : GuaranteeDecl) (id : Nat) (route : d.scope = .route id)
    (narrow : d.kind = some .helperLocal) : d.established = false := by
  simp [GuaranteeDecl.established, route, narrow]

/--  (`req~ssr-strict-report-routes-ending-paths~2`): each of the three exact absence
states (`undeclared`, `missing`, `unavailable`) is pairwise distinct and distinct from
`inapplicable`, and `reportFor` preserves every route's ending-path field verbatim. -/
theorem ending_path_absence_states_distinct (s : Setup) (rt : Route) (hMem : rt ∈ s.routes) :
    (rt.routeId, (effectiveRoute rt s.evidence).endingPath) ∈ (reportFor s).endingPaths ∧
    (Field.absent .undeclared : Field EndingPath) ≠ .absent .missing ∧
    (Field.absent .undeclared : Field EndingPath) ≠ .absent .unavailable ∧
    (Field.absent .missing : Field EndingPath) ≠ .absent .unavailable ∧
    (Field.absent .undeclared : Field EndingPath) ≠ .given .inapplicable ∧
    (Field.absent .missing : Field EndingPath) ≠ .given .inapplicable ∧
    (Field.absent .unavailable : Field EndingPath) ≠ .given .inapplicable := by
  refine ⟨List.mem_map.mpr ⟨rt, hMem, rfl⟩, ?_⟩
  decide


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
  rcases req with (auto | hReq) | ⟨d, hdMem, ⟨rfl, _⟩, hdReq⟩
  · obtain ⟨edge, hit, h⟩ := List.any_eq_true.mp auto
    have eq := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).1
    have mem : sc ∈ selectedScopes s := List.mem_map.mpr ⟨edge, hit, eq.symm⟩
    simp [mem]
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
        · exact ⟨(evidenceGap s d).getD .unestablished, by simp [c, unest]⟩
        · exact ⟨.missingField, by simp [c]⟩
  obtain ⟨gap, hg⟩ := hgap
  refine ⟨gap, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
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
      d.evidence.any (installedIn s d.scope) = true ∧ evidenceGap s d = none ∧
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
    obtain ⟨⟨⟨hCfg, ⟨⟨_, gap⟩, _⟩⟩, record⟩, hConf⟩ := hEst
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
            refine ⟨hdScope ▸ hCfg, d, id, rev, declCtxs, row, c, rfl, hC, hDC, hInst, record,
              by simpa using gap, hPkg,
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
  refine ⟨hr, ?_, ?_⟩
  · unfold establishedFor; rw [hd]; rfl
  · unfold gapFor; rw [hr, hd]; rfl

/-! ## Stage 5 one-way entry and external-supervisor restart premise (`req~ssr-mode-one-way~2`,
`W0C-SAF-05`, `DMC2-A04`, `DEEP-32:F-L-01`) -/

/-- No element action sequence takes a transport from runtime mode or supervisor safe-stop back
to initialization mode, and no external-supervisor `SupervisorDomainEnd` restart premise exists
for any partial, under-covered, or unterminated reset domain (`req~ssr-mode-one-way~2`,
`req~ssr-mode-ends-with-process~1`, `req~ssr-mode-fresh-no-reuse-runtime-value~1`,
`aou~seooc-whole-domain-restart~1`). -/
theorem no_way_back (rs : List Route) (xs : List Action) :
    (∀ n, xs.foldl (fun p a => (advance p a).1) (.running rs) ≠ .init n) ∧
    (∀ n, xs.foldl (fun p a => (advance p a).1) (.safeStop rs) ≠ .init n) ∧
    (∀ (group : List Phase) (d : ResetDomain),
      (d.members ≠ group ∨ d.wholeDomainEnded = false ∨ d.participants.length < group.length) →
      ¬ ∃ e : SupervisorDomainEnd group, e.domain = d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h
    have := runtime_frozen (.running rs) rs xs rfl
    rw [h] at this
    simp [frozen] at this
  · intro n h
    have := runtime_frozen (.safeStop rs) rs xs rfl
    rw [h] at this
    simp [frozen] at this
  · intro group d hBad ⟨e, hDom⟩
    rcases hBad with hMem | hEnd | hLen
    · exact hMem (hDom ▸ e.coversWholeDomain)
    · have hTrue : d.wholeDomainEnded = true := hDom ▸ e.domainEnded
      simp [hEnd] at hTrue
    · have hGe : group.length ≤ d.participants.length := hDom ▸ e.coversParticipants
      omega


/-! ## Regression controls

The eval-05 audit counterexamples (E05-01, E05-02, E05-10, E05-12, E05-16) restated as checks
that now hold the other way, with positive controls, and one concrete check per Stage 5 item. -/

/-- A declared owned receiver always names its independently checked path in a stored report. -/
theorem receiver_path_stored (s : Setup) (r : Route) (a : Access) (rep : Report)
    (ready : receiverReady s r a = true) (mem : r ∈ s.routes)
    (out : (prepare s).stored = some rep) :
    ∃ id ctx, r.endingContext = some (id, ctx) ∧ independentEnding ctx = true ∧
      (r.routeId, Field.given (.declared id)) ∈ rep.endingPaths := by
  simp only [receiverReady, Bool.and_eq_true] at ready
  obtain ⟨id, ctx, origin, independent, path⟩ := owned_path_reported (effectiveRoute r s.evidence)
    ready.1.2 ready.2
  rw [report_obligation_unique s rep (stored_obligation s rep out)]
  exact ⟨id, ctx, origin, independent, List.mem_map.mpr ⟨r, mem, by simp [path]⟩⟩

/-- Enforcing entry implies path applicability before installation. -/
theorem entry_path (s : Setup) (r : Route) (mem : r ∈ s.routes)
    (own : (effectiveRoute r s.evidence).owns)
    (strict : s.mode = .enforce ∨ s.mode = .locked) (clear : (prepare s).errors = []) :
    r.hasIndependentEnding ∧ ∃ id, (r.routeId, Field.given (.declared id)) ∈
      (reportFor s).endingPaths := by
  have ok := owned_path_required s.mode (s.resolve r) s.evidence s.resolvedRoutes strict
    own (entry_admits_all s clear r mem)
  obtain ⟨id, _, _, _, path⟩ := owned_path_reported (effectiveRoute r s.evidence) own ok
  exact ⟨ok, id, List.mem_map.mpr ⟨r, mem, by simp [path]⟩⟩

/-- Moving a selected adapter to transport scope never weakens the ending requirement. -/
theorem adapter_entry_path (s : Setup) (r : Route) (mem : r ∈ s.routes) (u : UseSite)
    (site : u ∈ r.uses ∨ u ∈ s.evidence.uses) (sel : u.selected) (kind : u.kind = .adapter)
    (strict : s.mode = .enforce ∨ s.mode = .locked) (clear : (prepare s).errors = []) :
    r.hasIndependentEnding ∧ ∃ id, (r.routeId, Field.given (.declared id)) ∈
      (reportFor s).endingPaths :=
  entry_path s r mem (adapter_owns r s.evidence u site sel kind) strict clear

/-- Even a prior ordinary failure cannot mask a named route refusal at setup, whenever route
builds run (no strict-build lock conflict; otherwise `strict_lock_report_blocked`). -/
theorem enforcing_build_finding_named (s : Setup) (r : Route) (mem : r ∈ s.routes)
    (f : Finding)
    (hit : f ∈ (buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes).findings)
    (hard : f.severity ≠ .warning) (strict : s.mode = .enforce ∨ s.mode = .locked)
    (free : strictLockConflict s = false) :
    f ∈ (reportFor s).findings ∧ (f.subject, Cause.policy f) ∈ setupErrors s := by
  have hf : f ∈ buildFindings s := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨_, mem_buildsFor free mem, hit⟩)
  have hp : (f.subject, Cause.policy f) ∈ policyErrors s.mode (buildFindings s) :=
    List.mem_filterMap.mpr ⟨f, hf, by simp [dispatch, strict, hard]⟩
  have hb : (f.subject, Cause.policy f) ∈ buildErrors s :=
    List.mem_eraseDups.mpr (List.mem_append_right _ hp)
  exact ⟨mem_allFindings_of_build hf, by simp [setupErrors, hb]⟩

/-- Each selected assured helper adds both scoped dependencies independently of request flags. -/
theorem helper_guarantees_required (s : Setup) (rid : Option Nat) (p : Source)
    (selected : (rid, p) ∈ helperSelections s) (g : ResourceGuarantee)
    (kind : g = .recover ∨ g = .cleanup) :
    requiredFor s (.helper (helperId p)) g = true := by
  have mem : HelperEdge.mk rid (helperId p) (some p) g ∈ helperEdges s := by
    apply List.mem_eraseDups.mpr
    refine List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, selected, ?_⟩))
    exact List.mem_map.mpr ⟨g, by simp [kind], rfl⟩
  have yes : mandatoryHelper s (.helper (helperId p)) g = true :=
    List.any_eq_true.mpr ⟨_, mem, by simp⟩
  simp [requiredFor, yes]

/-- Granting process credit implies the preflight scope was active. The very same scope
schedules the unwinding check and determines the coexistence projection. -/
theorem assessed_process_checks (s : Setup) (active : s.mode ≠ .off)
    (assessed : processUnassessed s = false) :
    s.processAsil ∧ (CheckTarget.setup, "req~ssr-strict-rule-unwinding~1") ∈ plannedKeys s ∧
      (reportFor s).coexistence = some (qmPresent s.evidence) := by
  have scope : s.processAsil = true := by
    cases h : s.processAsil with
    | true => rfl
    | false => simp [processUnassessed, h] at assessed
  refine ⟨scope, ?_, ?_⟩
  · simp [plannedKeys, active, scope]
  · change (if s.processAsil then _ else _) = _
    simp [scope]

/-- On the route or at setup, an ASIL use violation belongs to direct validation, even
when its physical part is also a member of the graph. -/
theorem claimed_use_key (s : Setup) (f : Finding) (u : UseSite) (r : Route)
    (member : r ∈ s.routes) (claim : r.assurance = some .asilB)
    (whereUsed : f.subject = .setup ∨ f.subject = .route r.routeId)
    (rule : f.rule = membershipRule) (site : f.site = some u)
    (kind : u.kind = .helper ∨ u.kind = .adapter)
    (gap : u.selected = false ∨ u.accounted = false) :
    findingKey s f = (⟨f.subject, .whole⟩, useRule) := by
  have here : r.claimsAsil = true := by simp [Route.claimsAsil, claim]; rfl
  have wide : s.routes.any Route.claimsAsil = true := List.any_eq_true.mpr ⟨r, member, here⟩
  have localClaim : routeClaimsAsil s.routes r.routeId = true :=
    List.any_eq_true.mpr ⟨r, member, by simp [here]⟩
  have bad := (claimed_use_required s.evidence u kind gap).1
  rcases whereUsed with h | h <;>
    simp [findingKey, Setup.claimedAt, h, rule, site, wide, localClaim, bad]

/-- A peer request schedules ES4 even when this endpoint made no request. -/
theorem shared_binding_key (s : Setup) (r p : Route) (u : UseSite)
    (here : r ∈ s.routes) (peer : p ∈ s.routes) (same : p.routeId = r.routeId)
    (claim : p.assurance = some .asilB) (site : u ∈ r.uses) (work : u.serialized = true) :
    (⟨.route r.routeId, .binding u⟩, adapterRoleRule) ∈ bindingKeys s := by
  have scope : routeClaimsAsil s.routes r.routeId = true :=
    List.any_eq_true.mpr ⟨p, peer, by simp [Route.claimsAsil, same, claim]; rfl⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, here, ?_⟩)
  exact List.mem_map.mpr ⟨u, List.mem_filter.mpr
    ⟨site, by simp [bindingApplies, graphAsil, work, scope]⟩, rfl⟩

/-- A peer request binds every explicit selection to both mandatory guarantees.
Physical participation by itself is insufficient. -/
theorem shared_selection_required (s : Setup) (r p : Route) (u : UseSite)
    (here : r ∈ s.routes) (peer : p ∈ s.routes) (same : p.routeId = r.routeId)
    (claim : p.assurance = some .asilB) (site : u ∈ (effectiveRoute r s.evidence).uses)
    (chosen : selectedSite u = true) :
    (some r.routeId, u.part) ∈ helperSelections s ∧
      requiredFor s (.helper (helperId u.part)) .recover = true ∧
      requiredFor s (.helper (helperId u.part)) .cleanup = true := by
  have scope : routeClaimsAsil s.routes r.routeId = true :=
    List.any_eq_true.mpr ⟨p, peer, by simp [Route.claimsAsil, same, claim]; rfl⟩
  have live : s.routes.isEmpty = false := by
    cases h : s.routes with
    | nil => simp [h] at here
    | cons => rfl
  have sel : (some r.routeId, u.part) ∈ helperSelections s := by
    simp only [helperSelections, selections, roleConsumers, live, Bool.false_and,
      Bool.false_eq_true, ite_false]
    refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨r, here, ?_⟩)
    simp only [scope, Bool.or_true, ite_true]
    exact List.mem_filterMap.mpr ⟨u, site, by simp [chosen]⟩
  exact ⟨sel, helper_guarantees_required s _ _ sel _ (.inl rfl),
    helper_guarantees_required s _ _ sel _ (.inr rfl)⟩

/-- Unestablished mandatory helper evidence yields a named refusal in all modes. -/
theorem helper_guarantee_refused (s : Setup) (rid : Option Nat) (p : Source)
    (selected : (rid, p) ∈ helperSelections s) (g : ResourceGuarantee)
    (kind : g = .recover ∨ g = .cleanup)
    (absent : establishedFor s (.helper (helperId p)) g = false) :
    (prepare s).errors ≠ [] ∧ ∃ gap, (Subject.setup,
      Cause.guarantee (.helper (helperId p)) g gap) ∈ guaranteeErrors s := by
  have req := helper_guarantees_required s rid p selected g kind
  refine ⟨required_unestablished_refused s _ g req absent, ?_⟩
  have mem := requiredFor_mem_guaranteeScopes s _ g req
  cases h : gapFor s (.helper (helperId p)) g with
  | some gap =>
    refine ⟨gap, List.mem_flatMap.mpr ⟨_, mem, List.mem_filterMap.mpr ⟨g, ?_, ?_⟩⟩⟩
    · cases g <;> decide
    · simp [h, GuaranteeScope.subject]
  | none =>
    unfold gapFor at h
    simp only [req, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · contradiction
    split at h <;> try contradiction
    rename_i d res
    simp only [establishedFor, res, DeclResolution.decl, Option.any_some] at absent
    simp [absent] at h
    split at h <;> contradiction

/-- Installation of an evidence revision entails both local scope and physical build membership. -/
theorem installed_scope_member (s : Setup) (sc : GuaranteeScope) (p : Source)
    (ok : installedIn s sc p = true) :
    p ∈ scopeParts s sc ∧ ∃ ms, s.evidence.members = some ms ∧ p ∈ ms := by
  simp only [installedIn, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
  exact ⟨ok.1.2, ok.1.1⟩

/-- Removing any reachable operation binding defeats establishment, even if every scope
field and compatibility statement remains unchanged. -/
theorem missing_operation_not_established (s : Setup) (d : GuaranteeDecl)
    (x : Reachability) (op : Nat)
    (actual : s.reachability.filter (fun y =>
      y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (mem : op ∈ x.reached) (missing : operationBound s d x.message op = false) :
    establishedIn s d = false := by
  have gap : coverageGap s d ≠ none := by
    simp only [coverageGap, actual]
    split
    · simp
    · split
      · simp
      intro no
      have empty := Option.map_eq_none_iff.mp no
      have h := List.find?_eq_none.mp empty op (by simp [mem])
      simp [missing] at h
  have lack : evidenceGap s d ≠ none := by
    unfold evidenceGap
    cases choiceGap s d <;> cases dependencyGap s d.scope d.guarantee <;>
      cases componentGap s d <;> simp
    split <;> simp [gap]
  simp [establishedIn, lack]

/-- Refusing a shared route removes every admitted assurance row but preserves assessment. -/
theorem refused_unassessed (s : Setup) (r : Route)
    (refused : refusedRoute (setupErrors s) r.routeId = true) :
    (scopeRow s r).assessed = r.assessed ∧ (scopeRow s r).unassessed = true := by
  refine ⟨rfl, ?_⟩
  simp only [scopeRow, admittedAssurance, Bool.not_eq_true', List.any_eq_false]
  intro c mem
  obtain ⟨b, _, hit⟩ := List.mem_flatMap.mp mem
  have eq : c.route = b.route.routeId := by
    simp only [claimRows, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hit
    rcases hit with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  by_cases same : b.route.routeId = r.routeId
  · rw [← same] at refused
    simp [refused_claims_not_admitted s b c refused hit]
  · simp [eq, same]

/-- Removing even one passed status row violates the report obligation. -/
theorem erased_check_fails (s : Setup) (r : Report) (key : CheckKey) (ran : key ∈ checkKeys s)
    (missing : key ∉ r.checks.map CheckRow.key) : ¬ ReportObligation s r := by
  intro valid
  rw [report_obligation_unique _ _ valid] at missing
  have mem : key ∈ recordedKeys s := List.mem_eraseDups.mpr (List.mem_append_left _ ran)
  exact missing (List.mem_map.mpr ⟨checkRow s (allFindings s) key,
    List.mem_map.mpr ⟨key, mem, rfl⟩, rfl⟩)

/-- Removing a skipped invocation cannot be justified by a peer's clean or failed row. -/
theorem erased_skip_fails (s : Setup) (r : Report) (key : CheckKey)
    (skipped : key ∈ skippedKeys s) (missing : key ∉ r.unrun) : ¬ ReportObligation s r := by
  intro valid
  rw [report_obligation_unique _ _ valid] at missing
  exact missing skipped

/-- A deployment choice cannot change versioned repository status. -/
theorem adoption_independent (s : Setup) (choices : List String) :
    (reportFor { s with adopted := choices }).items = (reportFor s).items := rfl

/-! ## Setup-wide coverage, per-consumer admission and independently checked report facts -/

/-- Dependency naming by the integrator suffices, even for release or acquisition. -/
theorem explicit_dependency_required (s : Setup) (rid id : Nat) (g : ResourceGuarantee)
    (dep : (rid, id, g) ∈ s.routeDependencies) :
    requiredFor s (.helper id) g = true ∧
      dependencyRow s (explicitEdge s (rid, id, g)) ∈ (reportFor s).dependencies := by
  have mem : explicitEdge s (rid, id, g) ∈ helperEdges s :=
    List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, dep, rfl⟩))
  have req : mandatoryHelper s (.helper id) g = true :=
    List.any_eq_true.mpr ⟨_, mem, by simp [explicitEdge]⟩
  exact ⟨by simp [requiredFor, req], List.mem_map.mpr ⟨_, mem, rfl⟩⟩

/-- A rejected consumer cannot use an established dependency, even on a shared helper. -/
theorem refused_edge (s : Setup) (edge : HelperEdge) (id : Nat) (consumer : edge.route = some id)
    (blocked : refusedRoute (setupErrors s) id = true) :
    (dependencyRow s edge).admitted = false := by
  simp [dependencyRow, edgeRefused, consumer, blocked]

/-- When every consumer of a helper guarantee failed, the aggregate cannot grant credit. -/
theorem all_consumers_refused (s : Setup) (id : Nat) (g : ResourceGuarantee)
    (need : mandatoryHelper s (.helper id) g = true)
    (blocked : ∀ e ∈ helperEdges s, e.helper = id → e.guarantee = g →
      edgeRefused (setupErrors s) e = true) :
    (guaranteeRow s (.helper id) g).admitted = false ∧
    (guaranteeRow s (.helper id) g).established = establishedFor s (.helper id) g := by
  let uses := (helperEdges s).filter fun e => e.helper == id && e.guarantee == g
  obtain ⟨e, mem, h⟩ := List.any_eq_true.mp need
  simp only [Bool.and_eq_true, beq_iff_eq, GuaranteeScope.helper.injEq] at h
  have hit : e ∈ uses := List.mem_filter.mpr ⟨mem, by simp [h.1, h.2]⟩
  have nonempty : uses.isEmpty = false := by
    cases he : uses with
    | nil => simp [he] at hit
    | cons => rfl
  have all : uses.all (edgeRefused (setupErrors s)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨hm, prop⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, beq_iff_eq] at prop
    exact blocked x hm prop.1 prop.2
  have refused : refusedScope s (.helper id) g = true := by
    unfold refusedScope
    simp only [uses] at nonempty all
    simp [nonempty, all]
  exact ⟨by simp [guaranteeRow, refused], rfl⟩

/-- No helper guarantee can obtain evidence using another or an unresolved package. -/
theorem helper_choice_required (s : Setup) (d : GuaranteeDecl) (id : Nat)
    (helper : d.scope = .helper id) (est : establishedIn s d = true) :
    ∃ pkg, helperPackage s id = some pkg ∧ d.configuration = some pkg ∧
      installedIn s (.helper id) pkg = true ∧ releaserBound s.evidence pkg = true := by
  simp only [establishedIn, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Option.any_eq_true] at est
  obtain ⟨pkg, cfg, ⟨⟨rel, inst⟩, _⟩⟩ := est.2
  have gap := est.1.1.2.1.2
  refine ⟨pkg, ?_, cfg, helper ▸ inst, rel⟩
  apply Classical.byContradiction
  intro bad
  have neq : (some pkg == helperPackage s id) = false := by
    simp [Ne.symm bad]
  simp [evidenceGap, choiceGap, helper, cfg, neq] at gap

/-- The full transport inventory is in each endpoint's route-scope evidence. -/
theorem scope_has_participant (s : Setup) (r : Route) (mem : r ∈ s.routes) (u : UseSite)
    (site : u ∈ r.uses ∨ u ∈ s.evidence.uses) :
    u.part ∈ scopeParts s (.route r.routeId) :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨r, List.mem_filter.mpr ⟨mem, by simp⟩, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u, List.mem_append.mpr site, rfl⟩))⟩)

/-- Every established route guarantee has a compatibility statement covering each actual
participant, including a setup-wide selection with its own separate helper package. -/
theorem guarantee_participant_covered (s : Setup) (r : Route) (mem : r ∈ s.routes) (u : UseSite)
    (use : u ∈ r.uses ∨ u ∈ s.evidence.uses) (g : ResourceGuarantee)
    (est : establishedFor s (.route r.routeId) g = true) :
    ∃ row ∈ s.evidence.compatRecords, u.part = row.package ∨ u.part ∈ row.components := by
  obtain ⟨_, d, id, rev, _, _, c, res, _, _, _, _, _, _, seen, wit, _⟩ :=
    established_guarantee_context_covered s _ g est
  have sc : d.scope = .route r.routeId := by
    unfold resolveDecl at res
    cases h : s.guarantees.filter (fun x => x.scope == .route r.routeId && x.guarantee == g) with
    | nil => simp [h] at res
    | cons x xs =>
      simp only [h] at res
      split at res
      · cases res
        have hit := List.mem_filter.mp (h.symm ▸ List.mem_cons_self :
          d ∈ s.guarantees.filter (fun x => x.scope == .route r.routeId && x.guarantee == g))
        exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hit.2).1
      · contradiction
  simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, sc] at wit
  refine ⟨c, seen, ?_⟩
  rw [wit.1.1.1.1.1.1.1]
  exact wit.1.2 _ (scope_has_participant s r mem u use)

/-- The cause for a missing reachability witness differs from that of a wrong message. -/
theorem no_reachability_gap (s : Setup) (d : GuaranteeDecl)
    (absent : s.reachability.filter (fun x =>
      x.scope == d.scope && x.guarantee == d.guarantee) = []) :
    coverageGap s d = some .reachability := by simp [coverageGap, absent]

/-- A nonempty independent analysis names its actual and mismatched claimed messages. -/
theorem wrong_message_gap (s : Setup) (d : GuaranteeDecl) (x : Reachability)
    (actual : s.reachability.filter (fun y =>
      y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (root : x.roots ≠ []) (wrong : d.message ≠ some x.message) :
    coverageGap s d = some (.message x.message d.message) := by
  simp [coverageGap, actual, root, wrong]

/-- Every required guarantee is checked for both missing and ambiguous fields. -/
theorem required_scope_checked (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true) (active : s.mode ≠ .off) :
    (sc, g) ∈ requiredChecks s ∧
      ∀ f ∈ scopeFindings s (sc, g), f ∈ (reportFor s).findings := by
  have checked : (sc, g) ∈ requiredChecks s :=
    List.mem_flatMap.mpr ⟨_, requiredFor_mem_guaranteeScopes s sc g req,
      List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨by cases g <;> decide, req⟩, rfl⟩⟩
  refine ⟨checked, fun f hit => mem_allFindings_of_transition (List.mem_append_right _ ?_)⟩
  unfold compositionFindings
  rw [ite_eq_right active]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, checked, hit⟩)

/-- Required missing and disagreeing fields emit distinct forbidden findings by name. -/
theorem scope_policy_named (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true) (active : s.mode ≠ .off) :
    let fields := projectScopeFields s.guarantees sc g
    let flagged := fun sid => ∃ f ∈ (reportFor s).findings,
      f.rule = sid ∧ f.subject = sc.subject ∧ f.resource = some (sc, g) ∧ f.severity = .forbidden
    (fields.missing → flagged "req~ssr-strict-rule-policy-conflict~2") ∧
    (fields.ambiguous →
      flagged "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2") := by
  have record := (required_scope_checked s sc g req active).2
  constructor <;> intro problem
  · let f : Finding :=
      { subject := sc.subject, severity := .forbidden, resource := some (sc, g)
        input := .resource sc g
        rule := "req~ssr-strict-rule-policy-conflict~2"
        fix := "Supply every required scope dimension" }
    refine ⟨f, record f ?_, rfl, rfl, rfl, rfl⟩
    simp [scopeFindings, problem, f]
  · let f : Finding :=
      { subject := sc.subject, severity := .forbidden, resource := some (sc, g)
        input := .resource sc g
        rule := "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2"
        fix := "Resolve disagreeing scope dimensions" }
    refine ⟨f, record f ?_, rfl, rfl, rfl, rfl⟩
    simp [scopeFindings, problem, f]

/-- Helper-only gaps have explicit inapplicability and a named policy failure. -/
theorem helper_gap_reported (s : Setup) (req : PackageRequest) (hit : req ∈ helperRequests s)
    (active : s.mode ≠ .off) (gap : (classifyCombination s.evidence req).authority = .gap) :
    classifyCombination s.evidence req ∈ (reportFor s).classes ∧
      (classifyCombination s.evidence req).offered = none ∧
      ∃ f ∈ (reportFor s).findings, f.rule = "req~ssr-strict-rule-package-unoffered~1" ∧
        f.severity = .forbidden := by
  refine ⟨List.mem_map.mpr ⟨req, List.mem_append_right _ hit, rfl⟩, ?_, ?_⟩
  · rcases req with ⟨sc, req⟩
    cases req with
    | none => cases sc <;> rfl
    | some p =>
      cases res : resolvePackage s.evidence p.1 p.2 with
      | missing => simp [classifyCombination, res, PackageResolution.unoffered]
      | ambiguous => simp [classifyCombination, res, PackageResolution.unoffered] at gap
      | unique row =>
        cases auth : row.authority <;> simp [classifyCombination, res, auth,
          PackageRow.classify, PackageResolution.unoffered] at gap ⊢
        rename_i a
        cases a <;> simp_all
        split at gap <;> contradiction
  · let f : Finding :=
      { subject := (classifyCombination s.evidence req).scope.subject, combination := some req
        input := .package none req.1 req.2
        rule := "req~ssr-strict-rule-package-unoffered~1", severity := .forbidden,
        fix := "Supply the selected helper's offered package" }
    refine ⟨f, mem_allFindings_of_transition (List.mem_append_right _ ?_), rfl, rfl⟩
    unfold compositionFindings
    rw [ite_eq_right active]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨req, hit, by simp [helperFinding, gap, f]⟩))

/-- Every finalized report, including an omitted-only call, carries unconditional duties
and the exact snapshot lookup of the final check and all duty citations. -/
theorem group_citations_complete (g : GroupCall) (r : GroupReport)
    (stored : (enterGroup g).report = some r) :
    r.duties = basicDuties ∧ r.observation = observationLimits ∧
    ∀ sid ∈ survivorFinding.rule :: r.duties,
      statusAtReported g.repository g.statuses sid ∈ r.items := by
  unfold enterGroup at stored
  split at stored
  · contradiction
  split at stored
  · contradiction
  split at stored
  · contradiction
  unfold finalizeGroup at stored
  simp only at stored
  split at stored
  · contradiction
  cases stored
  exact ⟨rfl, rfl, fun sid hit => List.mem_map.mpr ⟨sid, hit, rfl⟩⟩

/-- Admission is a property of the whole composition, including an empty endpoint set. -/
theorem entry_endings (s : Setup) (clear : (prepare s).errors = []) :
    unboundAdapter s = none ∧
      ∀ r ∈ s.routes, (effectiveRoute r s.evidence).owns → r.hasIndependentEnding := by
  constructor
  · have core := (entry_clear _ clear).1
    cases h : unboundAdapter s with
    | none => rfl
    | some u => simp [coreErrors, h] at core
  · intro r mem own
    exact admitted_path _ (s.resolve r) s.evidence _ own (entry_admits_all _ clear _ mem)

/-- In every mode, reaching runtime implies path independence and no orphan selection. -/
theorem advance_endings (s : Setup) (next token : Nat) (rs : List Route)
    (entered : (advance (.init next) (.enter token s)).1 = .running rs) :
    unboundAdapter s = none ∧
      ∀ r ∈ rs, (effectiveRoute r s.evidence).owns → r.hasIndependentEnding := by
  dsimp only [advance] at entered
  split at entered
  · contradiction
  cases h : (prepare s).errors with
  | nil =>
    simp [h] at entered
    subst rs
    exact entry_endings s h
  | cons => simp [h] at entered

private theorem running_member (ms : List GroupMember) (go : Bool) (o : GroupOutcome)
    (rs : List Route) (hit : o ∈ runMembers go ms) (run : o.phase = .running rs) :
    ∃ m ∈ ms, m.id = o.id ∧ m.setup.routes = rs ∧ (prepare m.setup).errors = [] := by
  induction ms generalizing go with
  | nil => simp [runMembers] at hit
  | cons m ms ih =>
    rw [runMembers] at hit
    rcases List.mem_cons.mp hit with eq | tail
    · subst o
      cases go
      · contradiction
      simp only [ite_true, attemptMember] at run ⊢
      split at run
      · contradiction
      rename_i fresh
      simp only [fresh, ite_false]
      cases h : (prepare m.setup).errors with
      | nil =>
        simp [h] at run
        exact ⟨m, List.mem_cons_self, rfl, run, h⟩
      | cons => simp [h] at run
    · obtain ⟨n, mem, valid⟩ := ih _ tail
      exact ⟨n, List.mem_cons_of_mem _ mem, valid⟩

/-- Every entered member, including an entered prefix of a failed group, has its own
route and composition evidence. No permission follows from a successful peer. -/
theorem group_endings (g : GroupCall) (o : GroupOutcome) (rs : List Route)
    (hit : o ∈ (enterGroup g).outcomes) (run : o.phase = .running rs) :
    ∃ m ∈ g.members, m.id = o.id ∧ m.setup.routes = rs ∧ unboundAdapter m.setup = none ∧
      ∀ r ∈ rs, (effectiveRoute r m.setup.evidence).owns → r.hasIndependentEnding := by
  have member : o ∈ runMembers true g.members := by
    unfold enterGroup at hit
    split at hit
    · contradiction
    split at hit
    · contradiction
    split at hit
    · contradiction
    unfold finalizeGroup at hit
    split at hit <;> exact hit
  obtain ⟨m, mem, eq, routes, clear⟩ := running_member _ _ _ _ member run
  subst rs
  exact ⟨m, mem, eq, rfl, entry_endings m.setup clear⟩

/-- Each dependency of selected or scheduled work is included before the route's
claim and guarantee checks. Raw disclosure of an unused helper has no such effect. -/
theorem selected_revision_in_scope (s : Setup) (r : Route) (mem : r ∈ s.routes)
    (u : UseSite) (site : u ∈ (effectiveRoute r s.evidence).uses) (active : u.participates)
    (i v : Nat) (seen : Source.part i v ∈ helperInventory s (helperId u.part)) :
    Source.part i v ∈ scopeParts s (.route r.routeId) := by
  refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨r, List.mem_filter.mpr ⟨mem, by simp⟩, List.mem_append_right _ ?_⟩)
  refine List.mem_filter.mpr ⟨?_, rfl⟩
  apply List.mem_eraseDups.mpr
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨helperId u.part, ?_, List.mem_append_left _ seen⟩)
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨u, List.mem_filter.mpr ⟨site, active⟩, rfl⟩)

/-- A missing physical component defeats establishment even if some other check has
already refused entry. -/
theorem absent_component_blocks (s : Setup) (d : GuaranteeDecl) (p : Source)
    (used : p ∈ scopeParts s d.scope) (absent : s.evidence.members.any (·.contains p) = false) :
    establishedIn s d = false := by
  have missing : componentGap s d ≠ none := by
    intro nope
    simp [componentGap] at nope
    have build := nope.2 p used
    simp [Option.any_eq_true] at build absent
    grind
  have gap : evidenceGap s d ≠ none := by
    unfold evidenceGap
    cases choiceGap s d <;> cases dependencyGap s d.scope d.guarantee <;>
      cases h : componentGap s d <;> simp_all
  simp [establishedIn, gap]

/-- The same revision must also be covered by the guarantee's compatibility statement.
An independent helper credential cannot replace that coverage. -/
theorem uncovered_component_blocks (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (p : Source) (used : p ∈ scopeParts s sc)
    (uncovered : ∀ c ∈ s.evidence.compatRecords, p ≠ c.package ∧ p ∉ c.components) :
    establishedFor s sc g = false := by
  cases h : establishedFor s sc g with
  | false => rfl
  | true =>
    obtain ⟨_, d, id, rev, _, _, c, res, _, _, _, _, _, _, seen, wit, _⟩ :=
      established_guarantee_context_covered s sc g h
    have scope : d.scope = sc := by
      unfold resolveDecl at res
      cases rows : s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g) with
      | nil => simp [rows] at res
      | cons x xs =>
        simp only [rows] at res
        split at res
        · cases res
          have mem := List.mem_filter.mp (rows.symm ▸ List.mem_cons_self :
            d ∈ s.guarantees.filter (fun x => x.scope == sc && x.guarantee == g))
          exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp mem.2).1
        · contradiction
    simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, scope] at wit
    have miss := uncovered c seen
    rw [wit.1.1.1.1.1.1.1] at miss
    exact False.elim ((wit.1.2 p used).elim miss.1 miss.2)

/-- The issuer's paired declaration for an active admission creates a consumer edge
without requiring a redundant direct route request. -/
theorem supplier_required (s : Setup) (rid : Option Nat) (p cfg : Source)
    (sel : (rid,p) ∈ helperSelections s) (chosen : cfg ∈ choicesFor s (helperId p))
    (g : ResourceGuarantee) (contract : (cfg,helperId p,g) ∈ s.contractDependencies)
    (pkg : (cfg,helperId p,g) ∈ s.packageDependencies) :
    requiredFor s (.helper (helperId p)) g = true := by
  have edge : HelperEdge.mk rid (helperId p) (some p) g ∈ helperEdges s := by
    apply List.mem_eraseDups.mpr
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    refine List.mem_flatMap.mpr ⟨_, sel, List.mem_filterMap.mpr
      ⟨(cfg,helperId p,g), List.mem_filter.mpr ⟨contract, by simpa using pkg⟩, ?_⟩⟩
    simp [chosen]
  have need : mandatoryHelper s (.helper (helperId p)) g :=
    List.any_eq_true.mpr ⟨_, edge, by simp⟩
  simp [requiredFor, need]

/-- Moving shared uses to the endpoint changes neither participation nor issue scope. -/
theorem shared_reach (s : Setup) (r : Route) (i : Issue) :
    let localSetup := {s with evidence.uses := []}
    let localRoute := {r with uses := r.uses ++ s.evidence.uses}
    reached (effectiveRoute (s.resolve r) s.evidence) i =
      reached (effectiveRoute (localSetup.resolve localRoute) localSetup.evidence) i := by
  simp [Setup.resolve, effectiveRoute, helperInventory, choicesFor]

/-- Every positive helper invocation had its own inputs. -/
theorem admission_ran (s : Setup) (c : CheckRow) (hit : c ∈ (reportFor s).checks)
    (pass : c.outcome = .passed) (task : AdmissionCheck) (scheduled : task ∈ admissionPlan s)
    (same : task.1 = c.key) : task.2.1 () = true := by
  have ready := (positive_execution s c hit pass).2.1
  have all := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ready).2).2
  simpa [same] using List.all_eq_true.mp ((Bool.and_eq_true _ _).mp all).2 task scheduled

/-- Every positive package authority or compatibility check has a unique package record
for its own request, including helper-only decisions. -/
theorem credentials_executed (s : Setup) (c : CheckRow) (hit : c ∈ (reportFor s).checks)
    (pass : c.outcome = .passed)
    (rule : c.key.2 = "req~ssr-strict-rule-package-releaser-missing~1" ∨
      c.key.2 = "req~ssr-strict-rule-package-compat-missing~1") :
    (packageInputs s c.key.1) ≠ [] ∧ ∀ input ∈ packageInputs s c.key.1,
      ∃ id rev row, input.2 = some (id, rev) ∧
        resolvePackage s.evidence id rev = .unique row := by
  have ran := (positive_execution s c hit pass).2.1
  have ready := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ran).2).1
  have included : packageRules.contains c.key.2 = true := by
    rcases rule with eq | eq <;> rw [eq] <;> decide
  have other : (c.key.2 == "req~ssr-strict-rule-package-unoffered~1") = false := by
    rcases rule with eq | eq <;> rw [eq] <;> decide
  dsimp only [packageReady] at ready
  rw [included, other] at ready
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.false_or, List.all_eq_true,
    Bool.false_and, Option.any_eq_true] at ready
  refine ⟨ready.1, fun input mem => ?_⟩
  obtain ⟨⟨id, rev⟩, eq, check⟩ := ready.2 input mem
  cases h : resolvePackage s.evidence id rev with
  | unique row => exact ⟨id, rev, row, eq, h⟩
  | missing | ambiguous => simp [h] at check

/-- Omitted-only and partial groups have the same independently stated disclosure duty. -/
theorem group_obligation (g : GroupCall) (r : GroupReport)
    (stored : (enterGroup g).report = some r) : GroupReportObligation g r := by
  unfold enterGroup at stored
  split at stored
  · contradiction
  split at stored
  · contradiction
  split at stored
  · contradiction
  unfold finalizeGroup at stored
  split at stored
  · contradiction
  cases stored
  exact ⟨rfl, rfl, rfl⟩

/-! ## Dual-claim refusal completeness (`R2-SAF-03`, `Q191`) and enriched `advance` diagnostics
(`R2-SAF-06`, `Cov-4:A05`, `Cov-4:A06`) -/

/-- Any requested recovery claim on a route is always named in `buildErrors`, `setupErrors` and
the complete report's refusal list, even if another ordinary error occurred first, whenever route
builds run (no strict-build lock conflict) (`req~ssr-recovery-claim-refused~1`,
`req~ssr-recovery-claim-refusal-named-element~1`, `req~ssr-strict-report-named-refusals~1`). -/
theorem recovery_claim_refusal_named (s : Setup) (r : Route) (ticks : Nat)
    (mem : r ∈ s.routes) (req : r.recovery = some ticks) (free : strictLockConflict s = false) :
    (Subject.route r.routeId, Cause.recovery ticks) ∈ buildErrors s ∧
      (Subject.route r.routeId, Cause.recovery ticks) ∈ setupErrors s ∧
      (Subject.route r.routeId, Cause.recovery ticks) ∈ (reportFor s).refusals := by
  have hb : (Subject.route r.routeId, Cause.recovery ticks) ∈ buildErrors s := by
    unfold buildErrors
    apply List.mem_eraseDups.mpr
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨_, mem_buildsFor free mem, ?_⟩
    simp [req]
  have hs : (Subject.route r.routeId, Cause.recovery ticks) ∈ setupErrors s := by
    simp [setupErrors, hb]
  exact ⟨hb, hs, hs⟩

/-- Any requested throughput claim on a route is always named in `buildErrors`, `setupErrors` and
the complete report's refusal list, never masked behind a recovery refusal or earlier failure,
whenever route builds run (no strict-build lock conflict)
(`req~ssr-throughput-claim-refused-element~1`,
`req~ssr-throughput-claim-refusal-named-element~1`,
`req~ssr-strict-report-named-refusals~1`). -/
theorem throughput_claim_refusal_named (s : Setup) (r : Route) (rate : Nat)
    (mem : r ∈ s.routes) (req : r.throughput = some rate) (free : strictLockConflict s = false) :
    (Subject.route r.routeId, Cause.throughput rate) ∈ buildErrors s ∧
      (Subject.route r.routeId, Cause.throughput rate) ∈ setupErrors s ∧
      (Subject.route r.routeId, Cause.throughput rate) ∈ (reportFor s).refusals := by
  have hb : (Subject.route r.routeId, Cause.throughput rate) ∈ buildErrors s := by
    unfold buildErrors
    apply List.mem_eraseDups.mpr
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨_, mem_buildsFor free mem, ?_⟩
    simp [req]
  have hs : (Subject.route r.routeId, Cause.throughput rate) ∈ setupErrors s := by
    simp [setupErrors, hb]
  exact ⟨hb, hs, hs⟩

/-- When a route requests both an unestablished recovery claim and an unestablished throughput
claim, both exact named refusals appear in `buildErrors` and the complete report while both
corresponding claim rows are recorded as not admitted, whenever route builds run. -/
theorem dual_claim_refusals_named (s : Setup) (r : Route) (ticks rate : Nat)
    (mem : r ∈ s.routes) (hRec : r.recovery = some ticks) (hThr : r.throughput = some rate)
    (free : strictLockConflict s = false) :
    (Subject.route r.routeId, Cause.recovery ticks) ∈ buildErrors s ∧
      (Subject.route r.routeId, Cause.throughput rate) ∈ buildErrors s ∧
      (Subject.route r.routeId, Cause.recovery ticks) ∈ (reportFor s).refusals ∧
      (Subject.route r.routeId, Cause.throughput rate) ∈ (reportFor s).refusals ∧
      ClaimRow.mk r.routeId r.key (.recovery ticks) r.recoverySupport false ∈
        (reportFor s).claims ∧
      ClaimRow.mk r.routeId r.key (.throughput rate) r.throughputSupport false ∈
        (reportFor s).claims := by
  have h1 := recovery_claim_refusal_named s r ticks mem hRec free
  have h2 := throughput_claim_refusal_named s r rate mem hThr free
  have hRef : refusedRoute (setupErrors s) r.routeId = true := by
    unfold refusedRoute
    exact List.any_eq_true.mpr ⟨_, h1.2.1, by simp⟩
  have hRecRow :
      ClaimRow.mk r.routeId r.key (.recovery ticks) r.recoverySupport false ∈
        (reportFor s).claims := by
    refine List.mem_flatMap.mpr ⟨_, mem_buildsFor free mem, ?_⟩
    simp [claimRows, hRec, hRef]
  have hThrRow :
      ClaimRow.mk r.routeId r.key (.throughput rate) r.throughputSupport false ∈
        (reportFor s).claims := by
    refine List.mem_flatMap.mpr ⟨_, mem_buildsFor free mem, ?_⟩
    simp [claimRows, hThr, hRef]
  exact ⟨h1.1, h2.1, h1.2.2, h2.2.2, hRecRow, hThrRow⟩

/-- `advance` preserves the exact failing subject and cause of the first setup refusal
(`req~ssr-mode-init-failure-names-cause~1`, `req~ssr-mode-init-failure-names-route~1`). -/
theorem advance_preserves_subject_cause (n : Nat) (s : Setup) (sub : Subject) (cause : Cause)
    (rest : List (Subject × Cause)) (fail : (prepare s).errors = (sub, cause) :: rest) :
    ∃ err, advance (.init n) (.enter n s) = (.init (n + 1), some err) ∧
      err.subject = sub ∧ err.cause = cause := by
  refine ⟨advanceError (some s.provider) sub cause (prepare s).dispositions,
    by simp [advance, fail], rfl, rfl⟩

/-- A zero-depth route refusal through `advance` preserves the route identifier, cause `.depth`,
the queue-depth configuration setter, and completed refusal-path dispositions
(`req~ssr-mode-init-failure-names-route~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
theorem advance_route_depth_named (n id : Nat) (s : Setup) (rest : List (Subject × Cause))
    (fail : (prepare s).errors = (.route id, .depth) :: rest) :
    advance (.init n) (.enter n s) =
      (.init (n + 1), some ⟨.route id, .depth, none, .setter .queueDepth,
        (prepare s).dispositions⟩) := by
  simp [advance, advanceError, initDiagnosis, fail]

/-- A clock-provider check failure through `advance` preserves provider identity `p` alongside
subject `.transport`, cause `.providerFailed p diag`, the matching setter or non-setter diagnosis,
and completed refusal-path dispositions (`req~ssr-mode-entry-provider-failed-error~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
theorem advance_provider_failure_named (n p : Nat) (s : Setup) (diag : ClockDiagnosis)
    (rest : List (Subject × Cause))
    (fail : (prepare s).errors = (.transport, .providerFailed p diag) :: rest) :
    advance (.init n) (.enter n s) =
      (.init (n + 1), some ⟨.transport, .providerFailed p diag, some p,
        (match diag with | .providerSetter => .setter .clockProvider
                         | .nonSetter => .nonSetter .providerUnavailable),
        (prepare s).dispositions⟩) := by
  cases diag <;> simp [advance, advanceError, initDiagnosis, fail]

/-- An unreadable wall-clock failure through `advance` preserves provider identity `p` alongside
cause `.clocks p diag`, the matching setter or explicit non-setter diagnosis, and completed
refusal-path dispositions (`req~ssr-mode-entry-clock-unreadable-error~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
theorem advance_clock_failure_named (n p : Nat) (s : Setup) (diag : ClockDiagnosis)
    (rest : List (Subject × Cause))
    (fail : (prepare s).errors = (.transport, .clocks p diag) :: rest) :
    advance (.init n) (.enter n s) =
      (.init (n + 1), some ⟨.transport, .clocks p diag, some p,
        (match diag with | .nonSetter => .nonSetter .clockUnreadable
                         | .providerSetter => .setter .clockProvider),
        (prepare s).dispositions⟩) := by
  cases diag <;> simp [advance, advanceError, initDiagnosis, fail]

/-- Report-storage preflight shortage (`C − 1`, setup storage) and post-preflight physical
placement failure (`placed = false`, transport storage) produce distinct `advance` diagnostics
(`req~ssr-strict-report-capacity-shortage-refused~1`,
`req~ssr-strict-report-capacity-preflight~2`). -/
theorem advance_shortage_vs_placement_distinct (n : Nat) (sShort sPlace : Setup)
    (active : sShort.mode ≠ .off) (short : sShort.capacity < requiredCapacity sShort)
    (rest : List (Subject × Cause))
    (placeFail : (prepare sPlace).errors = (.transport, .storage) :: rest) :
    (advance (.init n) (.enter n sShort)).2 =
      some ⟨.setup, .storage, none, .setter .reportCapacity,
        disposeOwned sShort.ownedResources⟩ ∧
    (advance (.init n) (.enter n sPlace)).2 =
      some ⟨.transport, .storage, none, .nonSetter .placementFailed,
        (prepare sPlace).dispositions⟩ ∧
    (advance (.init n) (.enter n sShort)).2 ≠ (advance (.init n) (.enter n sPlace)).2 := by
  have hS : (advance (.init n) (.enter n sShort)).2 =
      some ⟨.setup, .storage, none, .setter .reportCapacity,
        disposeOwned sShort.ownedResources⟩ := by
    rw [shortage_entry sShort n active short]
  have hP : (advance (.init n) (.enter n sPlace)).2 =
      some ⟨.transport, .storage, none, .nonSetter .placementFailed,
        (prepare sPlace).dispositions⟩ := by
    simp [advance, advanceError, initDiagnosis, placeFail]
  refine ⟨hS, hP, ?_⟩
  rw [hS, hP]
  intro hEq
  cases hEq

/-! ## Strict-build lock enforcement across entry points (`W0C-SAF-02`, `DMC2-A07`) -/

/-- Unlocked builds never trigger a strict-build lock conflict, keeping unlocked setup and group
behavior invariant (`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_unlocked_invariant (s : Setup) (h : s.locked = false) :
    strictLockConflict s = false ∧ strictLockErrors s = [] := by
  simp [strictLockConflict, strictLockErrors, h]

/-- Under the strict-build setting, omitting a deployment selection yields `Locked`
(`req~ssr-strict-default-state-locked~1`). -/
theorem strict_lock_default_selection :
    selectMode true none = some .locked ∧ (Selection.locked).mode = .locked :=
  ⟨rfl, rfl⟩

/-- A strict-build locked setup requesting any mode other than `Locked` (`Off`, `Report`, or
explicit `Enforce`) is always refused by `prepare`; on `Off` it runs zero builds and names the
strict-build lock refusal first (`req~ssr-strict-lock~1`,
`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_refuses_prepare (s : Setup) (locked : s.locked = true)
    (nonLocked : s.mode ≠ .locked) :
    (prepare s).errors ≠ [] ∧
    (s.mode = .off → (prepare s).builds = []) ∧
    (s.mode = .off ∨ requiredCapacity s ≤ s.capacity →
      ∃ rest, (prepare s).errors = (.setup, .policy strictLockFinding) :: rest) := by
  have hConf : strictLockConflict s = true := by
    cases hm : s.mode <;> simp_all [strictLockConflict, selectMode]
  have hLockErr : strictLockErrors s = [(.setup, .policy strictLockFinding)] := by
    simp [strictLockErrors, hConf]
  have hSetupHead : ∃ rest, setupErrors s = (.setup, .policy strictLockFinding) :: rest := by
    simp [setupErrors, coreErrors, hLockErr]
  obtain ⟨rest, hRest⟩ := hSetupHead
  refine ⟨?_, ?_, ?_⟩
  · unfold prepare
    split
    · simp [hRest]
    · split
      · simp
      · simp [hRest]
  · intro hOff
    simp [prepare, hOff, hConf]
  · intro hBranch
    unfold prepare
    rcases hBranch with hOff | hFits
    · simp [hOff, hRest]
    · split
      · exact ⟨rest, hRest⟩
      · have hNotShort : ¬ s.capacity < requiredCapacity s := Nat.not_lt.mpr hFits
        simp [hNotShort, hRest]

/-- Successful `prepare` on a strict-build locked setup implies `s.mode = .locked`
(`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-default-state-locked~1`). -/
theorem strict_lock_entry_requires_locked (s : Setup) (locked : s.locked = true)
    (ok : (prepare s).errors = []) : s.mode = .locked := by
  by_cases h : s.mode = .locked
  · exact h
  · exact absurd ok (strict_lock_refuses_prepare s locked h).1

/-- No `advance` transition from initialization reaches `.running` on a strict-build locked
setup requesting a non-`Locked` mode; when `Off` or capacity suffices, `advance` surfaces the
exact strict-build lock policy diagnostic (`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_no_running_advance (s : Setup) (locked : s.locked = true)
    (nonLocked : s.mode ≠ .locked) (n token : Nat) :
    (∀ rs, (advance (.init n) (.enter token s)).1 ≠ .running rs) ∧
    (s.mode = .off ∨ requiredCapacity s ≤ s.capacity →
      advance (.init n) (.enter n s) =
        (.init (n + 1), some ⟨.setup, .policy strictLockFinding, none,
          .setter (.policy "req~ssr-strict-lock-deployment-data-refused~1"),
          (prepare s).dispositions⟩)) := by
  obtain ⟨hNe, _, hHead⟩ := strict_lock_refuses_prepare s locked nonLocked
  refine ⟨?_, ?_⟩
  · intro rs
    dsimp only [advance]
    split
    · simp
    · cases hErr : (prepare s).errors with
      | nil => exact absurd hErr hNe
      | cons e es => simp
  · intro hBranch
    obtain ⟨rest, hErr⟩ := hHead hBranch
    simp [advance, advanceError, initDiagnosis, strictLockFinding, hErr]

/-- No member outcome in `enterGroup` reaches `.running` on a strict-build locked setup with a
non-`Locked` mode (`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_no_running_group (g : GroupCall) (o : GroupOutcome) (rs : List Route)
    (hit : o ∈ (enterGroup g).outcomes) (run : o.phase = .running rs) :
    ∃ m ∈ g.members, m.id = o.id ∧ (m.setup.locked = true → m.setup.mode = .locked) := by
  have member : o ∈ runMembers true g.members := by
    unfold enterGroup at hit
    split at hit
    · contradiction
    split at hit
    · contradiction
    split at hit
    · contradiction
    unfold finalizeGroup at hit
    split at hit <;> exact hit
  obtain ⟨m, mem, eq, _, clear⟩ := running_member _ _ _ _ member run
  exact ⟨m, mem, eq, fun hLock => strict_lock_entry_requires_locked m.setup hLock clear⟩

/-- When every member of a group call is built with strict-build lock enabled and the group
requests any state other than `Locked`, zero members reach `.running` and any non-empty group
fails (`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_group_all_locked_no_running (g : GroupCall)
    (allLocked : ∀ m ∈ g.members, m.setup.locked = true) (nonLocked : g.mode ≠ .locked) :
    (∀ o ∈ (enterGroup g).outcomes, ∀ rs, o.phase ≠ .running rs) ∧
    (g.members ≠ [] → (enterGroup g).success = false) := by
  have noRun : ∀ o ∈ (enterGroup g).outcomes, ∀ rs, o.phase ≠ .running rs := by
    intro o hit rs hRun
    have hAlign : ¬ (g.members.any fun m => m.setup.mode != g.mode) = true := by
      unfold enterGroup at hit
      split at hit
      · contradiction
      split at hit
      · contradiction
      split at hit
      · contradiction
      assumption
    obtain ⟨m, mem, _, hLockMode⟩ := strict_lock_no_running_group g o rs hit hRun
    by_cases hEq : m.setup.mode = g.mode
    · exact nonLocked (hEq ▸ hLockMode (allLocked m mem))
    · exact hAlign (List.any_eq_true.mpr ⟨m, mem, by simp [hEq]⟩)
  refine ⟨noRun, ?_⟩
  intro hNonEmpty
  unfold enterGroup
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i hNotAlign
  cases hms : g.members with
  | nil => exact absurd hms hNonEmpty
  | cons m rest =>
    have hMem : m ∈ g.members := hms ▸ List.mem_cons_self
    have hMode : m.setup.mode = g.mode := by
      by_cases hEq : m.setup.mode = g.mode
      · exact hEq
      · exact False.elim (hNotAlign (List.any_eq_true.mpr ⟨m, hMem, by simp [hEq]⟩))
    have hRef : (prepare m.setup).errors ≠ [] :=
      (strict_lock_refuses_prepare m.setup (allLocked m hMem) (hMode ▸ nonLocked)).1
    have hHeadFail : (attemptMember m).errors.isEmpty = false := by
      unfold attemptMember
      split
      · simp
      · simp [hRef]
    unfold finalizeGroup
    simp only [runMembers, ite_true, List.all_cons, hHeadFail, Bool.and_false, Bool.false_and]
    split <;> rfl

/-! ## Refusal-path one-disposition-per-owned-resource duty (`W0C-SAF-04`, `DMC2-A03`), hardened
against duplicate identities and unlawful retention (`CL-4C`, `RT-04`, `RT-05`) -/

/-- Every kept statement comes from the input and carries an identity not yet seen. -/
theorem firstById_sub (seen : List Nat) :
    ∀ (L : List SetupResource) (y : SetupResource), y ∈ firstById seen L → y ∈ L ∧ y.id ∉ seen
  | [], y, h => by simp [firstById] at h
  | r :: rest, y, h => by
    unfold firstById at h
    split at h
    · have := firstById_sub seen rest y h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rename_i hr
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨List.mem_cons_self, hr⟩
      · have := firstById_sub (r.id :: seen) rest y h'
        exact ⟨List.mem_cons_of_mem _ this.1, fun hs => this.2 (List.mem_cons_of_mem _ hs)⟩

/-- Kept identities are pairwise distinct. -/
theorem firstById_nodup (seen : List Nat) :
    ∀ L : List SetupResource, ((firstById seen L).map SetupResource.id).Nodup
  | [] => by simp [firstById]
  | r :: rest => by
    unfold firstById
    split
    · exact firstById_nodup seen rest
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, firstById_nodup (r.id :: seen) rest⟩
      intro hm
      obtain ⟨y, hy, hid⟩ := List.mem_map.mp hm
      exact (firstById_sub (r.id :: seen) rest y hy).2 (by rw [hid]; exact List.mem_cons_self)

/-- Every input identity is either already seen or kept once. -/
theorem firstById_covers (seen : List Nat) :
    ∀ (L : List SetupResource) (x : SetupResource), x ∈ L →
      x.id ∈ seen ∨ ∃ y ∈ firstById seen L, y.id = x.id
  | [], x, h => by simp at h
  | r :: rest, x, h => by
    unfold firstById
    split
    · rename_i hr
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl hr
      · exact firstById_covers seen rest x h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · rcases firstById_covers (r.id :: seen) rest x h' with hs | ⟨y, hy, hid⟩
        · rcases List.mem_cons.mp hs with heq | hs'
          · exact Or.inr ⟨r, List.mem_cons_self, heq.symm⟩
          · exact Or.inl hs'
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hid⟩

/-- A disposable statement is owned, lawful and agrees with every owned statement of its
identity. -/
theorem disposable_spec {rs : List SetupResource} {x : SetupResource}
    (hx : x.disposable rs = true) :
    x.ownedBySetup = true ∧ ∀ y ∈ rs, y.ownedBySetup = true → y.id = x.id →
      y.lawfulDisposition = true ∧ y.disposition = x.disposition := by
  simp only [SetupResource.disposable, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    beq_iff_eq] at hx
  exact ⟨hx.1, fun y hy own hid => hx.2 y ⟨hy, own, hid⟩⟩

/-- Disposability is a property of the identity: every owned statement of a disposable identity is
disposable with the same disposition. -/
theorem disposable_same_id {rs : List SetupResource} {x y : SetupResource}
    (hx : x.disposable rs = true) (hy : y ∈ rs) (own : y.ownedBySetup = true) (hid : y.id = x.id) :
    y.disposable rs = true ∧ y.disposition = x.disposition := by
  obtain ⟨_, all⟩ := disposable_spec hx
  have hyx := all y hy own hid
  refine ⟨?_, hyx.2⟩
  simp only [SetupResource.disposable, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    beq_iff_eq]
  refine ⟨own, fun z ⟨hz, zown, zid⟩ => ?_⟩
  have hzx := all z hz zown (zid.trans hid)
  exact ⟨hzx.1, by simp [hzx.2, hyx.2]⟩

/-- Every disposable owned statement is lawful. -/
theorem disposable_lawful {rs : List SetupResource} {x : SetupResource} (mem : x ∈ rs)
    (hx : x.disposable rs = true) : x.lawfulDisposition = true :=
  ((disposable_spec hx).2 x mem (disposable_spec hx).1 rfl).1

/-- Members of the validated inventory are disposable statements of the input. -/
theorem mem_disposalInventory {rs : List SetupResource} {y : SetupResource}
    (h : y ∈ disposalInventory rs) : y ∈ rs ∧ y.disposable rs = true :=
  List.mem_filter.mp (firstById_sub [] _ y h).1

/-- Count of records for an identity, read on the validated inventory. -/
theorem dispositionCount_disposeOwned (id : Nat) (rs : List SetupResource) :
    dispositionCount id (disposeOwned rs) =
      ((disposalInventory rs).filter fun r => r.id == id).length := by
  simp [dispositionCount, disposeOwned, List.filter_map, Function.comp_def]

/-- A list with distinct identities holds at most one entry per identity. -/
theorem filter_id_le_one (id : Nat) :
    ∀ L : List SetupResource, (L.map SetupResource.id).Nodup →
      (L.filter fun r => r.id == id).length ≤ 1
  | [], _ => by simp
  | r :: rest, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases h : r.id = id
    · have zero : (rest.filter fun r => r.id == id) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨zmem, zid⟩ := List.mem_filter.mp hz
        exact nd.1 (List.mem_map.mpr ⟨z, zmem, by simpa [h] using zid⟩)
      simp [h, zero]
    · simpa [List.filter_cons, h] using filter_id_le_one id rest nd.2

/-- Unconditional at-most-once execution: for every identity and every inventory, including
duplicated, conflicting, transferred-out and unlawful rows, the refusal path completes at most one
disposition record (`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-one-disposition~2`).
No caller-supplied `Nodup` premise is needed. -/
theorem dispose_owned_at_most_once (rs : List SetupResource) (id : Nat) :
    dispositionCount id (disposeOwned rs) ≤ 1 := by
  rw [dispositionCount_disposeOwned]
  exact filter_id_le_one id _ (firstById_nodup [] _)

/-- Exact count: an identity receives one record exactly when some owned statement of it is
lawfully and consistently established, and none otherwise (`req~ssr-init-one-disposition~2`,
`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_count (rs : List SetupResource) (id : Nat) :
    dispositionCount id (disposeOwned rs) =
      if rs.any (fun x => x.id == id && x.disposable rs) then 1 else 0 := by
  have le := dispose_owned_at_most_once rs id
  rw [dispositionCount_disposeOwned] at le ⊢
  split
  · rename_i hany
    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hxp
    rcases firstById_covers [] _ x (List.mem_filter.mpr ⟨hx, hxp.2⟩) with hs | ⟨y, hy, hid⟩
    · simp at hs
    · have pos : 0 < ((disposalInventory rs).filter fun r => r.id == id).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hy, by simp [hid, hxp.1]⟩)
      omega
  · rename_i hnone
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨yinv, yid⟩ := List.mem_filter.mp hy
    obtain ⟨ymem, ydisp⟩ := mem_disposalInventory yinv
    exact hnone (List.any_eq_true.mpr ⟨y, ymem, by simpa [ydisp] using yid⟩)

/-- Every completed record is synchronous on the refusing path, uses no release service or
pending-cleanup queue, and executes the lawful, consistently established disposition of an owned
statement of its identity (`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-destroyed-on-refusing-path~2`, `req~ssr-init-no-release-service~1`,
`req~ssr-init-no-pending-cleanup-queue~2`, `req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_sound (rs : List SetupResource) (d : DispositionRecord)
    (hd : d ∈ disposeOwned rs) :
    d.onRefusingPath = true ∧ d.usedReleaseService = false ∧ d.usedPendingCleanup = false ∧
      ∃ r ∈ rs, r.ownedBySetup = true ∧ r.lawfulDisposition = true ∧ r.disposable rs = true ∧
        r.id = d.resourceId ∧ r.disposition = d.executed := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
  obtain ⟨rmem, rdisp⟩ := mem_disposalInventory hr
  exact ⟨rfl, rfl, rfl, r, rmem, (disposable_spec rdisp).1, disposable_lawful rmem rdisp, rdisp,
    rfl, rfl⟩

/-- Every emitted `.retained` record retains startup storage only: the owned statement it executes
is startup storage with a lawful disposition. Non-startup storage can never be emitted as retained
(`req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_retained_lawful (rs : List SetupResource) (d : DispositionRecord)
    (hd : d ∈ disposeOwned rs) (ret : d.executed = .retained) :
    ∃ r ∈ rs, r.ownedBySetup = true ∧ r.startupStorage = true ∧ r.lawfulDisposition = true ∧
      r.id = d.resourceId := by
  obtain ⟨_, _, _, r, rmem, own, lawful, _, rid, rdisp⟩ := dispose_owned_sound rs d hd
  have start : r.startupStorage = true := by
    simp only [SetupResource.lawfulDisposition, Bool.or_eq_true, bne_iff_ne, ne_eq] at lawful
    rcases lawful with h | h
    · exact absurd (rdisp.trans ret) h
    · exact h
  exact ⟨r, rmem, own, start, lawful, rid⟩

/-- A non-startup statement whose stated disposition is `Retained` is never executed: its identity
receives no record and the statement is reported unaccounted
(`req~ssr-init-retain-startup-only~1`). -/
theorem unlawful_retention_never_executed (rs : List SetupResource) (r : SetupResource)
    (mem : r ∈ rs) (own : r.ownedBySetup = true) (ret : r.disposition = .retained)
    (nonStartup : r.startupStorage = false) :
    (∀ d ∈ disposeOwned rs, d.resourceId = r.id → False) ∧
      r ∈ unaccountedOwned rs (disposeOwned rs) := by
  have unlawful : r.lawfulDisposition = false := by
    simp [SetupResource.lawfulDisposition, ret, nonStartup]
  have none : ∀ d ∈ disposeOwned rs, d.resourceId = r.id → False := by
    intro d hd hid
    obtain ⟨_, _, _, x, _, _, _, xdisp, xid, _⟩ := dispose_owned_sound rs d hd
    have := (disposable_spec xdisp).2 r mem own (hid.symm.trans xid.symm) |>.1
    rw [unlawful] at this
    contradiction
  refine ⟨none, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem, own⟩, by simp [unlawful]⟩⟩

/-- Exact accounting: after the refusal path, the unaccounted owned statements are exactly the
owned statements without a lawfully and consistently established disposition. Unlawful retention
and conflicting duplicate statements are therefore always visible, never silently passed
(`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_unaccounted (rs : List SetupResource) :
    unaccountedOwned rs (disposeOwned rs) =
      rs.filter fun r => r.ownedBySetup && !r.disposable rs := by
  unfold unaccountedOwned
  rw [List.filter_filter]
  apply List.filter_congr
  intro r mem
  cases own : r.ownedBySetup
  · simp
  · simp only [Bool.true_and, Bool.and_true]
    congr 1
    cases hr : r.disposable rs
    · -- Not disposable: no record exists for this identity, or the statement is unlawful.
      have zero : dispositionCount r.id (disposeOwned rs) = 0 := by
        rw [dispose_owned_count]
        split
        · rename_i hany
          obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hxp
          have := (disposable_same_id hxp.2 mem own hxp.1.symm).1
          rw [hr] at this
          contradiction
        · rfl
      simp [zero]
    · have lawful := disposable_lawful mem hr
      have one : dispositionCount r.id (disposeOwned rs) = 1 := by
        rw [dispose_owned_count]
        have hany : rs.any (fun x => x.id == r.id && x.disposable rs) = true :=
          List.any_eq_true.mpr ⟨r, mem, by simp [hr]⟩
        simp [hany]
      obtain hs | ⟨y, hy, hid⟩ := firstById_covers [] _ r (List.mem_filter.mpr ⟨mem, hr⟩)
      · simp at hs
      obtain ⟨ymem, ydisp⟩ := mem_disposalInventory hy
      have same := (disposable_same_id ydisp mem own hid.symm).2
      have hit : ((disposeOwned rs).any fun d =>
          d.resourceId == r.id && d.executed == r.disposition &&
          d.onRefusingPath && !d.usedReleaseService && !d.usedPendingCleanup) = true :=
        List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, by simp [hid, same]⟩
      simp [lawful, one, hit]

/-- Nothing is left unaccounted exactly when the owned inventory states one lawful, consistent
disposition per identity (`req~ssr-init-one-disposition~2`, `req~ssr-init-retain-startup-only~1`).
-/
theorem dispose_owned_unaccounted_iff (rs : List SetupResource) :
    unaccountedOwned rs (disposeOwned rs) = [] ↔ inventoryValid rs = true := by
  rw [dispose_owned_unaccounted, inventoryValid, List.filter_eq_nil_iff, List.all_eq_true]
  constructor
  · intro h r hr
    obtain ⟨mem, own⟩ := List.mem_filter.mp hr
    have := h r mem
    simp only [own, Bool.true_and, Bool.not_eq_true'] at this
    simpa using this
  · intro h r mem
    cases own : r.ownedBySetup
    · simp
    · have := h r (List.mem_filter.mpr ⟨mem, own⟩)
      simp [this]

/-- `disposeOwned` executes every lawfully established disposition synchronously on the refusing
path without touching any runtime release service or pending-cleanup queue, emits records strictly
for owned, lawful statements, and leaves unaccounted exactly the statements lacking a lawful,
consistent disposition (`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-destroyed-on-refusing-path~2`, `req~ssr-init-no-release-service~1`,
`req~ssr-init-no-pending-cleanup-queue~2`, `req~ssr-init-retain-startup-only~1`,
`req~ssr-init-refusal-returned-after-dispositions~1`). -/
theorem dispose_owned_complete (rs : List SetupResource) :
    (unaccountedOwned rs (disposeOwned rs) = [] ↔ inventoryValid rs = true) ∧
    (∀ d ∈ disposeOwned rs,
      d.onRefusingPath = true ∧ d.usedReleaseService = false ∧ d.usedPendingCleanup = false ∧
      ∃ r ∈ rs, r.ownedBySetup = true ∧ r.lawfulDisposition = true ∧ r.id = d.resourceId ∧
        r.disposition = d.executed) := by
  refine ⟨dispose_owned_unaccounted_iff rs, fun d hd => ?_⟩
  obtain ⟨h1, h2, h3, r, rmem, own, lawful, _, rid, rdisp⟩ := dispose_owned_sound rs d hd
  exact ⟨h1, h2, h3, r, rmem, own, lawful, rid, rdisp⟩

/-- `prepare` executes the identity-keyed, lawful disposition inventory on any refusal (leaving
unaccounted exactly the invalid statements, hence nothing on a valid inventory) and executes none
on admission (`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-refusal-returned-after-dispositions~1`). -/
theorem prepare_refusal_dispositions (s : Setup) :
    ((prepare s).errors ≠ [] →
      (prepare s).dispositions = disposeOwned s.ownedResources ∧
      (unaccountedOwned s.ownedResources (prepare s).dispositions = [] ↔
        inventoryValid s.ownedResources = true)) ∧
    ((prepare s).errors = [] → (prepare s).dispositions = []) := by
  have hDisp : (prepare s).dispositions = refusalDispositions s (prepare s).errors := by
    unfold prepare
    split
    · rfl
    · split <;> rfl
  refine ⟨?_, ?_⟩
  · intro hNe
    have hEq : (prepare s).dispositions = disposeOwned s.ownedResources := by
      rw [hDisp, refusalDispositions]
      simp [hNe]
    exact ⟨hEq, hEq ▸ dispose_owned_unaccounted_iff s.ownedResources⟩
  · intro hEmpty
    rw [hDisp, refusalDispositions, hEmpty]
    rfl

/-- Every refusal-path record of `prepare` is at most once per identity, unconditionally
(`req~ssr-init-destroyed-at-most-once~2`). -/
theorem prepare_dispositions_at_most_once (s : Setup) (id : Nat) :
    dispositionCount id (prepare s).dispositions ≤ 1 := by
  by_cases h : (prepare s).errors = []
  · rw [(prepare_refusal_dispositions s).2 h]; simp [dispositionCount]
  · rw [((prepare_refusal_dispositions s).1 h).1]; exact dispose_owned_at_most_once _ id

/-- Every refused `advance` entry carries the completed synchronous refusal-path dispositions,
at most once per identity, accounting for every owned resource exactly when the inventory is valid,
and never touching a runtime release service or pending-cleanup queue
(`req~ssr-mode-init-failure-consumes-value~1`, `req~ssr-init-one-disposition~2`,
`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
theorem advance_refusal_dispositions_complete (n : Nat) (s : Setup) (sub : Subject)
    (cause : Cause) (rest : List (Subject × Cause))
    (fail : (prepare s).errors = (sub, cause) :: rest) :
    ∃ err, advance (.init n) (.enter n s) = (.init (n + 1), some err) ∧
      err.subject = sub ∧ err.cause = cause ∧
      err.dispositions = disposeOwned s.ownedResources ∧
      (unaccountedOwned s.ownedResources err.dispositions = [] ↔
        inventoryValid s.ownedResources = true) ∧
      (∀ id, dispositionCount id err.dispositions ≤ 1) ∧
      ∀ d ∈ err.dispositions,
        d.onRefusingPath = true ∧ d.usedReleaseService = false ∧ d.usedPendingCleanup = false := by
  have hNe : (prepare s).errors ≠ [] := by simp [fail]
  have hPrepDisp := (prepare_refusal_dispositions s).1 hNe
  refine ⟨advanceError (some s.provider) sub cause (prepare s).dispositions,
    by simp [advance, fail], rfl, rfl, hPrepDisp.1, hPrepDisp.2,
    fun id => prepare_dispositions_at_most_once s id, ?_⟩
  intro d hd
  rw [hPrepDisp.1] at hd
  obtain ⟨hPath, hRel, hPend, _⟩ := dispose_owned_sound s.ownedResources d hd
  exact ⟨hPath, hRel, hPend⟩

/-- On a refused entry, every resource owned by `s` with a lawfully established disposition is
already accounted for by its completed refusal-path disposition before the refusal returns (all of
them on a valid inventory); the stale handle `n` is still refused as `.consumed` (without taking or
disposing any resource), and presenting a fresh setup with fresh token `n + 1` recomputes all checks
and placements from scratch (`req~ssr-mode-init-failure-consumes-value~1`,
`req~ssr-mode-fresh-checks-again~1`, `req~ssr-mode-fresh-places-again~1`,
`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
theorem retry_after_refusal_clean (n : Nat) (s fresh : Setup) (err : Subject × Cause)
    (rest : List (Subject × Cause)) (fail : (prepare s).errors = err :: rest) :
    let res := advance (.init n) (.enter n s)
    (∃ advErr, res = (.init (n + 1), some advErr) ∧
      (unaccountedOwned s.ownedResources advErr.dispositions = [] ↔
        inventoryValid s.ownedResources = true)) ∧
    advance res.1 (.enter n fresh) =
      (res.1, some ⟨.setup, .consumed, none, .nonSetter .handleConsumed, []⟩) ∧
    ((advance res.1 (.enter (n + 1) fresh)).1 = .running fresh.routes ↔
      (prepare fresh).errors = []) := by
  obtain ⟨advErr, hAdv, _, _, _, hClean, _⟩ :=
    advance_refusal_dispositions_complete n s err.1 err.2 rest fail
  have hRetry := retry_from_scratch n s fresh err rest fail
  exact ⟨⟨advErr, hAdv, hClean⟩, hRetry.1, hRetry.2⟩

/-! ## External-supervisor reset-domain restart premise (`W0C-SAF-05`, `DMC2-A04`,
`DEEP-32:F-L-01`) -/

/-- One element-level step on a group preserves the frozen settings of every runtime or
safe-stop member (`req~ssr-mode-one-way~2`). -/
theorem group_element_step_frozen (group : List Phase) (idx k : Nat) (a : Action)
    (p : Phase) (rs : List Route) (hAt : group[k]? = some p) (hFrozen : frozen p = some rs) :
    ∃ p', (groupElementStep group idx a)[k]? = some p' ∧ frozen p' = some rs := by
  induction group generalizing idx k with
  | nil => simp at hAt
  | cons hd tl ih =>
    cases idx with
    | zero =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst hAt
        refine ⟨(advance hd a).1, by simp [groupElementStep], ?_⟩
        exact runtime_frozen hd rs [a] hFrozen
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hAt
        exact ⟨p, by simp [groupElementStep, hAt], hFrozen⟩
    | succ idx' =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst hAt
        exact ⟨hd, by simp [groupElementStep], hFrozen⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hAt
        obtain ⟨p', hNext, hFrz⟩ := ih idx' k' hAt
        exact ⟨p', by simp [groupElementStep, hNext], hFrz⟩

/-- Across any finite trace of element actions on a group, no member that has entered runtime
mode or safe-stop ever returns to `.init` (`req~ssr-mode-one-way~2`,
`req~ssr-mode-ends-with-process~1`). -/
theorem group_element_steps_no_way_back (group : List Phase) (steps : List (Nat × Action))
    (k : Nat) (p : Phase) (rs : List Route) (hAt : group[k]? = some p)
    (hFrozen : frozen p = some rs) :
    ∃ p', (steps.foldl (fun g st => groupElementStep g st.1 st.2) group)[k]? = some p' ∧
      frozen p' = some rs ∧ ∀ n, p' ≠ .init n := by
  induction steps generalizing group p with
  | nil =>
    refine ⟨p, hAt, hFrozen, fun n hInit => ?_⟩
    rw [hInit] at hFrozen
    simp [frozen] at hFrozen
  | cons st rest ih =>
    obtain ⟨p1, hAt1, hFrz1⟩ := group_element_step_frozen group st.1 k st.2 p rs hAt hFrozen
    exact ih (groupElementStep group st.1 st.2) p1 hAt1 hFrz1

/-- Any external-supervisor `restartGroup` carries whole-domain coverage, complete participant
termination, strict incarnation monotonicity, and fresh instance-scoped handles
(`req~ssr-mode-one-way~2`, `req~ssr-mode-ends-with-process~1`,
`req~ssr-mode-fresh-no-reuse-runtime-value~1`, `req~ssr-mode-restart~1`,
`aou~seooc-whole-domain-restart~1`). -/
theorem restart_requires_whole_domain_end (group : List Phase) (ended : SupervisorDomainEnd group) :
    ended.domain.members = group ∧
    (ended.domain.participants.map DomainParticipant.id).Nodup ∧
    group.length ≤ ended.domain.participants.length ∧
    ended.domain.wholeDomainEnded = true ∧
    ended.domain.endedIncarnation < ended.nextIncarnation ∧
    (∀ n, Phase.init n ∈ group → n < ended.freshToken) ∧
    (∀ n ∈ ended.domain.tokenHistory, n < ended.freshToken) ∧
    restartGroup group ended = group.map fun _ => .init ended.freshToken :=
  ⟨ended.coversWholeDomain, ended.participantsUnique, ended.coversParticipants, ended.domainEnded,
    ended.freshIncarnation, fun n h => ended.tokenFresh n (ended.historyCoversLive n h),
    ended.tokenFresh, rfl⟩

/-- An unterminated participant in the reset domain makes `SupervisorDomainEnd` uninhabited,
so no whole-domain restart premise can be formed while any core, peer, transport, or DMA
participant has not terminated (`req~ssr-mode-ends-with-process~1`,
`aou~seooc-whole-domain-restart~1`, `DEEP-32:F-L-01`). -/
theorem restart_blocked_by_unterminated (group : List Phase) (d : ResetDomain)
    (pt : DomainParticipant) (mem : pt ∈ d.participants) (live : pt.terminated = false) :
    ¬ ∃ e : SupervisorDomainEnd group, e.domain = d := by
  rintro ⟨e, hDom⟩
  have hAll : d.wholeDomainEnded = true := hDom ▸ e.domainEnded
  have hTerm := List.all_eq_true.mp hAll pt mem
  simp [live] at hTerm

/-- A partial reset domain omitting or altering members of `group` cannot satisfy
`SupervisorDomainEnd` (`aou~seooc-whole-domain-restart~1`). -/
theorem restart_blocked_by_partial_domain (group : List Phase) (d : ResetDomain)
    (partialDom : d.members ≠ group) :
    ¬ ∃ e : SupervisorDomainEnd group, e.domain = d := by
  rintro ⟨e, hDom⟩
  exact partialDom (hDom ▸ e.coversWholeDomain)

/-- Repeated participant identities make `SupervisorDomainEnd` uninhabited, so a duplicated
participant can never stand in for an omitted one (`aou~seooc-whole-domain-restart~1`,
`CL-4D`, `RT-11`). -/
theorem restart_blocked_by_duplicate_participants (group : List Phase) (d : ResetDomain)
    (dup : ¬ (d.participants.map DomainParticipant.id).Nodup) :
    ¬ ∃ e : SupervisorDomainEnd group, e.domain = d := by
  rintro ⟨e, rfl⟩
  exact dup e.participantsUnique

/-- The supervisor's token history is never empty for a non-empty domain, so the fresh token
strictly exceeds at least one recorded handle and is never vacuously `0`, even when every member is
running or stopped (`req~ssr-mode-fresh-no-reuse-runtime-value~1`, `CL-4D`, `RT-11`). -/
theorem restart_token_nonvacuous (group : List Phase) (ended : SupervisorDomainEnd group)
    (nonempty : group ≠ []) : ∃ n ∈ ended.domain.tokenHistory, n < ended.freshToken ∧
      0 < ended.freshToken := by
  have len := ended.historyPerMember
  cases h : ended.domain.tokenHistory with
  | nil =>
    rw [h] at len
    cases group with
    | nil => exact absurd rfl nonempty
    | cons _ _ => simp at len
  | cons n _ =>
    have lt := ended.tokenFresh n (by rw [h]; exact List.mem_cons_self)
    exact ⟨n, List.mem_cons_self, lt, Nat.lt_of_le_of_lt (Nat.zero_le n) lt⟩

/-- After a supervised restart, every successor phase refuses any saved `.enter` whose handle the
ended instance issued (active or historical) as consumed, preserving its fresh phase, so no prior
action replays into the successor instance (`req~ssr-mode-fresh-no-reuse-runtime-value~1`,
`req~ssr-mode-restart~1`, `CL-4D`, `RT-11`). -/
theorem restart_refuses_prior_tokens (group : List Phase) (ended : SupervisorDomainEnd group)
    (t : Nat) (prior : t ∈ ended.domain.tokenHistory) (s : Setup) :
    ∀ p ∈ restartGroup group ended,
      advance p (.enter t s) = (p, some (advanceError none .setup .consumed)) := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  have ne : t ≠ ended.freshToken := Nat.ne_of_lt (ended.tokenFresh t prior)
  simp [advance, ne]

/-- Concrete `RT-11` replay witness from the red-team report, now refused: a running/stopped pair
with duplicated participant `1` admits no supervisor premise, and with distinct participants and a
recorded history the restarted phases refuse the saved `.enter 0`. -/
private def rt11Ended : List Phase := [.running [], .safeStop []]

private def rt11Witness : SupervisorDomainEnd rt11Ended :=
  { domain := ⟨1, 0, rt11Ended, [⟨1, true⟩, ⟨2, true⟩], [0, 1]⟩
    coversWholeDomain := rfl
    participantsUnique := by decide
    coversParticipants := by decide
    domainEnded := rfl
    historyCoversLive := by intro n hn; simp [rt11Ended] at hn
    historyPerMember := by decide
    nextIncarnation := 1
    freshIncarnation := by decide
    freshToken := 2
    tokenFresh := by intro n hn; simp at hn; omega }

theorem rt11_replay_blocked :
    (¬ ∃ e : SupervisorDomainEnd rt11Ended,
      e.domain = ⟨1, 0, rt11Ended, [⟨1, true⟩, ⟨1, true⟩], [0, 1]⟩) ∧
    restartGroup rt11Ended rt11Witness = [.init 2, .init 2] ∧
    ∀ p ∈ restartGroup rt11Ended rt11Witness, ∀ s : Setup,
      advance p (.enter 0 s) = (p, some (advanceError none .setup .consumed)) :=
  ⟨restart_blocked_by_duplicate_participants _ _ (by decide), rfl,
    fun p hp s => restart_refuses_prior_tokens _ rt11Witness 0 (by decide) s p hp⟩

/-! ## Custom-platform contract-test evidence check (`W0C2-SAF-01`, `EC6`) -/

/-- Non-custom setups (`customPlatform = false`) produce zero custom-platform findings and retain
bit-identical `plannedKeys`, `transitionFindings`, `findingBound`, and `requiredCapacity`
independently of `customEvidence`, preserving `HOLD-RT2-Q262` (`enterGroup`) thresholds
(`req~ssr-strict-rule-custom-platform~1`). -/
theorem custom_platform_non_custom_invariant (s : Setup) (h : s.customPlatform = false)
    (ev : Option String) :
    customPlatformFindings s = [] ∧
    plannedKeys { s with customEvidence := ev } = plannedKeys s ∧
    transitionFindings { s with customEvidence := ev } = transitionFindings s ∧
    findingBound { s with customEvidence := ev } = findingBound s ∧
    requiredCapacity { s with customEvidence := ev } = requiredCapacity s := by
  have hc1 : customPlatformFindings s = [] := by simp [customPlatformFindings, h]
  have hc2 : customPlatformFindings { s with customEvidence := ev } = [] := by
    simp [customPlatformFindings, h]
  have hObs : observedGraph { s with customEvidence := ev } = observedGraph s := by
    rfl
  have hComp : compositionFindings { s with customEvidence := ev } = compositionFindings s := by
    rfl
  have hPlan : plannedKeys { s with customEvidence := ev } = plannedKeys s := by
    rfl
  have hTrans : transitionFindings { s with customEvidence := ev } = transitionFindings s := by
    simp only [transitionFindings, hObs, hComp, hc1, hc2]
  have hFB : findingBound { s with customEvidence := ev } = findingBound s := by
    rfl
  have hCap : requiredCapacity { s with customEvidence := ev } = requiredCapacity s := by
    rfl
  exact ⟨hc1, hPlan, hTrans, hFB, hCap⟩

/-- In `Off`, no custom-platform finding or check is scheduled and `findingBound` adds zero
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`). -/
theorem custom_platform_off_no_finding (s : Setup) (hOff : s.mode = .off) :
    customPlatformFindings s = [] ∧ plannedKeys s = [] := by
  simp [customPlatformFindings, plannedKeys, hOff]

/-- In any active mode, a custom platform schedules `"req~ssr-strict-rule-custom-platform~1"` on
`CheckTarget.setup` (`req~ssr-strict-rule-custom-platform~1`). -/
theorem custom_platform_planned_active (s : Setup) (active : s.mode ≠ .off)
    (custom : s.customPlatform = true) :
    (CheckTarget.setup, "req~ssr-strict-rule-custom-platform~1") ∈ plannedKeys s := by
  have hNe : (s.mode == .off) = false := beq_false_of_ne active
  simp [plannedKeys, hNe, custom]

/-- In `Report`, a custom platform lacking named contract-test evidence records
`customPlatformFinding` in `transitionFindings` and the compliance report without emitting any
strict refusal from that finding (`req~ssr-strict-rule-custom-platform~1`,
`req~ssr-strict-rules-report-state~1`, `req~ssr-strict-rules-report-no-refusal~1`,
`aou~seooc-custom-evidence-named~1`). -/
theorem custom_platform_report_records_without_refusal (s : Setup) (hRep : s.mode = .report)
    (custom : s.customPlatform = true) (missing : s.customEvidence.any nonBlank = false) :
    customPlatformFinding ∈ transitionFindings s ∧
    customPlatformFinding ∈ (reportFor s).findings ∧
    policyErrors s.mode (customPlatformFindings s) = [] := by
  have hCF : customPlatformFindings s = [customPlatformFinding] := by
    simp [customPlatformFindings, hRep, custom, missing]
  have hTrans : customPlatformFinding ∈ transitionFindings s := by
    simp [transitionFindings, hCF]
  have hAll : customPlatformFinding ∈ (reportFor s).findings := by
    simp [reportFor, allFindings, hTrans]
  have hNoRef : policyErrors s.mode (customPlatformFindings s) = [] := by
    simp [hCF, hRep, policyErrors, dispatch]
  exact ⟨hTrans, hAll, hNoRef⟩

/-- In `Enforce` and `Locked`, a custom platform lacking named contract-test evidence emits
`customPlatformFinding` and refuses setup (`req~ssr-strict-rule-custom-platform~1`,
`aou~seooc-custom-evidence-named~1`). -/
theorem custom_platform_enforce_locked_refused (s : Setup)
    (hMode : s.mode = .enforce ∨ s.mode = .locked) (custom : s.customPlatform = true)
    (missing : s.customEvidence.any nonBlank = false) :
    customPlatformFinding ∈ transitionFindings s ∧
    (.setup, .policy customPlatformFinding) ∈ setupErrors s ∧
    (prepare s).errors ≠ [] := by
  have hNotOff : (s.mode != .off) = true := by rcases hMode with h | h <;> simp [h]
  have hCF : customPlatformFindings s = [customPlatformFinding] := by
    simp [customPlatformFindings, hNotOff, custom, missing]
  have hTrans : customPlatformFinding ∈ transitionFindings s := by
    simp [transitionFindings, hCF]
  have hDisp : dispatch s.mode customPlatformFinding = some .setup := by
    rcases hMode with h | h <;> simp [dispatch, customPlatformFinding, h]
  have hPol :
      (.setup, .policy customPlatformFinding) ∈ policyErrors s.mode (transitionFindings s) :=
    List.mem_filterMap.mpr ⟨customPlatformFinding, hTrans, by simp [hDisp]⟩
  have hErr : (.setup, .policy customPlatformFinding) ∈ setupErrors s := by
    simp [setupErrors, hPol]
  have hPrep : (prepare s).errors ≠ [] := by
    have hOffFalse : s.mode ≠ .off := by rcases hMode with h | h <;> simp [h]
    unfold prepare
    simp only [hOffFalse, ite_false]
    split
    · simp
    · intro hNil
      dsimp only at hNil
      rw [hNil] at hErr
      contradiction
  exact ⟨hTrans, hErr, hPrep⟩

/-- Supplying a contract-test evidence name containing a non-whitespace character clears
`customPlatformFindings` in every mode (`req~ssr-strict-rule-custom-platform~1`,
`aou~seooc-custom-evidence-named~1`). -/
theorem custom_platform_named_evidence_clears_finding (s : Setup) (ev : String)
    (named : nonBlank ev = true) (hEv : s.customEvidence = some ev) :
    customPlatformFindings s = [] := by
  simp [customPlatformFindings, hEv, named]

/-- Exact characterization: a custom-platform finding is emitted exactly in active modes on a
custom platform whose evidence is absent, empty or whitespace-only
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`, `CL-4B`, `RT-13`). -/
theorem custom_platform_findings_iff (s : Setup) :
    customPlatformFindings s =
      if s.mode != .off && s.customPlatform && !s.customEvidence.any nonBlank then
        [customPlatformFinding] else [] := rfl

/-- Every whitespace-only evidence name, of any length (spaces, tabs, line breaks, ...), leaves
an active custom platform with the forbidden custom-platform finding, exactly as absent or empty
evidence does (`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`,
`CL-4B`, `RT-13`). -/
theorem custom_platform_whitespace_evidence_flagged (s : Setup) (ev : String)
    (ws : ∀ c ∈ ev.toList, c.isWhitespace = true) (active : s.mode ≠ .off) :
    customPlatformFindings { s with customPlatform := true, customEvidence := some ev } =
      [customPlatformFinding] := by
  have blank := whitespace_not_nonBlank ev ws
  simp [customPlatformFindings, blank, active]

/-- Whitespace-only evidence refuses setup in `Enforce` and `Locked` exactly like missing evidence
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`, `CL-4B`, `RT-13`).
-/
theorem custom_platform_whitespace_evidence_refused (s : Setup) (ev : String)
    (ws : ∀ c ∈ ev.toList, c.isWhitespace = true)
    (hMode : s.mode = .enforce ∨ s.mode = .locked) :
    (prepare { s with customPlatform := true, customEvidence := some ev }).errors ≠ [] :=
  (custom_platform_enforce_locked_refused
    { s with customPlatform := true, customEvidence := some ev }
    hMode rfl (by simp [whitespace_not_nonBlank ev ws])).2.2

/-! ## Clock-unreadability and provider-check identity & diagnosis (`W0C2-SAF-03`, `D22-04`) -/

/-- When the wall clock cannot be read (`utcNs = none`), `coreErrors` and `setupErrors` carry
`s.provider` and `s.clockReadDiagnosis` inside `Cause.clocks`
(`req~ssr-mode-entry-clock-unreadable-refused~1`, `req~ssr-mode-entry-clock-unreadable-error~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
theorem core_errors_clock_unreadable_names_provider (s : Setup) (hNone : s.utcNs = none) :
    (Subject.transport, Cause.clocks s.provider s.clockReadDiagnosis) ∈ coreErrors s ∧
    (Subject.transport, Cause.clocks s.provider s.clockReadDiagnosis) ∈ setupErrors s := by
  have hUnr : s.readable = false := by simp [Setup.readable, hNone]
  have hCore :
      (Subject.transport, Cause.clocks s.provider s.clockReadDiagnosis) ∈ coreErrors s := by
    simp [coreErrors, hUnr]
  exact ⟨hCore, by simp [setupErrors, hCore]⟩

/-- When the wall clock is readable but the time-provider setup check fails, `coreErrors` and
`setupErrors` carry `s.provider` and `s.providerCheckDiagnosis` inside `Cause.providerFailed`
(`req~ssr-mode-entry-provider-failed-refused~1`, `req~ssr-mode-entry-provider-failed-error~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
theorem core_errors_provider_failed_names_provider (s : Setup) (t : Nat)
    (hRead : s.utcNs = some t) (hBad : s.check ≠ ⟨s.provider, s.contract, true⟩) :
    (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈ coreErrors s ∧
    (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈
      setupErrors s := by
  have hOk : s.readable = true := by simp [Setup.readable, hRead]
  have hCore :
      (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈
        coreErrors s := by
    simp [coreErrors, hOk, hBad]
  exact ⟨hCore, by simp [setupErrors, hCore]⟩

/-- Distinct providers produce distinct `Cause.clocks` and `Cause.providerFailed` payloads, and
wall-clock unreadability stays distinct from provider-check failure even for the same provider
and diagnosis (`req~ssr-mode-entry-clock-unreadable-error~1`,
`req~ssr-mode-entry-provider-failed-error~1`). -/
theorem clock_provider_causes_discriminate (p₁ p₂ : Nat) (hNe : p₁ ≠ p₂)
    (d₁ d₂ : ClockDiagnosis) :
    Cause.clocks p₁ d₁ ≠ Cause.clocks p₂ d₂ ∧
    Cause.providerFailed p₁ d₁ ≠ Cause.providerFailed p₂ d₂ ∧
    Cause.clocks p₁ d₁ ≠ Cause.providerFailed p₁ d₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h; exact hNe rfl
  · intro h; cases h; exact hNe rfl
  · intro h; cases h

/-- Substituting a distinct provider `p₁ ≠ p₂` on an otherwise clean unreadable-clock setup yields
distinct `coreErrors` and distinct `setupErrors`, reversing the `Deep22.clockIdentity` witness
(`req~ssr-mode-entry-clock-unreadable-error~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
theorem clock_unreadable_provider_substitution_distinct (s : Setup) (p₁ p₂ : Nat) (hNe : p₁ ≠ p₂)
    (hNone : s.utcNs = none) (hNoLock : strictLockConflict s = false)
    (hConf : conflicts s.routes = []) (hNorm : normalized s.routes = true)
    (hPlaced : s.placed = true) (hUnbound : unboundAdapter s = none) :
    let s₁ := { s with provider := p₁, check := ⟨p₁, s.contract, true⟩ }
    let s₂ := { s with provider := p₂, check := ⟨p₂, s.contract, true⟩ }
    coreErrors s₁ = [(.transport, .clocks p₁ s.clockReadDiagnosis)] ∧
    coreErrors s₂ = [(.transport, .clocks p₂ s.clockReadDiagnosis)] ∧
    coreErrors s₁ ≠ coreErrors s₂ := by
  have hStep (p : Nat) :
      coreErrors { s with provider := p, check := ⟨p, s.contract, true⟩ } =
        [(.transport, .clocks p s.clockReadDiagnosis)] := by
    have hLockP :
        strictLockConflict { s with provider := p, check := ⟨p, s.contract, true⟩ } = false :=
      hNoLock
    have hUnbP :
        unboundAdapter { s with provider := p, check := ⟨p, s.contract, true⟩ } = none :=
      hUnbound
    unfold coreErrors strictLockErrors
    rw [hLockP, hUnbP]
    simp [Setup.readable, hConf, hNorm, hNone, hPlaced]
  have h1 := hStep p₁
  have h2 := hStep p₂
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro hEq
  cases hEq
  exact hNe rfl

/-- Both sealed clock-diagnosis alternatives (`.nonSetter` and `.providerSetter`) are preserved
distinctly in `Cause.clocks` and mapped to distinct `InitDiagnosis` values by `initDiagnosis`
(`req~ssr-mode-init-failure-names-setter~1`). -/
theorem clock_diagnosis_alternatives_distinct (p : Nat) :
    Cause.clocks p .nonSetter ≠ Cause.clocks p .providerSetter ∧
    initDiagnosis .transport (.clocks p .nonSetter) = .nonSetter .clockUnreadable ∧
    initDiagnosis .transport (.clocks p .providerSetter) = .setter .clockProvider ∧
    initDiagnosis .transport (.providerFailed p .providerSetter) = .setter .clockProvider ∧
    initDiagnosis .transport (.providerFailed p .nonSetter) = .nonSetter .providerUnavailable := by
  refine ⟨(by intro h; cases h), rfl, rfl, rfl, rfl⟩

/-! ## Named `QoS` capability mismatch propagation (`W0C2-SAF-02`, `Opus F-01`, `Opus F-03`) -/

/-- A `Cause.qosMismatch` refusal through `advance` preserves the route identifier, the exact
differing `QoSSetting` list, the typed `.qosSettings` setter diagnosis, and completed
refusal-path dispositions (`req~ssr-mode-entry-route-refused~1`,
`req~ssr-mode-entry-refusal-names-route~1`, `req~ssr-mode-entry-refusal-names-setting~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
theorem advance_qos_mismatch_named (n id : Nat) (s : Setup) (settings : List QoSSetting)
    (rest : List (Subject × Cause))
    (fail : (prepare s).errors = (.route id, .qosMismatch settings) :: rest) :
    advance (.init n) (.enter n s) =
      (.init (n + 1), some ⟨.route id, .qosMismatch settings, none,
        .setter (.qosSettings settings), (prepare s).dispositions⟩) := by
  simp [advance, advanceError, initDiagnosis, fail]

/-! ## Strict-lock report, image-lock and group seams (`W0C-SAF-02` hardening, `CL-4A`, `RT-12`) -/

/-- A status lookup always reports the item it was asked about. -/
theorem statusAt_sid (repository : String) (statuses : List ItemStatus) (sid : String) :
    (statusAt repository statuses sid).sid = sid := by
  unfold statusAt
  dsimp only
  split
  · next row h =>
    have mem : row ∈ [row] := List.mem_cons_self
    rw [← h] at mem
    have := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.2
  · rfl

/-- The reported row reports the item it was asked about. -/
theorem statusAtReported_sid (repository : String) (statuses : List ItemStatus) (sid : String) :
    (statusAtReported repository statuses sid).sid = sid :=
  statusAt_sid repository statuses sid

/-- On a strict-build lock conflict, the computed report records the strict-lock finding and its
SID, every recorded check is failed (none claims a pass for a check that never ran), no route
build executes in the report or in `prepare`, and the refusal is named
(`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-report-ran-check-findings~1`,
`req~ssr-strict-report-skipped-checks~1`, `CL-4A`). -/
theorem strict_lock_report_blocked (s : Setup) (conflict : strictLockConflict s = true) :
    strictLockFinding ∈ (reportFor s).findings ∧
    "req~ssr-strict-lock-deployment-data-refused~1" ∈ (reportFor s).items.map ItemStatus.sid ∧
    (∀ c ∈ (reportFor s).checks, c.outcome = .failed) ∧
    (reportFor s).builds = [] ∧ (prepare s).builds = [] ∧
    (Subject.setup, Cause.policy strictLockFinding) ∈ (reportFor s).refusals ∧
    (prepare s).errors ≠ [] := by
  have hLock : strictLockFinding ∈ allFindings s :=
    List.mem_append_right _ (by simp [strictLockFindings, conflict])
  have hBuilds := buildsFor_locked s conflict
  refine ⟨hLock, ?_, ?_, hBuilds, ?_, setupErrors_lock s conflict, prepare_lock_refused s conflict⟩
  · have key : (findingKey s strictLockFinding).2 =
        "req~ssr-strict-lock-deployment-data-refused~1" := by
      simp [findingKey, readyFor, strictLockFinding, membershipRule]
    have inner : "req~ssr-strict-lock-deployment-data-refused~1" ∈
        ((checkKeys s ++ skippedKeys s).map Prod.snd ++ checklist s ++
          (allFindings s).flatMap (fun f => (findingKey s f).2 :: f.requirements)).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨strictLockFinding, hLock, by rw [key]; exact List.mem_cons_self⟩))
    simp only [reportFor, itemRows, List.map_map]
    exact List.mem_map.mpr ⟨_, inner, statusAtReported_sid _ _ _⟩
  · intro c hc
    obtain ⟨key, mem, rfl⟩ := List.mem_map.mp hc
    have noRun : checkKeys s = [] := by simp [checkKeys, conflict]
    simp only [recordedKeys, noRun, List.nil_append] at mem
    obtain ⟨f, seen, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    have emitted : f ∈ (allFindings s).filter fun x => checkEmitted s x (findingKey s f) :=
      List.mem_filter.mpr ⟨seen, by simp [checkEmitted]⟩
    have ne : ((allFindings s).filter fun x => checkEmitted s x (findingKey s f)) ≠ [] :=
      List.ne_nil_of_mem emitted
    simp [checkRow, ne]
  · unfold prepare
    split
    · simp
    · split
      · rfl
      · exact hBuilds

/-- The setup helper never weakens an existing strict-build lock (`req~ssr-strict-lock~1`,
`RT-12`). -/
theorem withSelection_locked {locked : Bool} (s : Setup) (sel : Selection locked) :
    (s.withSelection sel).locked = (s.locked || locked) := rfl

/-- Re-selecting `Off`, `Report` or `Enforce` on an already locked setup keeps the lock and is
refused by the strict-build lock in every entry point: `prepare` refuses, and `advance` never
enters (`req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`, `RT-12`). -/
theorem withSelection_downgrade_refused (s : Setup) (locked : s.locked = true)
    (sel : Selection false) (n : Nat) :
    (s.withSelection sel).locked = true ∧ strictLockConflict (s.withSelection sel) = true ∧
    (prepare (s.withSelection sel)).errors ≠ [] ∧
    (advance (.init n) (.enter n (s.withSelection sel))).1 = .init (n + 1) := by
  have hc : strictLockConflict (s.withSelection sel) = true := by
    cases sel <;> simp [strictLockConflict, Setup.withSelection, locked, Selection.mode, selectMode]
  have hne := prepare_lock_refused _ hc
  refine ⟨by simp [Setup.withSelection, locked], hc, hne, ?_⟩
  cases h : (prepare (s.withSelection sel)).errors with
  | nil => exact absurd h hne
  | cons e rest => simp [advance, h]

/-- A selection available in an image never conflicts with that image's lock. -/
theorem selection_no_conflict {b : Bool} (s : Setup) (sel : Selection b) :
    strictLockConflict { s with locked := b, mode := sel.mode } = false := by
  cases sel <;> simp [strictLockConflict, Selection.mode, selectMode]

/-- A setup bound to an image carries exactly that image's immutable lock and a state available in
it, so it never has a strict-lock conflict (`req~ssr-strict-lock~1`, `RT-12`). -/
theorem forImage_bound (s : Setup) (i : Image) (sel : Selection i.locked) :
    (s.forImage i sel).locked = i.locked ∧ strictLockConflict (s.forImage i sel) = false :=
  ⟨rfl, selection_no_conflict s sel⟩

/-- Mixed-lock groups are refused before any member is attempted (`CL-4A`). -/
theorem enterGroupLocked_mixed_refused (g : GroupCall) (mixed : g.lockUniform = false) :
    enterGroupLocked g = ⟨[], false, some .capability, none⟩ := by
  simp [enterGroupLocked, mixed]

/-- Uniform groups with any member's strict-lock conflict are refused before any member is
attempted, naming the strict-lock finding (`req~ssr-strict-lock-deployment-data-refused~1`,
`CL-4A`). -/
theorem enterGroupLocked_conflict_refused (g : GroupCall) (uniform : g.lockUniform = true)
    (conflict : g.lockConflict = true) :
    enterGroupLocked g = ⟨[], false, some (.policy strictLockFinding), none⟩ := by
  simp [enterGroupLocked, uniform, conflict]

/-- Without a lock issue the wrapper is exactly the governed `enterGroup`. -/
theorem enterGroupLocked_eq (g : GroupCall) (uniform : g.lockUniform = true)
    (free : g.lockConflict = false) : enterGroupLocked g = enterGroup g := by
  simp [enterGroupLocked, uniform, free]

/-- No member of a lock-mixed or lock-conflicting group reaches `.running` or `.safeStop`: the
wrapper returns no outcome at all (`CL-4A`). -/
theorem enterGroupLocked_no_partial_running (g : GroupCall)
    (issue : g.lockUniform = false ∨ g.lockConflict = true) :
    (enterGroupLocked g).outcomes = [] := by
  rcases issue with h | h
  · simp [enterGroupLocked_mixed_refused g h]
  · cases hu : g.lockUniform
    · simp [enterGroupLocked_mixed_refused g hu]
    · simp [enterGroupLocked_conflict_refused g hu h]

/-- The four preflight causes of the wrapped group entry are pairwise distinct: no preflight tag
is discarded or conflated (`CL-4A`, `CL-4C`). -/
theorem group_preflight_causes_distinct :
    [Cause.storage, Cause.duplicateKey, Cause.capability,
      Cause.policy strictLockFinding].Nodup := by
  decide

/-- A fresh attempted member's group outcome carries exactly its individual `prepare` errors. -/
theorem attemptMember_errors (m : GroupMember) (fresh : m.token = m.next) :
    (attemptMember m).errors = (prepare m.setup).errors := by
  simp [attemptMember, fresh]

/-- A stale handle starts no check and transfers nothing: no disposition. -/
theorem memberDispositions_stale (m : GroupMember) (stale : m.token ≠ m.next) :
    memberDispositions m = [] := by
  simp [memberDispositions, stale]

/-- A refused fresh member carries every lawful owned disposition of its setup, exactly as its
individual `prepare` executed them (`req~ssr-init-one-disposition~2`, `CL-4C`). -/
theorem memberDispositions_refused (m : GroupMember) (fresh : m.token = m.next)
    (refused : (attemptMember m).errors ≠ []) :
    memberDispositions m = disposeOwned m.setup.ownedResources ∧
    (unaccountedOwned m.setup.ownedResources (memberDispositions m) = [] ↔
      inventoryValid m.setup.ownedResources = true) := by
  rw [attemptMember_errors m fresh] at refused
  have h := (prepare_refusal_dispositions m.setup).1 refused
  simp only [memberDispositions, fresh, ne_eq, not_true_eq_false, ite_false]
  exact h

/-- An admitted member executes no disposition. -/
theorem memberDispositions_admitted (m : GroupMember) (ok : (attemptMember m).errors = []) :
    memberDispositions m = [] := by
  by_cases fresh : m.token = m.next
  · rw [attemptMember_errors m fresh] at ok
    simp [memberDispositions, fresh, (prepare_refusal_dispositions m.setup).2 ok]
  · exact memberDispositions_stale m fresh

/-- Member dispositions are at most once per identity, unconditionally
(`req~ssr-init-destroyed-at-most-once~2`). -/
theorem memberDispositions_at_most_once (m : GroupMember) (id : Nat) :
    dispositionCount id (memberDispositions m) ≤ 1 := by
  unfold memberDispositions
  split
  · simp [dispositionCount]
  · exact prepare_dispositions_at_most_once _ id

/-- Every ledger entry belongs to an attempted outcome of a listed member and carries exactly that
member's dispositions (`req~ssr-init-one-disposition~2`, `CL-4C`). -/
theorem groupDispositions_sound (g : GroupCall) (r : GroupResult)
    (e : Nat × List DispositionRecord) (he : e ∈ groupDispositions g r) :
    ∃ o ∈ r.outcomes, o.attempted = true ∧ o.id = e.1 ∧
      ∃ m ∈ g.members, m.id = o.id ∧ e.2 = memberDispositions m := by
  obtain ⟨o, ho, hsome⟩ := List.mem_filterMap.mp he
  split at hsome
  · rename_i att
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hsome
    have hmem := List.mem_of_find?_eq_some hm
    have hid := List.find?_some hm
    simp only [beq_iff_eq] at hid
    exact ⟨o, ho, att, rfl, m, hmem, hid, rfl⟩
  · contradiction

/-! ## Disposition and refusal tag pinning (`CL-4C`, zero tag discard) -/

/-- Every stated disposition constructor survives the refusal path verbatim for a lawful owned
singleton: `returned`, `destroyed` and startup-storage `retained` are each executed as stated,
once, synchronously (`req~ssr-init-one-disposition~2`, `req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_tag_preserved (id : Nat) (k : FailureDisposition) (startup : Bool)
    (lawful : k ≠ .retained ∨ startup = true) :
    disposeOwned [⟨id, k, true, startup⟩] = [⟨id, k, true, false, false⟩] := by
  cases k <;> cases startup <;>
    simp_all [disposeOwned, disposalInventory, firstById, SetupResource.disposable,
      SetupResource.lawfulDisposition]

/-- The only unlawful constructor, non-startup `retained`, is never executed under any tag and is
reported unaccounted (`req~ssr-init-retain-startup-only~1`). -/
theorem dispose_owned_unlawful_tag_blocked (id : Nat) :
    disposeOwned [⟨id, .retained, true, false⟩] = [] ∧
    unaccountedOwned [⟨id, .retained, true, false⟩] [] = [⟨id, .retained, true, false⟩] := by
  simp [disposeOwned, disposalInventory, firstById, SetupResource.disposable,
    SetupResource.lawfulDisposition, unaccountedOwned, dispositionCount]

/-- Strict-lock and custom-platform refusals keep their exact finding tags, distinct from each
other and from the capacity refusal (`CL-4A`, `CL-4B`). -/
theorem lock_custom_tags_distinct :
    [Cause.policy strictLockFinding, Cause.policy customPlatformFinding, Cause.storage].Nodup := by
  decide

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
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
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
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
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
  { scope := .route 12, guarantee := .release, kind := some .routeScoped, message := some 77,
    required := true,
    state := .established, configuration := some (.part 99 0), evidence := some (.part 99 0) }
#guard gaps (guarded [bare]) =
  [(.route 12, .guarantee (.route 12) .release .missingField)]
#guard gaps (guarded [{ release with
    configuration := some (.part 99 0), evidence := some (.part 99 0) }]) =
  [(.route 12, .guarantee (.route 12) .release (.component (.part 99 0)))]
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
  evidence).filterMap (fun f => if f.rule = "req~ssr-qos-neither-asil-reported~2"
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
#guard advance (.running [route]) (.enter 0 setup) =
  (.running [route], some ⟨.transport, .runtime, none, .nonSetter .invalidPhase, []⟩)
#guard advance (.running [route]) .stop = (.safeStop [route], none)
#guard (advance (.safeStop [route]) (.enter 0 setup)).1 = .safeStop [route]
-- `req~ssr-qos-consistent-declarations~2`,
-- `req~ssr-qos-consistent-overflow~2`, `req~ssr-qos-consistent-history~2`
-- Omitted settings resolve to the documented default first.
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
  { release with scope := .helper 41, kind := some .helperLocal, required := true }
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
                      evidence := { evidence with asil := false, level := none } }

-- S03: part-only assured route, conflicting authority permutations, identical repeats.
/-- Part-only assured route (cites no composition package). -/
private def partOnlyRoute : Route :=
  { route with
    sources := [.part 8 3],
    timingSupport := { route.timingSupport with configuration := .given (.part 8 3) },
    assuranceSupport := { record := .given (.part 8 3, .established) } }
#guard (packageTriggers partOnlyRoute evidence).map Trigger.rule =
  ["req~ssr-strict-rule-package-unoffered~1"]
#guard modes.all fun m => !enters { setup with mode := m, routes := [partOnlyRoute] }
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
    { release with scope := .helper 41, kind := some .helperLocal, contexts := some declCtxs }
  { setup with
    helperScopes := [41], helperContexts := [(41, actualCtxs)], guarantees := [hDecl],
    helperParts := [(41, parts)], helperPackages := [(41, .package 7 2)],
    reachability := [⟨.helper 41, .release, 77, [1], [1, 2]⟩],
    operations := setup.operations.map (fun w => { w with scope := .helper 41 }),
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

/-! ## Group preflight and complete reports -/

private def groupCall (mode : Mode) (partialRun : Bool) : GroupCall :=
  let a := { setup with mode }
  let b := if partialRun then { a with utcNs := none } else a
  ⟨mode, [⟨1, 0, 0, a⟩, ⟨2, 1, 1, b⟩, ⟨3, 2, 2, a⟩], [4, 5], 4096, setup.repository, []⟩

#guard
  let g := groupCall .locked true
  let c := requiredGroupCapacity g
  let out := enterGroup { g with capacity := c }
  enterGroup { g with capacity := c - 1 } == ⟨[], false, some .storage, none⟩ &&
  !out.success && out.outcomes.map GroupOutcome.phase == [.running [route], .init 2, .init 2] &&
  out.outcomes.map GroupOutcome.attempted == [true, true, false] &&
  out.outcomes.map GroupOutcome.errors == [[], [(.transport, .clocks 4 .nonSetter)], []] &&
  out.report.any fun r => groupRows r ≤ c && r.finalCheck == .failed &&
    r.findings.map Prod.fst == [2, 3, 4, 5] && r.refusals.map Prod.fst == [2, 3, 4, 5]
#guard
  let c := requiredCapacity setup
  let g : GroupCall := ⟨.locked, [⟨c + 2, 0, 0, setup⟩], List.range (c + 1),
    c, setup.repository, []⟩
  (enterGroup g).preflight == some .storage
#guard
  let g := groupCall .report false
  let out := enterGroup g
  out.success && out.report.any fun r =>
    r.findings.map Prod.fst == [4, 5] && r.refusals.isEmpty && r.finalCheck == .failed
#guard !(enterGroup (groupCall .enforce false)).success
#guard (enterGroup { groupCall .locked false with omitted := [] }).report.any fun r =>
  r.finalCheck == .passed && r.findings.isEmpty
#guard
  let out := enterGroup { groupCall .off false with capacity := 0 }
  out.success && out.report.isNone && out.outcomes.all (·.stored.isNone)
#guard (prepare { setup with mode := .off, capacity := 0 }).builds.length == 1
#guard
  let s := { setup with utcNs := none }
  let out := prepare { s with capacity := requiredCapacity s }
  out.errors == [(.transport, .clocks 4 .nonSetter)] && out.stored == some (reportFor s)

private def cleanKey : CheckKey := (.route 12, "req~ssr-strict-rule-ending-path~2")
#guard (reportFor setup).checks.contains ⟨cleanKey, .passed, []⟩
#guard (reportFor { setup with evidence.graph := none }).skipped == [.graphMembership]
#guard (reportFor { setup with evidence.members := none }).skipped == [.buildEnumeration]
#guard (reportFor { setup with evidence := { evidence with asil := false } }).duties.contains
  "req~ssr-strict-report-duties-overflow-checks~1"

example : ¬ ReportObligation setup { reportFor setup with
    checks := (reportFor setup).checks.filter fun c => c.key != cleanKey } := by
  apply erased_check_fails _ _ cleanKey (by decide)
  simp

example : ¬ ReportObligation setup { reportFor setup with
    duties := ["req~ssr-strict-report-duties-stack-sizing~1"] } := by
  intro h
  have bad := congrArg Report.duties (report_obligation_unique _ _ h)
  exact absurd bad (by decide)

/-! ## Declared graph, ownership and mandatory support -/

private def noEnding : Route := { route with endingSources := ⟨some none, none⟩ }
#guard modes.all fun m =>
  let s := { setup with routes := [noEnding], mode := m }
  !enters s && (buildsFor s).any (·.error == some (.endingPath 12 noEnding.key)) &&
    (reportFor s).endingPaths == [(12, .absent .undeclared)]
#guard [ExecContext.nativeWork, .nativeCaused, .nativeShared].all fun ctx =>
  (buildRoute .locked { route with endingContext := some (1, ctx) } evidence).error.isSome
#guard
  (buildRoute .locked { route with endingContext := some (2, .eligible) } evidence).error.isSome
#guard
  let r := { noEnding with endingSources := ⟨none, some (some (.declared 1))⟩ }
  r.endingPath == .given (.declared 1) && !r.hasIndependentEnding &&
    (buildRoute .enforce r evidence).error.isSome
#guard
  let r := { noEnding with ownedValues := false }
  r.endingPath == .given .inapplicable && (buildRoute .locked r evidence).error.isNone
#guard
  let r := { noEnding with endingSources := ⟨some (some .inapplicable), none⟩ }
  r.endingPath == .absent .undeclared && (buildRoute .locked r evidence).error.isSome
#guard
  let r := { route with assurance := none, finite := none, sources := [.part 8 3] }
  let e : Evidence := { graph := some [], declared := [.part 8 3] }
  (buildRoute .enforce r e).error.isSome &&
    (buildRoute .enforce { r with sources := [] } e).error.isNone &&
    (sourceTriggers { r with sources := [.package 7 2] } e).isEmpty

private def timingOnly : Route := { route with assurance := none, assessed := none }
private def noCompat : Evidence := { evidence with compatRecords := [] }
#guard modes.all fun m =>
  (buildRoute m timingOnly noCompat).error == some (.unestablished .timing .unsupported)
#guard (buildRoute .report timingOnly noCompat).findings.map Finding.rule ==
  ["req~ssr-strict-rule-package-compat-missing~1"]
#guard modes.all fun m =>
  (buildRoute m { route with finite := none } { evidence with packages := [] }).error.isSome
#guard modes.all fun m =>
  (buildRoute m route { evidence with certificates := [] }).error.isSome &&
    (buildRoute m { route with finite := some (.response 183) } evidence).error.isSome &&
    (buildRoute m route { evidence with members := some [.package 7 2] }).error.isSome
#guard
  let bad := { route with requested.depth := 0 }
  (bad.timingSupport.missing bad .timing evidence).isNone &&
    (bad.assuranceSupport.missing bad .assurance evidence).isNone &&
    modes.all fun m => (buildRoute m bad evidence).error == some .depth

/-! ## Scope inventory, helper dependencies and exact transitive evidence -/

private def helperSetup : Setup :=
  let helperUse := helper (.part 8 3) true
  let kinds := [ResourceGuarantee.cleanup, .recover]
  let deps := kinds.map fun g => (Source.package 7 2, 8, g)
  { setup with
    routes := [{ route with uses := [helperUse] }]
    helperScopes := [8], helperContexts := [(8, [6])], helperParts := [(8, parts)]
    helperPackages := [(8, .package 7 2)]
    contractDependencies := deps, packageDependencies := deps
    guarantees := kinds.map fun g =>
      { release with
        required := false, scope := .helper 8, kind := some .helperLocal
        guarantee := g }
    reachability := kinds.map fun g => ⟨.helper 8, g, 77, [1], [1, 2]⟩
    operations := kinds.flatMap fun g =>
      setup.operations.map fun w => { w with scope := .helper 8, guarantee := g } }

#guard modes.all fun m => enters { helperSetup with mode := m }
#guard (reportFor helperSetup).guarantees.length == 8
#guard [ResourceGuarantee.cleanup, .recover].all fun g =>
  let s := { helperSetup with operations := helperSetup.operations.filter fun w =>
    w.guarantee != g || w.operation != 2 }
  requiredFor s (.helper 8) g && !(requiredFor s (.route 12) g) &&
    gaps s == [(.setup, .guarantee (.helper 8) g (.operation 2))] &&
    modes.all fun m => !enters { s with mode := m }
#guard
  let s := { helperSetup with contractDependencies := [] }
  gapFor s (.helper 8) .recover == some .contract &&
    modes.all fun m => !enters { s with mode := m }
#guard
  let s := { helperSetup with packageDependencies := [] }
  gapFor s (.helper 8) .cleanup == some (.dependency 12) &&
    gapFor { s with routeDependencies := [(12, 8, .cleanup)] } (.helper 8) .cleanup ==
      some .package
#guard
  let a := { helper (.part 8 3) true with kind := .adapter }
  let s := { helperSetup with routes := [{ route with uses := [a] }], guarantees := [] }
  modes.all fun m => !enters { s with mode := m } &&
    (guaranteeRow s (.helper 8) .recover).required && (guaranteeRow s (.helper 8) .cleanup).required
#guard modes.all fun m =>
  let s := { helperSetup with mode := m, helperParts := [(8, [.package 7 2])] }
  !(installedIn s (.helper 8) (.part 8 3)) && !enters s
#guard modes.all fun m =>
  let s := { guarded [release] with mode := m, evidence.members := some [.package 7 2] }
  !(releaseRow s).established && !enters s &&
    gapFor s (.route 12) .release == some (.component (.part 8 3))
#guard !establishedIn setup { release with message := some 78 }
#guard !establishedIn setup { release with covered := some [99], closure := some [81, 82] }
#guard !establishedIn { setup with
  operations := setup.operations.map fun w => { w with releaser := .extension "other" } } release
#guard !establishedIn { setup with operations := setup.operations.take 1 } release
#guard
  let absent := { release with kind := none }
  let s := guarded [absent]
  let fields := (releaseRow s).fields
  fields.kind == .missing && fields.covered == .verbatim [1] &&
    fields.closure == .verbatim [1, 2] && !establishedIn s absent &&
    gapFor s (.route 12) .release == some .missingField &&
    (releaseRow (guarded [release, absent])).fields.kind == .ambiguous &&
    (releaseRow (guarded [absent, release])).fields.kind == .ambiguous

#guard
  let d := { release with kind := none, covered := none }
  let row := releaseRow (guarded [d])
  !row.established && row.fields.kind == .missing && row.fields.covered == .missing &&
    row.fields.closure == .verbatim [1, 2]

/-! ## Shared duration, detector and transport-level regressions -/

private def scalePeer : Route :=
  let q := { qos with timing := some { timing with clock.nsPerTick := 2 } }
  { route with requested := q, offered := q, key := 20, budget := none }
#guard
  let a := { route with budget := some 1084 }
  [[a, scalePeer], [scalePeer, a]].all fun rs =>
    let s := { setup with routes := rs }
    (buildsFor s).all (·.error.isSome) && (setupErrors s).length == 1 &&
      (allFindings s).map (fun f => (f.budget, f.endpoints.map EndpointBound.key)) ==
        [(some 1084, [20])] &&
      (allFindings { s with mode := .report }).map Finding.rule ==
        ["req~ssr-detection-bound-reported~2"] && enters { s with mode := .report }
#guard [Mode.report, .enforce, .locked].all fun m =>
  let r := reportFor { setup with mode := m, routes := [route, scalePeer] }
  r.findings.length == 1 && r.findings.all fun f =>
    f.rule == budgetRule m && f.requirements.all (fun sid => r.items.any (·.sid == sid)) &&
      r.checks.any (fun row => row.outcome == .failed && row.findings.contains f)
#guard routeBudget [{ route with budget := some 1200 }, { scalePeer with budget := some 700 }]
  12 == some 1200
#guard (buildRoute .locked { scalePeer with budget := some 1084 } evidence).error.isNone
#guard (buildRoute .locked { scalePeer with budget := some 1083 } evidence).error.isSome
#guard
  let a := { neitherEndpoint with key := 20, requested.depth := 0 }
  [[a, neitherEndpoint], [neitherEndpoint, a]].all fun rs =>
    let s := { setup with routes := rs }
    (allFindings s).map Finding.keys == [[20, 22]] &&
      (setupErrors s).contains (.route 12, .depth) &&
      (setupErrors s).any fun e => match e.2 with
        | .policy f => f.keys == [20, 22]
        | _ => false
#guard
  let s := { setup with routes := [neitherEndpoint, { route with detector := true }] }
  (allFindings s).isEmpty && detectorRefusals s.routes == [(.route 12, .detectorDeadline [] [22])]
#guard
  let s := { setup with routes := [neitherEndpoint], evidence.level := none }
  enters s && (allFindings s).map Finding.rule == ["req~ssr-strict-report-warnings~1"]
#guard !enters { setup with routes := [neitherEndpoint], evidence.asil := false }

/-! ## Admitted scope, classification, clock and revision-specific status -/

#guard
  let bad := { route with assuranceSupport.record := .given (.package 7 2, .failed) }
  let rep := reportFor { setup with routes := [bad] }
  rep.scopes.map ScopeRow.assessed == [some .asilB] && rep.scopes.all ScopeRow.unassessed
#guard (reportFor { setup with placed := false }).scopes.all ScopeRow.unassessed
#guard !(reportFor setup).scopes.any ScopeRow.unassessed && (reportFor setup).processUnassessed
#guard !(reportFor { setup with evidence.processCertificates := evidence.certificates
  }).processUnassessed
#guard
  let rep := reportFor { setup with evidence.packages := [] }
  rep.packages.isEmpty && rep.classes == [⟨.route 12, some (7, 2), none, .gap⟩]
#guard (reportFor setup).classes == [⟨.route 12, some (7, 2), some (7, 2), .supported⟩]
#guard (reportFor (packaged [{ pkgSupported with authority := some (.extension "c") }]
  [{ compat with releaser := .extension "c" }])).classes.map Combination.authority ==
    [.extension "c"]
#guard
  let warn := fun t => (allFindings { setup with utcNs := t, releaseDay := 1 }).map Finding.rule
  warn none == [] && warn (some 86399999999999) == ["req~ssr-strict-report-warning-early-clock~2"]
    && warn (some 86400000000000) == [] && warn (some 86400000000001) == []
#guard
  let sid := "req~ssr-strict-report-warning-no-restart-path~1"
  let s := { setup with
    repository := "R2", evidence.restartMissing := true, adopted := [sid]
    statuses := [⟨"R1", sid, 1, some "Adopted"⟩] }
  statusAt "R2" [⟨"R2", sid, 2, some "Adopted"⟩] sid == ⟨"R2", sid, 1, some "Draft"⟩ &&
  (reportFor s).items.contains ⟨"R2", sid, 1, some "Draft"⟩ &&
    (reportFor { s with repository := "R1", adopted := [] }).items.contains
      ⟨"R1", sid, 1, some "Adopted"⟩

/-! ## Regressions for setup-wide decisions and complete finalization -/

#guard
  let a := { helper (.part 8 3) true with kind := .adapter }
  let s := { helperSetup with
    routes := [{ noEnding with ownedValues := false }], evidence.uses := [a] }
  !enters s && (reportFor s).endingPaths == [(12, .absent .undeclared)] &&
    (reportFor s).dependencies.all (!·.admitted) &&
    (reportFor s).guarantees.all (!·.admitted) &&
    (guaranteeRow s (.helper 8) .recover).established
#guard
  let s := { helperSetup with routeDependencies := [(12, 8, .release)] }
  requiredFor s (.helper 8) .release && !(requiredFor s (.route 12) .release) &&
    (reportFor s).dependencies.length == 3 && modes.all fun m => !enters { s with mode := m }
#guard
  let s := { withHelper [6] [6] [6] with helperPackages := [(41, .package 7 99)] }
  modes.all fun m => !enters { s with mode := m }
#guard
  let s := guarded [{ release with covered := some [] }]
  (releaseRow s).fields.covered == .verbatim [] &&
    (reportFor s).findings.any fun f => f.resource == some (.route 12, .release) &&
      f.rule == "req~ssr-strict-rule-policy-conflict~2"
#guard
  let s := { setup with
    evidence.graph := some [.part 8 3], evidence.members := some (.part 9 1 :: parts) }
  !enters s && enters { s with evidence.outside := [.part 9 1] }
#guard
  let rep := reportFor { setup with evidence.graph := none }
  rep.unrun.contains (.setup, membershipRule) &&
    !(rep.checks.any (·.key.2 == membershipRule)) && rep.observation == observationLimits
#guard
  let s := { helperSetup with
    routes := [], evidence.packages := [], evidence.uses := [helper (.part 8 3) true] }
  (reportFor s).classes == [⟨.helper 8, some (7, 2), none, .gap⟩] &&
    (allFindings s).any (·.rule == "req~ssr-strict-rule-package-unoffered~1")
#guard
  let adopted : ItemStatus := ⟨"R", survivorFinding.rule, 3, some "Adopted"⟩
  let g : GroupCall := ⟨.locked, [], [42], 0, "R", [adopted]⟩
  let c := requiredGroupCapacity g
  (enterGroup { g with capacity := c - 1 }).preflight == some .storage &&
    (enterGroup { g with capacity := c }).report.any fun rep =>
      rep.duties == basicDuties && rep.items.contains adopted && groupRows rep == c
#guard (buildRoute .locked neitherEndpoint evidence []).error.isSome
#guard (buildRoute .locked (slow 19) evidence []).error.isSome

/-! ### `R2-SAF-03` (`Q191`) and `R2-SAF-06` (`Cov-4:A05`, `Cov-4:A06`) regressions -/

/-- Route 12 requesting both an unestablished recovery claim and an unestablished throughput
claim (`Q191`). -/
private def dualClaimRoute : Route :=
  { route with recovery := some 10, throughput := some 4 }

/-- Route 12 requesting only an unestablished recovery claim. -/
private def recoveryOnlyRoute : Route := { route with recovery := some 10 }

/-- Route 12 requesting only an unestablished throughput claim. -/
private def throughputOnlyRoute : Route := { route with throughput := some 4 }

/-- Route 12 with zero depth plus both recovery and throughput claims. -/
private def depthAndDualRoute : Route :=
  { dualClaimRoute with requested.depth := 0, offered.depth := 0 }

/-- Report-mode setup with both unestablished claims on route 12 (`Q191`). -/
private def dualClaimSetup : Setup := { setup with mode := .report, routes := [dualClaimRoute] }

-- R2-SAF-03: both claims named, first cause preserved for control flow, fits requiredCapacity.
#guard (buildRoute .report dualClaimRoute evidence).error = some (.recovery 10)
#guard buildErrors dualClaimSetup = [(.route 12, .recovery 10), (.route 12, .throughput 4)]
#guard modes.all fun m =>
  let s := { dualClaimSetup with mode := m }
  (prepare s).errors == [(.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    (advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .recovery 10, none, .setter .claimSupport, []⟩))
#guard (prepare dualClaimSetup).stored.any fun r =>
  r.refusals == [(.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    r.claims.contains ⟨12, 19, .recovery 10, route.recoverySupport, false⟩ &&
    r.claims.contains ⟨12, 19, .throughput 4, route.throughputSupport, false⟩ &&
    rows r ≤ requiredCapacity dualClaimSetup
#guard
  let c := requiredCapacity dualClaimSetup
  prepare { dualClaimSetup with capacity := c - 1 } ==
      ⟨[], [(.setup, .storage)], none, none, []⟩ &&
    (prepare { dualClaimSetup with capacity := c }).stored.isSome
-- Single recovery claim alone, single throughput claim alone, and neither (control).
#guard buildErrors { setup with mode := .report, routes := [recoveryOnlyRoute] } =
  [(.route 12, .recovery 10)]
#guard buildErrors { setup with mode := .report, routes := [throughputOnlyRoute] } =
  [(.route 12, .throughput 4)]
#guard buildErrors { setup with mode := .report } = []
#guard enters { setup with mode := .report }
-- Earlier ordinary failure (.depth) does not mask either named claim refusal and still fits C.
#guard
  let s := { setup with mode := .report, routes := [depthAndDualRoute] }
  buildErrors s == [(.route 12, .depth), (.route 12, .recovery 10), (.route 12, .throughput 4)] &&
    rows (reportFor s) ≤ requiredCapacity s

-- R2-SAF-06 (Cov-4:A05): route 12 zero depth preserves route + setter; provider check failure
-- preserves distinct provider IDs + setter; unreadable clock preserves provider + non-setter.
/-- Route 12 with zero depth. -/
private def zeroDepthRoute : Route := { route with requested.depth := 0, offered.depth := 0 }
#guard advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) =
  (.init 1, some ⟨.route 12, .depth, none, .setter .queueDepth, []⟩)
#guard
  let p4 :=
    advance (.init 0) (.enter 0 { setup with check := { setup.check with passed := false } })
  let p17 := advance (.init 0) (.enter 0 { setup with provider := 17 })
  p4 == (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
      .setter .clockProvider, []⟩) &&
    p17 == (.init 1, some ⟨.transport, .providerFailed 17 .providerSetter, some 17,
      .setter .clockProvider, []⟩) &&
    p4 != p17
#guard advance (.init 0) (.enter 0 { setup with utcNs := none }) =
  (.init 1, some ⟨.transport, .clocks 4 .nonSetter, some 4, .nonSetter .clockUnreadable, []⟩)

-- R2-SAF-06 (Cov-4:A06): C-1 report shortage vs post-preflight placement failure vs Off bypass.
#guard
  let unplaced := { setup with placed := false }
  let c := requiredCapacity unplaced
  let aShort := advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 })
  let aPlace := advance (.init 0) (.enter 0 { unplaced with capacity := c })
  let aOff := advance (.init 0) (.enter 0 { unplaced with mode := .off, capacity := 0 })
  aShort == (.init 1, some ⟨.setup, .storage, none, .setter .reportCapacity, []⟩) &&
    aPlace == (.init 1, some ⟨.transport, .storage, none, .nonSetter .placementFailed, []⟩) &&
    aOff == (.init 1, some ⟨.transport, .storage, none, .nonSetter .placementFailed, []⟩) &&
    aShort != aPlace &&
    (prepare { unplaced with capacity := c - 1 }).builds.isEmpty &&
    (prepare { unplaced with capacity := c - 1 }).stored.isNone &&
    (prepare { unplaced with capacity := c }).stored.isSome &&
    (prepare { unplaced with mode := .off, capacity := 0 }).report.isNone

/-- Concrete witness theorem: `Q191` dual-claim refusal names both claims while keeping recovery
as the primary control cause, and `Cov-4:A05`/`A06` diagnostics distinguish route 12 depth,
provider identity, report-capacity shortage, and physical placement failure. -/
theorem saf03_and_saf06_witnesses :
    let unplaced := { setup with placed := false }
    let c := requiredCapacity unplaced
    buildErrors dualClaimSetup = [(.route 12, .recovery 10), (.route 12, .throughput 4)] ∧
    advance (.init 0) (.enter 0 dualClaimSetup) =
      (.init 1, some ⟨.route 12, .recovery 10, none, .setter .claimSupport, []⟩) ∧
    advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) =
      (.init 1, some ⟨.route 12, .depth, none, .setter .queueDepth, []⟩) ∧
    advance (.init 0) (.enter 0 { setup with provider := 17 }) =
      (.init 1, some ⟨.transport, .providerFailed 17 .providerSetter, some 17,
        .setter .clockProvider, []⟩) ∧
    (advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 })).2 ≠
    (advance (.init 0) (.enter 0 { unplaced with capacity := c })).2 := by
  decide +kernel

/-! ### `W0C-SAF-02`, `W0C-SAF-04`, and `W0C-SAF-05` regressions -/

/-- Resources with all three sealed dispositions plus one non-owned/transferred resource. -/
private def w0cResources : List SetupResource :=
  [ ⟨21, .returned, true, false⟩,
    ⟨22, .destroyed, true, false⟩,
    ⟨23, .retained, true, true⟩,
    ⟨24, .destroyed, false, false⟩ ]

/-- Ended group phase snapshot for `W0C-SAF-05` external-supervisor restart witness. -/
private def w0cEndedGroup : List Phase := [.running [route], .safeStop [route]]

/-- External-supervisor whole-domain termination witness for `w0cEndedGroup`. -/
private def w0cEndedWitness : SupervisorDomainEnd w0cEndedGroup :=
  { domain := ⟨9, 1, w0cEndedGroup, [⟨1, true⟩, ⟨2, true⟩], [3, 6]⟩,
    coversWholeDomain := rfl,
    participantsUnique := by decide,
    coversParticipants := by decide,
    domainEnded := rfl,
    historyCoversLive := by intro n hn; simp [w0cEndedGroup] at hn,
    historyPerMember := by decide,
    nextIncarnation := 2,
    freshIncarnation := by decide,
    freshToken := 7,
    tokenFresh := by intro n hn; simp at hn; omega }

/-- Concrete witness theorem: `W0C-SAF-02` strict-build lock refuses `Off`/`Report`/`Enforce`
across `prepare`/`advance`/`enterGroup` while admitting `Locked`; `W0C-SAF-04` completes every
pre-established disposition for owned resources with zero unaccounted resources; `W0C-SAF-05`
restarts a whole terminated domain with fresh incarnation/tokens while an unterminated
participant yields `wholeDomainEnded = false`. -/
theorem w0c_safety_witnesses :
    let lockedOff := { setup with locked := true, mode := .off, capacity := 0 }
    let lockedRep := { setup with locked := true, mode := .report }
    let lockedEnf := { setup with locked := true, mode := .enforce }
    let lockedOk := setup.withSelection .locked
    let badOwned :=
      { setup with check := { setup.check with passed := false }, ownedResources := w0cResources }
    let expectedDisp : List DispositionRecord :=
      [ ⟨21, .returned, true, false, false⟩,
        ⟨22, .destroyed, true, false, false⟩,
        ⟨23, .retained, true, false, false⟩ ]
    let liveDomain : ResetDomain := ⟨9, 1, w0cEndedGroup, [⟨1, true⟩, ⟨2, false⟩], [3, 6]⟩
    (prepare lockedOff).builds = [] ∧
    (prepare lockedOff).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedRep).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedEnf).errors = [(.setup, .policy strictLockFinding)] ∧
    (prepare lockedOk).errors = [] ∧
    advance (.init 0) (.enter 0 badOwned) =
      (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
        .setter .clockProvider, expectedDisp⟩) ∧
    unaccountedOwned w0cResources expectedDisp = [] ∧
    dispositionCount 22 expectedDisp = 1 ∧
    dispositionCount 24 expectedDisp = 0 ∧
    liveDomain.wholeDomainEnded = false ∧
    restartGroup w0cEndedGroup w0cEndedWitness = [.init 7, .init 7] := by
  decide +kernel

/-! ### `W0C2-SAF-01` (`EC6`) custom-platform contract-test evidence regressions -/

/-- Custom-platform setup naming no contract-test evidence. -/
private def customUnnamed (m : Mode) : Setup :=
  { setup with mode := m, customPlatform := true, customEvidence := none }

/-- Custom-platform setup naming concrete contract-test evidence. -/
private def customNamed (m : Mode) : Setup :=
  { setup with mode := m, customPlatform := true, customEvidence := some "plat-contract-v1" }

-- Off exempts strict checks; Report records the finding without refusing; Enforce and Locked
-- refuse missing or blank evidence and admit a named control; non-custom setups stay unchanged.
#guard enters (customUnnamed .off) && (allFindings (customUnnamed .off)).isEmpty &&
  (plannedKeys (customUnnamed .off)).isEmpty
#guard
  let s := customUnnamed .report
  let key : CheckKey := (.setup, "req~ssr-strict-rule-custom-platform~1")
  enters s && (plannedKeys s).contains key &&
    (reportFor s).findings.contains customPlatformFinding &&
    (reportFor s).checks.contains ⟨key, .failed, [customPlatformFinding]⟩ &&
    (reportFor s).duties.contains "req~ssr-strict-report-duties-custom-platform~1" &&
    (reportFor s).duties.contains
      "req~ssr-strict-report-duties-custom-platform-contract-test~1" &&
    rows (reportFor s) ≤ requiredCapacity s
#guard [Mode.enforce, .locked].all fun m =>
  let sNone := customUnnamed m
  let sBlank := { sNone with customEvidence := some "" }
  let sOk := customNamed m
  let key : CheckKey := (.setup, "req~ssr-strict-rule-custom-platform~1")
  let gBad : GroupCall := ⟨m, [⟨1, 1, 1, sNone⟩], [], 8192, setup.repository, setup.statuses⟩
  let gOk : GroupCall := ⟨m, [⟨1, 1, 1, sOk⟩], [], 8192, setup.repository, setup.statuses⟩
  (prepare sNone).errors == [(.setup, .policy customPlatformFinding)] &&
    (prepare sBlank).errors == [(.setup, .policy customPlatformFinding)] &&
    (prepare sNone).stored.any (fun r => r.findings.contains customPlatformFinding) &&
    !(enterGroup gBad).success &&
    enters sOk && (enterGroup gOk).success &&
    (reportFor sOk).checks.contains ⟨key, .passed, []⟩ &&
    (reportFor sOk).duties.contains "req~ssr-strict-report-duties-custom-platform~1" &&
    (reportFor sOk).duties.contains
      "req~ssr-strict-report-duties-custom-platform-contract-test~1"
-- Non-custom setup invariance (`F-02`): `findingBound` and `requiredCapacity` unchanged.
#guard modes.all fun m =>
  let s := { setup with mode := m, customPlatform := false }
  findingBound s == findingBound { s with customEvidence := some "ignored" } &&
    requiredCapacity s == requiredCapacity { s with customEvidence := some "ignored" }
-- Reverses `Deep22.customInput`: customPlatform now changes both `allFindings` and `setupErrors`.
#guard allFindings { setup with customPlatform := true } ≠
  allFindings { setup with customPlatform := false }
#guard setupErrors { setup with customPlatform := true } ≠
  setupErrors { setup with customPlatform := false }

/-- Concrete witness theorem (`W0C2-SAF-01` / `EC6`): `Off` exempts, `Report` records without
refusing, `Enforce` and `Locked` refuse missing/blank evidence and admit named evidence, and
non-custom `findingBound`/`requiredCapacity` stay invariant. -/
theorem w0c2_saf01_witnesses :
    enters (customUnnamed .off) = true ∧
    enters (customUnnamed .report) = true ∧
    customPlatformFinding ∈ (reportFor (customUnnamed .report)).findings ∧
    (prepare (customUnnamed .enforce)).errors = [(.setup, .policy customPlatformFinding)] ∧
    (prepare (customUnnamed .locked)).errors = [(.setup, .policy customPlatformFinding)] ∧
    (prepare { customUnnamed .locked with customEvidence := some "" }).errors =
      [(.setup, .policy customPlatformFinding)] ∧
    enters (customNamed .enforce) = true ∧
    enters (customNamed .locked) = true ∧
    findingBound setup = findingBound { setup with customEvidence := some "ignored" } ∧
    requiredCapacity setup = requiredCapacity { setup with customEvidence := some "ignored" } := by
  decide +kernel

/-! ### `W0C2-SAF-03` (`D22-04`) clock-provider identity and diagnosis regressions -/

/-- Unreadable wall-clock setup for provider `p` with matching provider check. -/
private def unreadableProvider (m : Mode) (p : Nat)
    (diag : ClockDiagnosis := .nonSetter) : Setup :=
  { setup with mode := m, provider := p, utcNs := none,
               check := ⟨p, setup.contract, true⟩, clockReadDiagnosis := diag }

/-- Failed time-provider check setup for provider `p` with readable wall clock. -/
private def failedProvider (m : Mode) (p : Nat)
    (diag : ClockDiagnosis := .providerSetter) : Setup :=
  { setup with mode := m, provider := p, check := ⟨p, setup.contract, false⟩,
               providerCheckDiagnosis := diag }

-- Reverses `Deep22.clockIdentity`: providers 4 vs 5 with `utcNs = none` produce distinct
-- `coreErrors`, `prepare` errors, `attemptMember` errors, `enterGroup` outcomes, and `advance`
-- diagnostics in all four modes, while staying distinct from provider-check failure.
#guard modes.all fun m =>
  let s4 := unreadableProvider m 4
  let s5 := unreadableProvider m 5
  let f4 := failedProvider m 4
  let f5 := failedProvider m 5
  let g4 : GroupCall := ⟨m, [⟨1, 0, 0, s4⟩], [], 4096, setup.repository, []⟩
  let g5 : GroupCall := ⟨m, [⟨1, 0, 0, s5⟩], [], 4096, setup.repository, []⟩
  coreErrors s4 == [(.transport, .clocks 4 .nonSetter)] &&
    coreErrors s5 == [(.transport, .clocks 5 .nonSetter)] &&
    coreErrors s4 != coreErrors s5 &&
    (prepare s4).errors == [(.transport, .clocks 4 .nonSetter)] &&
    (prepare s5).errors == [(.transport, .clocks 5 .nonSetter)] &&
    (enterGroup g4).outcomes.map GroupOutcome.errors == [[(.transport, .clocks 4 .nonSetter)]] &&
    (enterGroup g5).outcomes.map GroupOutcome.errors == [[(.transport, .clocks 5 .nonSetter)]] &&
    (enterGroup g4).outcomes != (enterGroup g5).outcomes &&
    (advance (.init 0) (.enter 0 s4)).2 != (advance (.init 0) (.enter 0 s5)).2 &&
    coreErrors f4 == [(.transport, .providerFailed 4 .providerSetter)] &&
    coreErrors f5 == [(.transport, .providerFailed 5 .providerSetter)] &&
    coreErrors f4 != coreErrors f5 &&
    coreErrors s4 != coreErrors f4
-- Both sealed diagnosis alternatives (`.nonSetter` and `.providerSetter`) work cleanly.
#guard
  let sNon := unreadableProvider .locked 4 .nonSetter
  let sSet := unreadableProvider .locked 4 .providerSetter
  let fSet := failedProvider .locked 4 .providerSetter
  let fNon := failedProvider .locked 4 .nonSetter
  advance (.init 0) (.enter 0 sNon) ==
      (.init 1, some ⟨.transport, .clocks 4 .nonSetter, some 4,
        .nonSetter .clockUnreadable, []⟩) &&
    advance (.init 0) (.enter 0 sSet) ==
      (.init 1, some ⟨.transport, .clocks 4 .providerSetter, some 4,
        .setter .clockProvider, []⟩) &&
    advance (.init 0) (.enter 0 fSet) ==
      (.init 1, some ⟨.transport, .providerFailed 4 .providerSetter, some 4,
        .setter .clockProvider, []⟩) &&
    advance (.init 0) (.enter 0 fNon) ==
      (.init 1, some ⟨.transport, .providerFailed 4 .nonSetter, some 4,
        .nonSetter .providerUnavailable, []⟩) &&
    coreErrors sNon != coreErrors sSet && coreErrors fSet != coreErrors fNon

/-- Concrete witness theorem (`W0C2-SAF-03` / `D22-04`): providers 4 and 5 produce distinct
`coreErrors` and `advance` errors across modes, unreadability stays distinct from provider-check
failure, and both setter and non-setter diagnosis alternatives are faithfully preserved. -/
theorem w0c2_saf03_witnesses :
    coreErrors (unreadableProvider .locked 4) = [(.transport, .clocks 4 .nonSetter)] ∧
    coreErrors (unreadableProvider .locked 5) = [(.transport, .clocks 5 .nonSetter)] ∧
    coreErrors (unreadableProvider .locked 4) ≠ coreErrors (unreadableProvider .locked 5) ∧
    coreErrors (failedProvider .locked 4) = [(.transport, .providerFailed 4 .providerSetter)] ∧
    coreErrors (failedProvider .locked 5) = [(.transport, .providerFailed 5 .providerSetter)] ∧
    coreErrors (unreadableProvider .locked 4) ≠ coreErrors (failedProvider .locked 4) ∧
    advance (.init 0) (.enter 0 (unreadableProvider .locked 5 .providerSetter)) =
      (.init 1, some ⟨.transport, .clocks 5 .providerSetter, some 5,
        .setter .clockProvider, []⟩) := by
  decide +kernel

/-! ### `W0C2-SAF-02` (`D22-03` / `Opus F-01` + `F-03`) seven-field `QoS` mismatch regressions -/

/-- Route 12 differing from offered capability only on `QoS.depth`. -/
private def mismatchDepth : Route :=
  { route with requested := { qos with depth := 2 } }
/-- Route 12 differing from offered capability only on `QoS.priority`. -/
private def mismatchPriority : Route :=
  { route with requested := { qos with priority := .cs5 } }
/-- Route 12 differing from offered capability only on `QoS.reliable`. -/
private def mismatchReliable : Route :=
  { route with requested := { qos with reliable := false } }
/-- Route 12 differing from offered capability only on `QoS.history`. -/
private def mismatchHistory : Route :=
  { route with requested := { qos with history := 1 } }
/-- Route 12 differing from offered capability only on `QoS.dropOldest`. -/
private def mismatchDropOldest : Route :=
  { route with requested := { qos with dropOldest := true } }
/-- Route 12 differing from offered capability only on `QoS.timing`. -/
private def mismatchTiming : Route :=
  { route with requested := { qos with timing := some { timing with deadline := 1025 } } }
/-- Route 12 differing from offered capability only on `QoS.eventOnly` (both `timing := none`). -/
private def mismatchEventOnly : Route :=
  let base := { qos with timing := none }
  { route with requested := { base with eventOnly := true },
               offered := { base with eventOnly := false },
               finite := none, detector := false }

-- Seven distinct-cause guards (one per `QoS` field) across `ordinary`, `buildRoute`, `prepare`,
-- `enterGroup`, and `advance` in all four modes (`F-01` + `F-03`, reverses
-- `Deep22.settingCollision`).
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchDepth] }
  ordinary mismatchDepth evidence == some (.qosMismatch [.depth]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.depth])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.depth], none, .setter (.qosSettings [.depth]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchPriority] }
  ordinary mismatchPriority evidence == some (.qosMismatch [.priority]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.priority])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.priority], none,
        .setter (.qosSettings [.priority]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchReliable] }
  ordinary mismatchReliable evidence == some (.qosMismatch [.reliable]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.reliable])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.reliable], none,
        .setter (.qosSettings [.reliable]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchHistory] }
  ordinary mismatchHistory evidence == some (.qosMismatch [.history]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.history])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.history], none,
        .setter (.qosSettings [.history]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchDropOldest] }
  ordinary mismatchDropOldest evidence == some (.qosMismatch [.dropOldest]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.dropOldest])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.dropOldest], none,
        .setter (.qosSettings [.dropOldest]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchTiming] }
  ordinary mismatchTiming evidence == some (.qosMismatch [.timing]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.timing])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.timing], none,
        .setter (.qosSettings [.timing]), []⟩)
#guard modes.all fun m =>
  let s := { setup with mode := m, routes := [mismatchEventOnly] }
  ordinary mismatchEventOnly evidence == some (.qosMismatch [.eventOnly]) &&
    (prepare s).errors == [(.route 12, .qosMismatch [.eventOnly])] &&
    advance (.init 0) (.enter 0 s) ==
      (.init 1, some ⟨.route 12, .qosMismatch [.eventOnly], none,
        .setter (.qosSettings [.eventOnly]), []⟩)
-- All 7 single-field causes are pairwise distinct and distinct from `Cause.capability`; mixed-mode
-- `enterGroup` still produces untouched nullary `some .capability`; multi-field mismatch lists all.
#guard
  let allSeven :=
    [mismatchDepth, mismatchPriority, mismatchReliable, mismatchHistory,
     mismatchDropOldest, mismatchTiming, mismatchEventOnly]
  let causes := allSeven.filterMap fun r => ordinary r evidence
  let setters := [QoSSetting.depth, .priority, .reliable, .history, .dropOldest, .timing,
    .eventOnly].map QoSSetting.setter
  let mixed : GroupCall :=
    ⟨.locked, [⟨1, 0, 0, { setup with mode := .report }⟩], [], 4096, setup.repository, []⟩
  causes.length == 7 && causes.eraseDups.length == 7 &&
    !causes.contains .capability &&
    setters.eraseDups.length == 7 &&
    (enterGroup mixed).preflight == some .capability &&
    ordinary { route with requested := { qos with depth := 2, priority := .cs5 } } evidence ==
      some (.qosMismatch [.depth, .priority])

/-- Concrete witness theorem (`W0C2-SAF-02` redesigned per Opus `F-01` + `F-03`): all seven `QoS`
fields produce distinct named `Cause.qosMismatch` refusals through `ordinary`, `buildRoute`,
`prepare`, and `advance`, while `enterGroup`'s mixed-mode branch keeps nullary `.capability`. -/
theorem w0c2_saf02_witnesses :
    let allSeven :=
      [mismatchDepth, mismatchPriority, mismatchReliable, mismatchHistory,
       mismatchDropOldest, mismatchTiming, mismatchEventOnly]
    let causes := allSeven.filterMap fun r => ordinary r evidence
    let mixed : GroupCall :=
      ⟨.locked, [⟨1, 0, 0, { setup with mode := .report }⟩], [], 4096, setup.repository, []⟩
    causes =
      [.qosMismatch [.depth], .qosMismatch [.priority], .qosMismatch [.reliable],
       .qosMismatch [.history], .qosMismatch [.dropOldest], .qosMismatch [.timing],
       .qosMismatch [.eventOnly]] ∧
    causes.eraseDups.length = 7 ∧
    (enterGroup mixed).preflight = some .capability ∧
    advance (.init 0) (.enter 0 { setup with routes := [mismatchDepth] }) =
      (.init 1, some ⟨.route 12, .qosMismatch [.depth], none,
        .setter (.qosSettings [.depth]), []⟩) := by
  decide +kernel


/-! ### `RTFIX-B` red-team regressions: every ungoverned Campaign 4 exploit is now blocked
(`CL-4A`, `CL-4B`, `CL-4C`, `CL-4D`, `RT-04`, `RT-05`, `RT-11`, `RT-12`, `RT-13`) -/

/-- `CL-4A` fixture: a strict-build image whose deployment data selects `Enforce`. -/
private def rtLockEnf : Setup := { setup with locked := true, mode := .enforce }

/-- Refused fixture (failed provider check) carrying owned resources. -/
private def rtRefused (rs : List SetupResource) : Setup :=
  { setup with check := { setup.check with passed := false }, ownedResources := rs }

/-- `CL-4A` part 1 flipped: the strict-lock finding and SID are in the report, no check passes and
no build runs, in `prepare` and in the report. -/
theorem rtfix_cl4a_report_blocked :
    let r := reportFor rtLockEnf
    let a := prepare rtLockEnf
    r.findings.contains strictLockFinding = true ∧
    (r.items.map ItemStatus.sid).contains "req~ssr-strict-lock-deployment-data-refused~1" = true ∧
    r.checks.all (fun c => c.outcome == .failed) = true ∧ r.checks ≠ [] ∧
    a.builds = [] ∧ r.builds = [] ∧
    a.errors.head? = some (.setup, .policy strictLockFinding) := by
  decide +kernel

/-- `CL-4A` part 2 flipped: a mixed-lock `Enforce` group and a uniformly locked `Enforce` group
are both refused before any member runs. -/
theorem rtfix_cl4a_group_blocked :
    let m1 : GroupMember := ⟨1, 1, 1, { setup with locked := false, mode := .enforce }⟩
    let m2 : GroupMember := ⟨2, 1, 1, { setup with locked := true, mode := .enforce }⟩
    let mixed : GroupCall := ⟨.enforce, [m1, m2], [], 16384, setup.repository, setup.statuses⟩
    let allLocked : GroupCall :=
      ⟨.enforce, [m2, { m1 with setup := { m1.setup with locked := true } }], [], 16384,
        setup.repository, setup.statuses⟩
    (enterGroup mixed).outcomes.map GroupOutcome.phase = [.running [route], .init 2] ∧
    enterGroupLocked mixed = ⟨[], false, some .capability, none⟩ ∧
    enterGroupLocked allLocked = ⟨[], false, some (.policy strictLockFinding), none⟩ := by
  decide +kernel

/-- `RT-12` flipped: re-selecting `Off` on a locked setup keeps the lock and refuses entry; the
image-bound constructor admits only the image's own state. -/
theorem rtfix_rt12_withSelection_blocked :
    let a := setup.withSelection .locked
    let b := a.withSelection .off
    b.locked = true ∧ b.mode = .off ∧
    (prepare b).errors.head? = some (.setup, .policy strictLockFinding) ∧
    (advance (.init 0) (.enter 0 b)).1 = .init 1 ∧
    (prepare a).errors = [] := by
  decide +kernel

/-- `CL-4B`/`RT-13` flipped: whitespace-only evidence keeps the custom-platform finding and
refuses `Enforce` and `Locked`; `Report` records it without refusing; a real name clears it. -/
theorem rtfix_cl4b_whitespace_blocked :
    let ws := fun (m : Mode) (ev : String) =>
      { setup with mode := m, customPlatform := true, customEvidence := some ev }
    customPlatformFindings (ws .locked "   ") = [customPlatformFinding] ∧
    customPlatformFindings (ws .enforce "\t\n") = [customPlatformFinding] ∧
    (prepare (ws .locked "   ")).errors ≠ [] ∧
    (prepare (ws .enforce "\t\n")).errors ≠ [] ∧
    (advance (.init 1) (.enter 1 (ws .locked "   "))).1 = .init 2 ∧
    (reportFor (ws .report " ")).findings.contains customPlatformFinding = true ∧
    customPlatformFindings (ws .enforce "plat-contract-v1") = [] ∧
    customPlatformFindings (ws .off "   ") = [] := by
  decide +kernel

/-- `CL-4B` flipped for acknowledgements and authorities: whitespace provenance never completes
an acknowledgement or names a releaser. -/
theorem rtfix_cl4b_ack_authority_blocked :
    let dev : Issue := ⟨.part 8 3, 42, 2, some 5, false, [1]⟩
    let blankAck : Ack :=
      { source := .part 8 3, id := 42, revision := 2,
        reference := " ", approver := "\t", date := "\n" }
    blankAck.complete = false ∧ current dev blankAck = false ∧
    Authority.valid (.extension "   ") = false ∧
    PackageRow.classify ⟨7, 2, some (.extension " \t"), [], [], [], []⟩ = .unauthorized := by
  decide +kernel

/-- `RT-04` flipped: a duplicated owned identity is destroyed once and fully accounted. -/
theorem rtfix_rt04_double_destroy_blocked :
    let r : SetupResource := ⟨7, .destroyed, true, false⟩
    let s := rtRefused [r, r]
    (prepare s).dispositions = [⟨7, .destroyed, true, false, false⟩] ∧
    dispositionCount 7 (prepare s).dispositions = 1 ∧
    unaccountedOwned s.ownedResources (prepare s).dispositions = [] ∧
    (advance (.init 0) (.enter 0 s)).2.map AdvanceError.dispositions =
      some [⟨7, .destroyed, true, false, false⟩] := by
  decide +kernel

/-- Conflicting duplicate statements execute nothing and are both reported unaccounted. -/
theorem rtfix_rt04_conflicting_duplicate_visible :
    let a : SetupResource := ⟨7, .destroyed, true, false⟩
    let b : SetupResource := ⟨7, .returned, true, false⟩
    let s := rtRefused [a, b]
    (prepare s).dispositions = [] ∧
    unaccountedOwned s.ownedResources (prepare s).dispositions = [a, b] ∧
    inventoryValid s.ownedResources = false := by
  decide +kernel

/-- `RT-05` flipped: unlawful non-startup retention is never executed and is reported, while
lawful startup-storage retention still executes. -/
theorem rtfix_rt05_unlawful_retention_blocked :
    let bad : SetupResource := ⟨8, .retained, true, false⟩
    let ok : SetupResource := ⟨9, .retained, true, true⟩
    bad.lawfulDisposition = false ∧
    (prepare (rtRefused [bad])).dispositions = [] ∧
    unaccountedOwned [bad] (prepare (rtRefused [bad])).dispositions = [bad] ∧
    (prepare (rtRefused [bad, ok])).dispositions = [⟨9, .retained, true, false, false⟩] ∧
    unaccountedOwned [bad, ok] (prepare (rtRefused [bad, ok])).dispositions = [bad] := by
  decide +kernel

/-- `CL-4C` part 3 flipped: the group ledger carries the refused member's dispositions that the
governed `GroupOutcome` cannot hold, and a preflight refusal attempts nobody. -/
theorem rtfix_cl4c_group_ledger :
    let res : SetupResource := ⟨9, .destroyed, true, false⟩
    let sFail := rtRefused [res]
    let g : GroupCall := ⟨.locked, [⟨1, 1, 1, sFail⟩], [], 16384, setup.repository, []⟩
    let gShort : GroupCall := { g with capacity := 0 }
    (enterGroupDisposed g).2 = [(1, [⟨9, .destroyed, true, false, false⟩])] ∧
    (enterGroupDisposed gShort).1 = ⟨[], false, some .storage, none⟩ ∧
    (enterGroupDisposed gShort).2 = [] := by
  decide +kernel

end Regression

/-! ## Independent admission and disclosure regressions

The supplier in the route package differs from the helper's own releaser. Removing a
single revision therefore tests the route, even when the helper remains fully evidenced.
-/

namespace AdmissionRegression

private def qos : QoS :=
  {depth := 3, reliable := true, dropOldest := false, priority := .cs4,
                   timing := none, eventOnly := true}
private def component := Source.part 41 6
private def pack := Source.package 50 4
private def supply := Source.part 30 1
private def site : UseSite :=
  {part := component, kind := .adapter, role := 4, declaredRole := some 4,
                       permitted := [4], selected := true, accounted := true}
private def endpoint : Route :=
  {routeId := 31, key := 91, requested := qos, offered := qos,
   finite := none, responseBound := none, assurance := none, assessed := none,
   ownedValues := false, budget := none, sources := [pack,supply], fact := none, contexts := [7]}
private def offered : PackageRow := {id := 50, revision := 4, authority := some .supported}
private def facts : Evidence :=
  {packages := [offered], members := some [pack,component,supply],
   graph := some [component,supply], declared := [component,supply,pack], uses := [site],
   level := some .b, asil := true, compatibility := [pack],
   compatRecords := [⟨pack,.supported,[component,supply],[7]⟩]}
private def gs := [ResourceGuarantee.recover, .cleanup]
private def sc := GuaranteeScope.helper 41
private def decl (g : ResourceGuarantee) : GuaranteeDecl :=
  {scope := sc, guarantee := g, kind := some .helperLocal, covered := some [1],
   closure := some [1,3], message := some 72, phases := some [1], contexts := some [7],
   domain := some .notApplicable, causes := some .notApplicable, state := .established,
   configuration := some pack, evidence := some component}
private def dep (g : ResourceGuarantee) := (pack,41,g)
private def make (m : Mode) : Setup :=
  {mode := m, routes := [endpoint], evidence := facts, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := pack, check := ⟨9,pack,true⟩,
   helperScopes := [41], helperPackages := [(41,pack)], helperParts := [(41,[component,pack])],
   helperContexts := [(41,[7])], contractDependencies := gs.map dep,
   packageDependencies := gs.map dep,
   guarantees := gs.map decl, reachability := gs.map fun g => ⟨sc,g,72,[1],[1,3]⟩
   operations := gs.flatMap fun g => [1,3].map fun op => ⟨pack,.supported,component,sc,g,72,op⟩}
private def path (ctx : ExecContext) : Route :=
  {endpoint with endingSources := ⟨some (some (.declared 9)),none⟩, endingContext := some (9,ctx)}
private def clean (m : Mode) := {make m with routes := [path .eligible]}
private def strict := [Mode.enforce,.locked]
private def active := Mode.report :: strict
private def allModes := Mode.off :: active
private def admits (s : Setup) := (prepare s).errors.isEmpty
private def ending := "req~ssr-strict-rule-ending-path~2"
private def seen (s : Setup) (sid : String) := (prepare s).stored.any fun x =>
  x.findings.any fun f => f.rule == sid
private def wide (m : Mode) := {make m with routes := []}
private def absent (m : Mode) := {wide m with evidence.uses := [{site with kind := .helper}]}
private def indirect (m : Mode) :=
  let deps := (gs ++ [ResourceGuarantee.release]).map dep
  {clean m with contractDependencies := deps, packageDependencies := deps}
private def noContract (m : Mode) := {clean m with contractDependencies := [dep .cleanup]}
private def faulty (m : Mode) (failure : Bool) :=
  {clean m with evidence.issues :=
    [{source := component, id := 4, revision := 1, qualifier := none, failure}]}
private def localOnly (s : Setup) := {s with evidence.uses := [], routes :=
  [{path .eligible with uses := [site], sources := [pack,supply,component]}]}
private def absentCompat (m : Mode) :=
  {absent m with evidence.compatRecords := [], evidence.level := some .qm, evidence.asil := false}
private def outside (m : Mode) :=
  {absent m with evidence.graph := some [component], evidence.outside := [supply],
                 helperParts := [(41,[pack,component,supply])]}
private def missed (m : Mode) :=
  {clean m with operations := (clean m).operations.filter fun w =>
      w.guarantee != ResourceGuarantee.cleanup || w.operation != 3}
private def competing (m : Mode) :=
  {absent m with helperPackages := [(41,pack),(41,.package 50 5)],
                 evidence.packages := [offered,{offered with revision := 5}]}
private def missingPackage (m : Mode) :=
  let e := {facts with packages := [], compatRecords := [], compatibility := [], uses := []}
  {make m with evidence := e, helperScopes := [], guarantees := []}
private def compatRule := "req~ssr-strict-rule-package-compat-missing~1"
private def releaserRule := "req~ssr-strict-rule-package-releaser-missing~1"
private def withPath (s : Setup) (ctx : ExecContext) : Setup :=
  {s with routes := s.routes.map fun rt =>
    {rt with endingSources := ⟨some (some (.declared 9)),none⟩, endingContext := some (9,ctx)}}
private def localMiss (m : Mode) :=
  {make m with evidence.uses := [], routes :=
    [{endpoint with uses := [site], sources := [pack,supply,component]}]}
private def runs (s : Setup) :=
  advance (.init 2) (.enter 2 s) == (.running s.routes,none)
private def deep := Source.part 43 12
private def ownPkg := Source.package 52 7
private def hdep (g : ResourceGuarantee) := (ownPkg,41,g)
private def release : GuaranteeDecl :=
  {decl .release with scope := .route 31, kind := some .routeScoped, evidence := some supply,
                      required := true}
private def deepSetup (m : Mode) (documented : Bool) : Setup :=
  let support : ClaimSupport :=
    {configuration := .given pack, record := .given (supply,.established)}
  let rt := {path .eligible with assurance := some .asilB, assessed := some .asilB,
                                  assuranceSupport := support}
  let ms := [pack,ownPkg,supply,component,deep]
  let e := {facts with
    members := some ms, declared := ms, graph := some [component,supply,deep],
    certificates := [⟨31,.assurance .asilB,support,[7]⟩],
    packages := [offered,{offered with id := 52, revision := 7}],
    compatibility := [pack,ownPkg],
    compatRecords := [⟨pack,.supported,[supply,component] ++
      (if documented then [deep] else []),[7]⟩,
                      ⟨ownPkg,.supported,[component,deep],[7]⟩]}
  let s := make m
  {s with
    evidence := e, routes := [rt], helperParts := [(41,[ownPkg,component,deep])],
    helperPackages := [(41,ownPkg)], contractDependencies := gs.map hdep,
    packageDependencies := gs.map hdep,
    guarantees := release :: (s.guarantees.map fun z =>
      {z with configuration := some ownPkg, evidence := some deep}),
    reachability := ⟨.route 31,.release,72,[1],[1,3]⟩ :: s.reachability,
    operations := ([1,3].map fun op => OperationEvidence.mk pack .supported supply
       (.route 31) .release 72 op) ++ s.operations.map fun w =>
         {w with configuration := ownPkg, record := deep}}
private def both (m : Mode) :=
  let ps := [pack, Source.package 50 5]
  {competing m with
    helperParts := [(41,component :: ps)], evidence.members := some (component :: supply :: ps),
    evidence.declared := component :: supply :: ps, evidence.compatibility := ps,
    evidence.compatRecords := ps.map fun p =>
      ⟨p,.supported,[component,supply] ++ ps.filter (· != p),[7]⟩}
private def finalRule := "req~ssr-strict-rule-setup-alive~3"
private def ver : ItemStatus := ⟨"r",finalRule,3,some "Adopted"⟩
private def emptyGroup : GroupCall := ⟨.locked,[],[37],100,"r",[ver]⟩
private def offGraph (m : Mode) :=
  {deepSetup m false with evidence.graph := some [component,supply], evidence.outside := [deep]}
private def missingPart (m : Mode) :=
  {deepSetup m false with evidence.members := some [pack,ownPkg,supply,component]}
private def requestedGap (m : Mode) :=
  let s := deepSetup m true
  {s with evidence.packages := s.evidence.packages.filter (·.id != 50),
          evidence.compatibility := [ownPkg],
          evidence.compatRecords := s.evidence.compatRecords.filter (·.package == ownPkg)}

private def admissionTarget (subject : Subject) (g : ResourceGuarantee) : CheckTarget :=
  ⟨subject, .admission (some 31) component g [pack]⟩

private def helperTarget := packageTarget none (sc, some (50,4))
private def routeTarget := packageTarget (some 91) (.route 31, some (50,4))

private def failed (s : Setup) (key : CheckKey) : Bool :=
  (prepare s).stored.any fun rep =>
    rep.checks.any fun c => c.key == key && c.outcome == .failed &&
      c.findings.any fun f => f.severity == .forbidden && rep.findings.contains f

private def groupRun (s : Setup) : Bool :=
  let call := {emptyGroup with
    mode := s.mode, members := [⟨31,2,2,s⟩], omitted := [], capacity := 8192}
  (enterGroup call).outcomes.any fun o => o.phase == .running s.routes

private def graphFails (s : Setup) : Bool :=
  !admits s && failed s (.setup,membershipRule) &&
    !(reportFor s).dependencies.any (·.admitted)

private def conflict (s : Setup) : Bool :=
  let alternatives := [pack, Source.package 50 5]
  !admits s && (prepare s).stored.any fun rep =>
    rep.classes == [⟨sc,some (50,4),some (50,4),.supported⟩,
                    ⟨sc,some (50,5),some (50,5),.supported⟩] &&
    rep.refusals.contains (.setup,.packageChoice 41 alternatives) &&
    !seen s "req~ssr-strict-rule-package-unoffered~1"

private def skippedPackage (s : Setup) : Bool :=
  (prepare s).stored.any fun rep =>
    seen s "req~ssr-strict-rule-package-unoffered~1" &&
    [compatRule,releaserRule].all fun rule =>
      rep.unrun.contains (routeTarget,rule) &&
        !(rep.checks.any (fun c => c.key == (routeTarget,rule)))

private def badPaths (s : Setup) : List Setup :=
  s :: [ExecContext.nativeWork,.nativeCaused,.nativeShared].map (withPath s)

private def bound (text : String) (duties : List String) (items : List ItemStatus) : Bool :=
  boundaries.length == 11 && boundaries.all fun (sid, sentence) =>
    text.contains sentence && duties.contains sid && items.any (·.sid == sid)

-- K1
private def orphan_adapterTest : Bool :=
  allModes.all fun m =>
    let s := wide m
    !runs s && !groupRun s && (setupErrors s).contains (.setup,.unboundAdapter component) &&
      (seen s ending == (m != .off)) && (reportFor s).dependencies.all (!·.admitted)

#guard orphan_adapterTest

/-- A composition without a route cannot install a selected adapter. -/
theorem orphan_adapter :
    unboundAdapter (wide .locked) = some site ∧
    (prepare (wide .off)).errors ≠ [] := by
  decide +kernel

-- K2
private def supplier_releaseTest : Bool :=
  allModes.all fun m =>
    let s := indirect m
    let idle := {s with evidence.uses := []}
    !admits s && requiredFor s sc .release && !establishedFor s sc .release &&
      !admits {s with routeDependencies := [(31,41,.release)]} &&
      admits idle && !(requiredFor idle sc .release)

#guard supplier_releaseTest

/-- An additional supplier edge is live only while its admission is selected. -/
theorem supplier_release :
    requiredFor (indirect .off) sc .release ∧
    !requiredFor {indirect .off with evidence.uses := []} sc .release := by
  decide +kernel

-- Keep the supplier pair and the QM selection fixed. Only the active claim changes.
private def claimDependency (timing assurance : Bool) : Setup :=
  let s := indirect .off
  let support : ClaimSupport := {configuration := .given pack}
  {s with
    evidence.level := some .qm, evidence.asil := false,
    routes := [{path .eligible with
      timingSupport := support, assuranceSupport := support,
      finite := if timing then some (.response 15) else none,
      assurance := if assurance then some .asilB else none}]}

#guard
  let idle := claimDependency false false
  let activeTiming := claimDependency true false
  let activeScope := claimDependency false true
  !requiredFor idle sc .release && requiredFor activeTiming sc .release &&
    requiredFor activeScope sc .release &&
    !requiredFor {activeTiming with contractDependencies := gs.map dep} sc .release &&
    !requiredFor {activeTiming with packageDependencies := gs.map dep} sc .release

/-- A timing request activates its supplier dependency even without an ASIL selection. -/
theorem timing_dependency :
    requiredFor (claimDependency true false) sc .release ∧
    ¬ requiredFor (claimDependency false false) sc .release := by
  decide +kernel

-- K3
private def absent_contractTest : Bool :=
  active.all fun m =>
    let s := noContract m
    !admits s && gapFor s sc .recover == some .contract &&
      failed s (admissionTarget .setup .recover,"req~ssr-strict-rule-assured-helper~1")

#guard absent_contractTest

/-- Recovery naming is checked independently of operation coverage. -/
theorem absent_contract :
    gapFor (noContract .report) sc .recover = some .contract ∧
    (compositionFindings (noContract .report)).any
      (·.rule == "req~ssr-strict-rule-assured-helper~1") := by
  decide +kernel

-- A missing package dependency affects route naming only without a direct declaration.
#guard active.all fun m =>
  let s := {clean m with packageDependencies := [dep .cleanup]}
  let direct := {s with routeDependencies := [(31,41,.recover)]}
  let route := "req~ssr-strict-rule-assured-helper-exhaustion-named-route~1"
  let pkg := "req~ssr-strict-rule-assured-helper-exhaustion-named-package~1"
  let both := {missed m with contractDependencies := [dep .cleanup]}
  failed s (admissionTarget (.route 31) .recover,route) &&
    failed s (admissionTarget .setup .recover,pkg) && !seen direct route &&
    failed direct (admissionTarget .setup .recover,pkg) &&
    gapFor direct sc .recover == some .package &&
    failed both (admissionTarget .setup .recover,"req~ssr-strict-rule-assured-helper~1") &&
    failed both (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

-- The operation numbers alone cannot cover a different execution context.
#guard active.all fun m =>
  let s := {clean m with helperContexts := [(41,[7,8])]}
  !admits s && gapFor s sc .cleanup == some .context &&
    failed s (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

-- K4
private def shared_issueTest : Bool :=
  strict.all fun m =>
    let ack : Ack := {source := component, id := 4, revision := 1, reference := "D",
                       approver := "P", date := "T"}
    let f := faulty m true
    let d := faulty m false
    let covered := {d with evidence.acks := [ack]}
    let excluded := {f with
      routes := [{path .eligible with fact := some 22}],
      evidence.issues := f.evidence.issues.map fun i => {i with qualifier := some 12}}
    !admits f && !admits d && !admits (localOnly f) && !admits (localOnly d) &&
      failed f (.route 31,"req~ssr-strict-known-failure-refused~1") &&
      (reportFor f).failures.map Prod.snd == [[31]] &&
      (reportFor f).failures == (reportFor (localOnly f)).failures &&
      (reportFor d).deviations == (reportFor (localOnly d)).deviations &&
      admits covered && (reportFor covered).acknowledgements.map AckRow.routes == [[31]] &&
      admits excluded && (reportFor excluded).failures.map Prod.snd == [[]]

#guard shared_issueTest

/-- Shared and local participants have identical reach and acknowledgement rules. -/
theorem shared_issue :
    (reportFor (faulty .enforce true)).failures.map Prod.snd = [[31]] ∧
    (reportFor (faulty .locked false)).deviations.map (·.2.2) = [[31]] := by
  decide +kernel

-- K5
private def qm_credentialsTest : Bool :=
  active.all fun m =>
    let s := absentCompat m
    (admits s == (m == .report)) && failed s (helperTarget,compatRule) &&
      failed {s with evidence.packages := [{offered with authority := none}]}
        (helperTarget,releaserRule)

#guard qm_credentialsTest

/-- A selected QM helper needs compatibility even with zero endpoints. -/
theorem qm_credentials :
    (compositionFindings (absentCompat .enforce)).any (·.rule == compatRule) := by
  decide +kernel

-- K6
private def observed_dependencyTest : Bool :=
  strict.all fun m =>
    let s := outside m
    graphFails s && graphFails {s with evidence.outside := []} &&
      admits {s with evidence.graph := some [component,supply], evidence.outside := []}

#guard observed_dependencyTest

/-- An observed helper dependency cannot use the outside exemption. -/
theorem observed_dependency :
    (setupTriggers .locked (observedGraph (outside .locked))).any
      (fun t => t.site.any (·.part == supply) && t.rule == membershipRule) := by
  decide +kernel

-- K7
private def absent_operationTest : Bool :=
  active.all fun m =>
    let s := missed m
    !admits s && gapFor s sc .cleanup == some (.operation 3) &&
      failed s (admissionTarget .setup .cleanup,
        "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")

#guard absent_operationTest

/-- Both ordinary and strict decisions identify missing cleanup evidence. -/
theorem absent_operation :
    gapFor (missed .report) sc .cleanup = some (.operation 3) ∧
    (compositionFindings (missed .report)).any
      (·.rule == "req~ssr-strict-rule-assured-helper-cleanup-evidence~2") := by
  decide +kernel

-- K8
private def competing_selectionsTest : Bool :=
  active.all fun m => conflict (competing m)

#guard competing_selectionsTest

/-- Two disclosed revisions remain distinguishable in a conflict. -/
theorem competing_selections :
    (reportFor (competing .report)).classes.map Combination.offered =
      [some (50,4), some (50,5)] ∧ choiceConflicts (competing .report) = [41] := by
  decide +kernel

-- No selected identity is distinct from two selections and from an unoffered revision.
#guard active.all fun m =>
  let s := {absent m with helperPackages := []}
  let target := packageTarget none (sc,none)
  let key := (target,"req~ssr-strict-rule-package-unoffered~1")
  (reportFor s).classes == [⟨sc,none,none,.missing⟩] && (choiceConflicts s).isEmpty &&
    failed s (target,releaserRule) && (reportFor s).unrun.contains key &&
    (reportFor s).unrun.contains (target,compatRule) && !seen s key.2

-- K9
private def unexecuted_packageTest : Bool :=
  active.all fun m => skippedPackage (missingPackage m)

#guard unexecuted_packageTest

/-- Missing package data never yields a positive credential row. -/
theorem unexecuted_package :
    packageReady (missingPackage .report) (routeTarget,compatRule) = false ∧
    packageReady (missingPackage .report) (routeTarget,releaserRule) = false := by
  decide +kernel

-- K10
private def enforced_pathsTest : Bool :=
  strict.all fun m => [make m,localMiss m].all fun s =>
    admits (withPath s .eligible) && (reportFor s).endingPaths == [(31,.absent .unavailable)] &&
      (badPaths s).all fun bad => !admits bad && failed bad (.route 31,ending)

#guard enforced_pathsTest

/-- Both adapter placements require actual independent work. -/
theorem enforced_paths :
    endingError endpoint facts = some (.endingPath 31 91) ∧
    endingError (path .eligible) facts = none := by
  decide +kernel

-- K11
private def ordinary_pathsTest : Bool :=
  [Mode.off,.report].all fun m => [make m,localMiss m].all fun s =>
    runs (withPath s .eligible) && groupRun (withPath s .eligible) &&
    (badPaths s).all fun bad =>
      !runs bad && !groupRun bad && (setupErrors bad).contains (.route 31,.endingPath 31 91) &&
      (prepare bad).stored.isSome == (m == .report) && seen bad ending == (m == .report)

#guard ordinary_pathsTest

/-- Ordinary entry and group entry enforce the same four path exclusions. -/
theorem ordinary_paths :
    (advance (.init 2) (.enter 2 (withPath (make .off) .nativeCaused))).1 = .init 3 ∧
    (advance (.init 2) (.enter 2 (make .report))).1 = .init 3 := by
  decide +kernel

-- K12
private def deep_coverageTest : Bool :=
  allModes.all fun m =>
    let s := deepSetup m false
    let good := deepSetup m true
    !admits s && (scopeParts s (.route 31)).contains deep &&
      !establishedFor s (.route 31) .release && !(reportFor s).claims.any ClaimRow.admitted &&
      admits good && (guaranteeRow good (.route 31) .release).admitted &&
      (reportFor good).claims.any ClaimRow.admitted

#guard deep_coverageTest

/-- A helper's own package cannot substitute for route-wide coverage. -/
theorem deep_coverage :
    establishedFor (deepSetup .locked false) (.route 31) .release = false ∧
    establishedFor (deepSetup .locked true) (.route 31) .release = true := by
  decide +kernel

-- K13
private def installed_conflictTest : Bool :=
  active.all fun m =>
    let s := both m
    conflict s && admits {s with helperPackages := [(41,pack)]} &&
      [pack, Source.package 50 5].all fun p => packageCompatCovered s.evidence p [component] [7]

#guard installed_conflictTest

/-- Two independently witnessed packages still require a single choice. -/
theorem installed_conflict :
    choiceConflicts (both .locked) = [41] ∧
    (reportFor (both .locked)).classes.map Combination.authority = [.supported,.supported] := by
  decide +kernel

-- K14
private def asil_credentialsTest : Bool :=
  active.all fun m =>
    let s := {absent m with evidence.compatRecords := []}
    !admits s && gapFor s sc .cleanup == some .compatibility && failed s (helperTarget,compatRule)

#guard asil_credentialsTest

/-- Missing compatibility yields ordinary and policy diagnostics together. -/
theorem asil_credentials :
    let s := {absent .report with evidence.compatRecords := []}
    gapFor s sc .cleanup = some .compatibility ∧
      (compositionFindings s).any (·.rule == compatRule) := by
  decide +kernel

-- K15
private def graph_contradictionTest : Bool :=
  strict.all fun m =>
    let s := offGraph m
    graphFails s && graphFails {s with evidence.outside := []} &&
      graphFails {deepSetup m true with
        evidence.graph := some [component,supply],
        evidence.outside := [deep]} && !(reportFor s).claims.any ClaimRow.admitted

#guard graph_contradictionTest

/-- A real reached operation defeats an outside claim on its revision. -/
theorem graph_contradiction :
    (setupTriggers .enforce (observedGraph (offGraph .enforce))).any
      (fun t => t.site.any (·.part == deep) && t.rule == membershipRule) := by
  decide +kernel

-- K16
private def absent_build_partTest : Bool :=
  allModes.all fun m =>
    let s := missingPart m
    !admits s && !installedIn s sc deep && !establishedFor s sc .cleanup &&
      !establishedFor s (.route 31) .release &&
      !establishedFor {deepSetup m true with evidence.members := s.evidence.members}
        (.route 31) .release

#guard absent_build_partTest

/-- Neither scope establishes a guarantee on an absent build revision. -/
theorem absent_build_part :
    establishedFor (missingPart .off) sc .cleanup = false ∧
    establishedFor (missingPart .off) (.route 31) .release = false := by
  decide +kernel

-- K17
private def requested_packageTest : Bool :=
  active.all fun m =>
    let s := requestedGap m
    !admits s && skippedPackage s && (reportFor s).claims.all (!·.admitted)

#guard requested_packageTest

/-- An explicit claim cannot turn a skipped prerequisite into a pass. -/
theorem requested_package :
    executed (requestedGap .enforce) (routeTarget,releaserRule) = false ∧
    executed (requestedGap .enforce) (routeTarget,compatRule) = false := by
  decide +kernel

-- K18
private def report_limitsTest : Bool :=
  active.all fun m =>
    let g := {emptyGroup with mode := m}
    let cap := requiredGroupCapacity g
    (prepare (clean m)).stored.any (fun r => bound r.observation r.duties r.items) &&
    (enterGroup {g with capacity := cap - 1}).preflight == some .storage &&
    (enterGroup {g with capacity := cap}).report.any fun r =>
      groupRows r + (if m == .report then 1 else 0) == cap && bound r.observation r.duties r.items

#guard report_limitsTest

/-- Every single and omitted-only group report includes all eleven boundaries. -/
theorem report_limits :
    (reportFor (clean .report)).duties.length = 14 ∧
    (enterGroup emptyGroup).report.any (fun r => r.items.length == 15) := by
  decide +kernel

-- Remove just the last statement. The named-check sentence and all citations remain.
#guard
  let text := (observationLimits.dropEnd boundaries.getLast!.2.length).toString
  text.contains "Only predicates of named checks" &&
    boundaries.dropLast.all (fun row => text.contains row.2) &&
    !text.contains boundaries.getLast!.2 && text != observationLimits

/-- Removing any statement invalidates both obligations even with the checklist intact. -/
theorem truncated_limits (text : String) (diff : text ≠ observationLimits) (s : Setup)
    (g : GroupCall) (rep : GroupReport) :
    (¬ ReportObligation s {reportFor s with observation := text}) ∧
      ¬ GroupReportObligation g {rep with observation := text} := by
  constructor
  · intro ob
    exact diff (congrArg Report.observation (report_obligation_unique _ _ ob))
  · intro ob
    exact diff ob.2.1

/-! ## Runtime work, independent check invocations and active package requests -/

private def observed : UseSite := {site with selected := false, runtime := true}

private def undeclaredUse (m : Mode) (localUse : Bool) : Setup :=
  if localUse then
    {localMiss m with routes :=
      [{endpoint with uses := [observed], sources := [pack,supply,component]}]}
  else {make m with evidence.uses := [observed]}

private def qmUse (m : Mode) (localUse : Bool) : Setup :=
  {undeclaredUse m localUse with evidence.asil := false, evidence.level := some .qm}

private def blocksMissingPath (s : Setup) : Bool :=
  !runs s && !groupRun s && (buildsFor s).any (·.error == some (.endingPath 31 91)) &&
    (reportFor s).endingPaths == [(31,.absent .unavailable)] &&
    (seen s ending == (s.mode != .off)) &&
    (s.mode == .off || failed s (.route 31,ending))

private def asilWork : Bool :=
  allModes.all fun m => [false,true].all fun loc =>
    let s := undeclaredUse m loc
    blocksMissingPath s && (seen s membershipRule == (m != .off)) &&
      (participants s).contains (some 31,component) && (helperSelections s).isEmpty

#guard asilWork

/-- U1. Both placements require the path even when ASIL selection was omitted. -/
theorem observed_asil_path : asilWork = true := by decide +kernel

private def qmWork : Bool :=
  allModes.all fun m => [false,true].all fun loc =>
    let s := qmUse m loc
    let ok := withPath s .eligible
    blocksMissingPath s && runs ok && groupRun ok &&
      !runs (withPath s .nativeCaused) &&
      (reportFor ok).endingPaths == [(31,.given (.declared 9))]

#guard qmWork

/-- U2. Removing the process and transport ASIL flags cannot bypass ordinary entry. -/
theorem observed_qm_path : qmWork = true := by decide +kernel

private def orphanWork : Bool :=
  allModes.all fun m =>
    let s := {qmUse m false with routes := []}
    let idle := {s with evidence.uses := []}
    !runs s && !groupRun s && unboundAdapter s == some observed &&
      (prepare s).errors.contains (.setup,.unboundAdapter component) &&
      (seen s ending == (m != .off)) && (reportFor s).endingPaths.isEmpty &&
      runs idle && groupRun idle && (participants idle).isEmpty

#guard orphanWork

/-- U5. An observed orphan blocks entry. Its passive disclosure alone does not. -/
theorem observed_orphan : orphanWork = true := by decide +kernel

private def uncoveredUse (m : Mode) : Setup :=
  {missingPart m with
    evidence.uses := [observed],
    evidence.issues := [{source := deep, id := 24, revision := 1, qualifier := none,
                         failure := true}]}

private def uncoveredWork : Bool :=
  allModes.all fun m =>
    let s := uncoveredUse m
    let r := reportFor s
    !runs s && !groupRun s && (scopeParts s (.route 31)).contains deep &&
      gapFor s (.route 31) .release == some (.component deep) &&
      !establishedFor s (.route 31) .release && !(guaranteeRow s (.route 31) .release).admitted &&
      !r.claims.isEmpty && r.claims.all (!·.admitted) && r.failures.map Prod.snd == [[31]] &&
      (buildsFor s).any (·.error == some (.unestablished .assurance .unsupported))

#guard uncoveredWork

/-- U3. Missing revision 43@12 defeats both evidence gates and remains in issue reach. -/
theorem observed_component : uncoveredWork = true := by decide +kernel

private def qmHidden (m : Mode) (fault : Bool) (explicit : Bool) : Setup :=
  {offGraph m with
    routes := [path .eligible], evidence.asil := false, evidence.level := some .qm,
    evidence.uses := [{observed with selected := explicit}],
    evidence.issues := [{source := deep, id := 24, revision := 1, qualifier := none,
                         failure := fault}]}

private def hiddenWork : Bool :=
  strict.all fun m => [true,false].all fun fault =>
    let s := qmHidden m fault false
    let control := qmHidden m fault true
    let r := reportFor s
    !runs s && !groupRun s && !runs control && (scopeParts s (.route 31)).contains deep &&
      scopeParts s (.route 31) == scopeParts control (.route 31) &&
      !establishedFor s (.route 31) .release && !(guaranteeRow s (.route 31) .release).admitted &&
      failed s (.setup,membershipRule) &&
      (if fault then r.failures.map Prod.snd == [[31]] &&
        seen s "req~ssr-strict-known-failure-refused~1"
       else r.deviations.map (·.2.2) == [[31]] && seen s "req~ssr-strict-deviation-refused~2")

#guard hiddenWork

/-- U4. An outside label cannot hide an observed dependency, failure or deviation. -/
theorem observed_issue_reach : hiddenWork = true := by decide +kernel

-- Keep all component records fixed and add one runnable context at the observed role.
#guard
  let s := {deepSetup .off true with evidence.uses := [observed]}
  let extra := {s with helperContexts := [(41,[7,8])]}
  runs s && !runs extra && scopeContexts extra (.route 31) == [7,8] &&
    gapFor extra (.route 31) .release == some .context

private def second : UseSite := {site with part := .part 42 6, kind := .helper}

private def mixedTasks (m : Mode) (bad : Bool) : Setup :=
  let s := if bad then missed m else clean m
  {s with
    evidence.uses := [site,second], helperScopes := [41,42],
    evidence.graph := some [component,supply,second.part],
    evidence.members := some [pack,supply,component,second.part],
    evidence.declared := [pack,supply,component,second.part],
    evidence.compatRecords := [⟨pack,.supported,[component,supply,second.part],[7]⟩],
    helperContexts := [(41,[7]),(42,[7])],
    helperParts := [(41,[component,pack]),(42,[second.part])]}

private def cleanupRule := "req~ssr-strict-rule-assured-helper-cleanup-evidence~2"
private def firstKey : CheckKey := (admissionTarget .setup .cleanup,cleanupRule)
private def secondKey : CheckKey :=
  (⟨.setup,.admission (some 31) second.part .cleanup []⟩,cleanupRule)

private def mixedLedger (bad : Bool) : Bool :=
  active.all fun m =>
    let s := mixedTasks m bad
    let tasks := (admissionPlan s).filter (·.1.2 == cleanupRule)
    tasks.map Prod.fst == [firstKey,secondKey] &&
      tasks.map (fun t => (t.2.1 (), (runAdmission t).isSome)) == [(true,bad),(false,false)] &&
      establishedFor s sc .cleanup == !bad &&
      (prepare s).stored.any fun r =>
        r.unrun.contains secondKey && !r.unrun.contains firstKey &&
        !(r.checks.any (·.key == secondKey)) &&
        (if bad then failed s firstKey else r.checks.contains ⟨firstKey,.passed,[]⟩) &&
        r.checks.contains ⟨(helperTarget,compatRule),.passed,[]⟩ &&
        r.unrun.contains (packageTarget none (.helper 42,none),compatRule) &&
        rows r ≤ requiredCapacity s

#guard mixedLedger false
#guard mixedLedger true

/-- M1. Helper 41 ran cleanly, even while helper 42 lacked prerequisites. -/
theorem clean_and_skipped : mixedLedger false = true := by decide +kernel

/-- M2. Failure of helper 41 cannot conceal the separate skip for helper 42. -/
theorem failed_and_skipped : mixedLedger true = true := by decide +kernel

/-- Deleting either invocation independently violates completeness for both mixed runs. -/
theorem mixed_deletion (bad : Bool) (r : Report)
    (valid : ReportObligation (mixedTasks .report bad) r) :
    firstKey ∈ r.checks.map CheckRow.key ∧ secondKey ∈ r.unrun := by
  constructor
  · apply Classical.byContradiction
    intro h
    exact erased_check_fails (mixedTasks .report bad) r firstKey
      (by cases bad <;> decide +kernel) h valid
  · apply Classical.byContradiction
    intro h
    exact erased_skip_fails (mixedTasks .report bad) r secondKey
      (by cases bad <;> decide +kernel) h valid

private def crossed := {site with role := 5, permitted := [4,5], runtime := true}
private def wrongSlot (m : Mode) := {clean m with evidence.uses := [crossed]}

private def wrongBinding : Bool :=
  active.all fun m =>
    let s := wrongSlot m
    let key : CheckKey := (⟨.setup,.binding crossed⟩,adapterRoleRule)
    (prepare s).errors.contains (.setup,.unboundAdapter component) &&
      failed s key && (prepare s).stored.any fun r =>
        (plannedKeys s).contains key && !r.unrun.contains key &&
        r.items.any (·.sid == adapterRoleRule) &&
        r.findings.any fun f =>
          f.subject == .setup && f.site == some crossed && f.rule == adapterRoleRule &&
          f.severity == .forbidden && (r.refusals.contains (.setup,.policy f) == (m != .report))

#guard wrongBinding

/-- X1. Two permitted roles can still be incorrectly paired. Report remains advisory. -/
theorem cross_role_finding : wrongBinding = true := by decide +kernel

#guard active.all fun m =>
  let s := {localOnly (clean m) with routes :=
    [{path .eligible with uses := [crossed], sources := [pack,supply,component]}]}
  failed s (⟨.route 31,.binding crossed⟩,adapterRoleRule) &&
    (prepare s).errors.contains (.setup,.unboundAdapter component)

private def noCitation (m : Mode) : Setup :=
  let s := deepSetup m true
  {s with routes := s.routes.map fun r => {r with sources := [supply]}}

private def unofferedRule := "req~ssr-strict-rule-package-unoffered~1"
private def citationLedger : Bool :=
  active.all fun m =>
    let s := noCitation m
    let r := s.resolve (s.routes.headD endpoint)
    certified r s.evidence .assurance r.assuranceSupport pack supply &&
      r.assuranceSupport.missing r .assurance s.evidence == some (.uninstalled pack) &&
      !runs s && !seen s unofferedRule && (prepare s).stored.any fun rep =>
        rep.classes == (reportFor (deepSetup m true)).classes &&
        rep.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
        rep.checks.contains ⟨(routeTarget,unofferedRule),.passed,[]⟩ &&
        rep.checks.contains ⟨(routeTarget,compatRule),.passed,[]⟩ &&
        rep.refusals.contains (.route 31,.unestablished .assurance (.uninstalled pack))

#guard citationLedger

/-- Q1. A broken citation is an ordinary source error, while the active offer remains visible. -/
theorem missing_citation : citationLedger = true := by decide +kernel

-- A different citation must preserve both requests. Only the unoffered one is a gap.
#guard active.all fun m =>
  let s := noCitation m
  let alt := Source.package 50 5
  let t := {s with routes := s.routes.map fun r => {r with sources := [alt,supply]}}
  let k := packageTarget (some 91) (.route 31,some (50,5))
  let rep := reportFor t
  rep.classes.contains ⟨.route 31,some (50,5),none,.gap⟩ &&
    rep.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
    failed t (k,unofferedRule) && rep.unrun.contains (k,compatRule) &&
    rep.checks.contains ⟨(routeTarget,unofferedRule),.passed,[]⟩

/-! ## B13. Declaration prerequisites and active package reach -/

private def lacking := {site with declaredRole := none, runtime := true}
private def declaration := "req~ssr-strict-rule-adapter-declaration~1"
private def roleKey (sub : Subject) (u : UseSite) : CheckKey :=
  (⟨sub,.binding u⟩,adapterRoleRule)

private def roleCase (m : Mode) (localUse process : Bool) (u : UseSite) : Setup :=
  let s := deepSetup m true
  {s with
    evidence.asil := process, evidence.uses := if localUse then [] else [u]
    routes := s.routes.map fun r =>
      {r with uses := if localUse then [u] else []
              sources := if localUse then [pack,supply,component] else r.sources}}

private def missingDeclaration (s : Setup) (sub : Subject) : Bool :=
  let k := roleKey sub lacking
  let advisory := s.mode == .report
  runs s == advisory && groupRun s == advisory &&
    failed s (⟨sub,.whole⟩,declaration) && (prepare s).stored.any fun p =>
      p.unrun.contains k && !(p.checks.map CheckRow.key).contains k &&
      p.findings.any fun f => f.subject == sub && f.site == some lacking &&
        f.rule == declaration && (p.refusals.contains (sub,.policy f) == !advisory)

private def assuredRoles (localUse : Bool) : Bool :=
  active.all fun m => [false,true].all fun process =>
    let s := roleCase m localUse process lacking
    let sub := if localUse then Subject.route 31 else .setup
    s.routes.map Route.assurance == [some .asilB] &&
      helperSelections s == [(some 31,component)] && missingDeclaration s sub &&
      (reportFor s).claims.map ClaimRow.admitted == [m == .report]

/-- R4_asil. Both placements enforce ES3 independently of the process flag.
Report names the missing role and skipped ES4 without introducing a refusal. -/
theorem asil_role_required : assuredRoles false = true ∧ assuredRoles true = true := by
  constructor <;> decide +kernel

/-- R4_unknown and R4_process. The B transport alone suffices at setup. -/
theorem transport_role_required : (active.all fun m => [true,false].all fun process =>
    missingDeclaration {clean m with evidence.uses := [lacking], evidence.asil := process}
      .setup) = true := by decide +kernel

/-- R4_rolePair. One site's declaration cannot give a second site binding credit. -/
theorem mixed_roles : (active.all fun m =>
    let s := {clean m with evidence.uses := [site,lacking]}
    let p := reportFor s
    missingDeclaration s .setup && p.checks.contains ⟨roleKey .setup site,.passed,[]⟩ &&
      (p.checks.filter (·.key.2 == adapterRoleRule)).length == 1 &&
      (p.findings.filter (·.rule == declaration)).map Finding.site == [some lacking])
    = true := by decide +kernel

-- Contradictory classification cannot conceal an explicit claim. Ordinary QM stays outside ES3.
#guard active.all fun m => [true,false].all fun loc =>
  let s := roleCase m loc false lacking
  let t := {s with evidence.level := some .qm}
  let qm := {clean m with evidence.asil := false, evidence.level := some .qm,
                          evidence.uses := [lacking]}
  let sub := if loc then Subject.route 31 else .setup
  seen t declaration && (reportFor t).unrun.contains (roleKey sub lacking) &&
    !seen qm declaration && !(plannedKeys qm).contains (roleKey .setup lacking)

-- A permitted declared role runs. Even without a declaration, an impossible slot fails.
#guard active.all fun m => [true,false].all fun loc =>
  let sub := if loc then Subject.route 31 else .setup
  let ok := roleCase m loc false {lacking with declaredRole := some 4}
  let outside := {lacking with role := 7}
  let bad := roleCase m loc false outside
  runs ok && groupRun ok && seen bad declaration && failed bad (roleKey sub outside) &&
    !(reportFor bad).unrun.contains (roleKey sub outside)

private def issue50 (fault : Bool) : Issue :=
  {source := pack, id := 27, revision := 3, qualifier := none, failure := fault}

private def issueCheck (s : Setup) (fault : Bool) : Bool :=
  let i := issue50 fault
  let f := finding 31 [] i
  let k : CheckKey := (.route 31,f.rule)
  let r := s.resolve (s.routes.headD endpoint)
  certified r s.evidence .assurance r.assuranceSupport pack supply &&
    (prepare s).stored.any fun p =>
      p.classes.contains ⟨.route 31,some (50,4),some (50,4),.supported⟩ &&
      p.checks.contains ⟨(routeTarget,compatRule),.passed,[]⟩ &&
      p.records == [i] && p.findings.contains f && p.checks.contains ⟨k,.failed,[f]⟩ &&
      (p.refusals.contains (.route 31,.policy f) == (s.mode != .report)) &&
      (if fault then p.failures == [(i,[31])] else p.deviations == [(i,false,[31])])

private def citationIndependent (fault : Bool) : Bool :=
  active.all fun m =>
    let cited := {deepSetup m true with evidence.issues := [issue50 fault]}
    let uncited := {noCitation m with evidence.issues := [issue50 fault]}
    uncited.evidence == cited.evidence && !runs uncited && !groupRun uncited &&
      (prepare uncited).errors.contains (.route 31,.unestablished .assurance (.uninstalled pack)) &&
      issueCheck uncited fault && issueCheck cited fault

/-- R4_failure. Losing the citation cannot clear the failure on certified package 50@4. -/
theorem uncited_failure : citationIndependent true = true := by decide +kernel

/-- R4_deviation. The same route still reaches the unacknowledged deviation. -/
theorem uncited_deviation : citationIndependent false = true := by decide +kernel

-- A current acknowledgement changes the severity but preserves exact reach and source refusal.
#guard active.all fun m =>
  let a : Ack := ⟨pack,27,3,"decision","owner","2026-12-14",none,none⟩
  let i := issue50 false
  let s := {noCitation m with evidence.issues := [i], evidence.acks := [a]}
  let p := reportFor s
  p.acknowledgements.map AckRow.routes == [[31]] && p.deviations == [(i,true,[31])] &&
    p.findings.any (fun f => f.issue == some i && f.severity == .warning) &&
    p.refusals.contains (.route 31,.unestablished .assurance (.uninstalled pack))

-- Timing alone activates the exact revision. No inactive support, different revision or
-- established exclusion may join the affected list. Unknown facts cannot exclude.
#guard
  let i := {issue50 true with qualifier := some 2}
  let idle := {endpoint with sources := [supply], timingSupport.configuration := .given pack}
  let r := {idle with finite := some (.response 5)}
  let alt := {r with timingSupport.configuration := .given (.package 50 5)}
  let e := {facts with uses := [], issues := [i]}
  failureRows [idle,alt,{r with fact := some 1}] e == [(i,[])] &&
    failureRows [r,{r with routeId := 32, fact := some 2}] e == [(i,[31,32])]

/-! ## Shared-route requests and distinct supplier records -/

private def shared (m : Mode) (u : UseSite) (rid : Nat := 31) : Setup :=
  let s := deepSetup m true
  let r := s.routes.headD endpoint
  let peer := {r with key := 92, routeId := rid, assurance := none, assessed := none,
                      assuranceSupport := {}, uses := [u], sources := [pack,supply,component]}
  {s with routes := [r,peer], evidence.asil := false, evidence.level := some .qm,
          evidence.processCertificates := s.evidence.certificates, evidence.uses := []}

private def orders (s : Setup) : List Setup := [s, {s with routes := s.routes.reverse}]

/-- R5-01. Either endpoint order requires the peer's declaration. The missing comparison
is scheduled and skipped, and only Report admits the claim. -/
theorem shared_declaration : (active.all fun m =>
    (orders (shared m lacking)).all fun s =>
      normalized s.routes && missingDeclaration s (.route 31) &&
        (plannedKeys s).contains (roleKey (.route 31) lacking) &&
        admittedAssurance s 31 == (m == .report) &&
        (reportFor s).scopes.all fun row => row.unassessed == (m != .report))
    = true := by decide +kernel

/-- A crossed role fails the runnable comparison. A correct role passes. An unrelated QM
route needs neither this binding nor an assured helper admission. -/
theorem shared_role_controls : (active.all fun m =>
    let good := {lacking with declaredRole := some 4}
    ((orders (shared m good)).all fun s =>
      runs s && groupRun s && (reportFor s).checks.contains
        ⟨roleKey (.route 31) good,.passed,[]⟩) &&
    ((orders (shared m crossed)).all fun s =>
      let k := roleKey (.route 31) crossed
      !runs s && !groupRun s && !seen s declaration && failed s k &&
        !(reportFor s).unrun.contains k) &&
    (orders (shared m lacking 32)).all fun s =>
      runs s && groupRun s && admittedAssurance s 31 && !seen s declaration &&
        !(plannedKeys s).contains (roleKey (.route 32) lacking) &&
        (helperSelections s).isEmpty)
    = true := by decide +kernel

private def recordRoute (timed cited : Bool) : Route :=
  let proof : ClaimSupport :=
    {configuration := .given ownPkg, record := .given (pack,.established),
     phases := .given [1], reset := .given .notApplicable, faults := .given [2]}
  let r := {endpoint with sources := [ownPkg,supply] ++ (if cited then [pack] else [])}
  if timed then
    {r with finite := some (.response 7), responseBound := some 6, timingSupport := proof}
  else
    {r with assurance := some .asilB, assessed := some .asilB, assuranceSupport := proof}

private def supplier (m : Mode) (timed cited : Bool) (issues : List Issue) : Setup :=
  let r := recordRoute timed cited
  let ms := [ownPkg,pack,supply]
  let evidence : Evidence :=
    {asil := true, level := some .b, graph := some [supply], members := some ms, declared := ms,
     issues, packages := [offered,{offered with id := 52, revision := 7}],
     compatibility := [pack,ownPkg],
     compatRecords := [⟨ownPkg,.supported,[supply,pack],[7]⟩,
                       ⟨pack,.supported,[supply,ownPkg],[7]⟩],
     certificates := if timed then [⟨31,.timing (.response 7),r.timingSupport,[7]⟩]
                     else [⟨31,.assurance .asilB,r.assuranceSupport,[7]⟩]}
  {mode := m, routes := [r], evidence, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := supply, check := ⟨9,supply,true⟩}

private def recordCheck (timed : Bool) : Bool :=
  active.all fun m =>
    let ok := supplier m timed true []
    let kind := if timed then ClaimKind.timing else .assurance
    let r := recordRoute timed false
    let proof := if timed then r.timingSupport else r.assuranceSupport
    runs ok && groupRun ok && [true,false].all fun fault =>
      let i := issue50 fault
      let s := supplier m timed false [i]
      let f := finding 31 [] i
      certified (s.resolve r) s.evidence kind proof ownPkg pack && !runs s && !groupRun s &&
        (prepare s).errors.contains (.route 31,.unestablished kind (.stale pack)) &&
        [s,supplier m timed true [i]].all fun t =>
          (prepare t).stored.any fun p =>
            p.checks.contains ⟨(.route 31,f.rule),.failed,[f]⟩ &&
            p.refusals.contains (.route 31,.policy f) == (m != .report) &&
            (if fault then p.failures == [(i,[31])] else p.deviations == [(i,false,[31])])

/-- R5-02. A certified record on 50@4 is an independent dependency of configuration 52@7
for both response time and ASIL-B. Losing the citation still gives the ordinary stale error. -/
theorem distinct_supplier : recordCheck true = true ∧ recordCheck false = true := by
  constructor <;> decide +kernel

/-- Acknowledgement changes severity, never reach. Only a known mismatch excludes the route. -/
theorem supplier_scope : ([true,false].all fun timed =>
    let i := {issue50 false with qualifier := some 7}
    let ack : Ack := ⟨pack,27,3,"decision","owner","2026-12-14",none,none⟩
    let r := recordRoute timed false
    let idle := {r with finite := none, assurance := none}
    !reached idle i && !reached r {i with source := .package 50 5} &&
      !reached {r with fact := some 8} i && reached {r with fact := some 7} i &&
      active.all fun m =>
        let s := {supplier m timed false [i] with evidence.acks := [ack]}
        (prepare s).stored.any fun p =>
          p.acknowledgements.map AckRow.routes == [[31]] &&
          p.deviations == [(i,true,[31])] &&
          p.findings.any fun f => f.issue == some i && f.severity == .warning)
    = true := by decide +kernel

private def namedGap (s : Setup) (g : ResourceGuarantee) (gap : GuaranteeGap) : Bool :=
  let err := (Subject.setup,Cause.guarantee sc g gap)
  let call := {emptyGroup with
    mode := s.mode, members := [⟨31,2,2,s⟩], omitted := [], capacity := 8192}
  let result := enterGroup call
  (helperSelections s).contains (some 31,component) && (admissionPlan s).length == 8 &&
    requiredFor s sc g && !establishedFor s sc g && (prepare s).errors.contains err &&
    (advance (.init 2) (.enter 2 s)).1 == .init 3 && !result.success &&
    result.outcomes.any fun o => o.attempted && o.phase == .init 3 && o.errors.contains err

private def omissions (u : UseSite) : Bool :=
  allModes.all fun m =>
    (orders {shared m u with evidence.asil := true}).all fun s =>
      runs s && groupRun s && gs.all fun g =>
        let missing := s.guarantees.filter fun d => d.scope != sc || d.guarantee != g
        namedGap {s with guarantees := missing} g .omitted

/-- R5-03. For either endpoint order both entry paths name helper 41, each omitted guarantee
and its cause in every mode, even with a QM transport and only one requesting endpoint. -/
theorem shared_omissions :
    omissions {site with runtime := true} = true ∧
    omissions {site with kind := .helper} = true := by
  constructor <;> decide +kernel

/-- Direct route naming does not replace package or contract evidence. Operation 3 needs
its own binding. Scheduled work without selection does not create an assured admission. -/
theorem shared_credentials : (allModes.all fun m =>
    let s := shared m site
    let scheduled := shared m {site with runtime := true, selected := false}
    (participants scheduled).contains (some 31,component) &&
      (helperSelections scheduled).isEmpty && (admissionPlan scheduled).isEmpty &&
      gs.all fun g =>
        let rest := (gs.erase g).map hdep
        let ops := s.operations.filter fun w =>
          w.scope != sc || w.guarantee != g || w.operation != 3
        namedGap {s with contractDependencies := rest} g .contract &&
          namedGap {s with routeDependencies := [(31,41,g)], packageDependencies := rest}
            g .package &&
          namedGap {s with operations := ops} g (.operation 3))
    = true := by decide +kernel

/-! ## Shared graph, process and assurance coverage -/

private def placedUse (s : Setup) (u : UseSite) (atSetup : Bool) : Setup :=
  if atSetup then {s with evidence.uses := [u], routes := s.routes.map fun r =>
    {r with uses := []}}
  else s

private def useGap (u : UseSite) (atSetup : Bool) : Bool :=
  active.all fun m =>
    let base := placedUse (shared m u) u atSetup
    let target := if atSetup then CheckTarget.setup else .route 31
    (orders {base with evidence.processCertificates := []}).all fun s =>
      failed s (target,useRule) && seen s membershipRule &&
        (reportFor s).checks.contains ⟨(target,membershipRule),.passed,[]⟩ &&
        (participants s).contains (some 31,component) &&
        (helperSelections s).contains (some 31,component) == u.selected &&
        runs s == (m == .report) && groupRun s == (m == .report)

/-- R6-01. The direct use fails independently of the clean inventory comparison.
Scheduling without authorization cannot create a helper selection. -/
theorem peer_use_failures :
    useGap observed false ∧ useGap observed true ∧
    useGap {site with accounted := false, runtime := true} false ∧
    useGap {site with accounted := false, runtime := true} true ∧
    useGap {site with kind := .helper, accounted := false} false ∧
    useGap {site with kind := .helper, accounted := false} true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A single graph finding must defeat both direct-use credit and a membership pass
when the same revision is also absent from the physical build. -/
theorem peer_combined_failure : (active.all fun m => [false,true].all fun atSetup =>
    let t := placedUse (shared m observed) observed atSetup
    let s := {t with evidence.members := t.evidence.members.map (·.erase component)}
    let target := if atSetup then CheckTarget.setup else .route 31
    failed s (target,useRule) && failed s (target,membershipRule) &&
      (prepare s).errors.contains (.route 31,.unestablished .assurance .unsupported))
    = true := by decide +kernel

private def unwind := "req~ssr-strict-rule-unwinding~1"
private def missingGraph := "req~ssr-strict-declared-graph-finding-missing-graph-asil~1"
private def coexist := "req~ssr-strict-report-warnings~1"

private def processFault (unwinding : Bool) : Bool :=
  active.all fun m =>
    let t := shared m site
    let key := if unwinding then unwind else missingGraph
    let bad := {t with evidence.unwinding := unwinding,
                       evidence.graph := if unwinding then t.evidence.graph else none}
    (orders bad).all fun s =>
      !s.evidence.asil && s.processAsil && (plannedKeys s).contains (.setup,key) &&
        failed s (.setup,key) && !(reportFor s).unrun.contains (.setup,key) &&
        runs s == (m == .report) && groupRun s == (m == .report) &&
        processUnassessed s == (m != .report) &&
        (reportFor s).unrun.contains (.setup,membershipRule) == !unwinding

/-- R6-02. A process certificate activates both checks before the decision. Locked
also records its independent graph rule. A route alone cannot activate unwinding. -/
theorem process_faults : processFault true ∧ processFault false ∧
    (active.all fun m =>
      let s := shared m site
      let route := {s with evidence.processCertificates := [], evidence.unwinding := true}
      let p := reportFor s
      let k := (CheckTarget.transport,coexist)
      runs s && groupRun s && !p.processUnassessed && p.coexistence == some true &&
        p.checks.any (fun c => c.key == k && c.outcome == .failed &&
          c.findings.any fun f => f.rule == coexist && f.severity == .warning) &&
        !route.processAsil && runs route && groupRun route && processUnassessed route &&
        !seen route unwind && !seen route coexist && (reportFor route).coexistence.isNone &&
        (m != .locked || failed {s with evidence.graph := none}
          (.setup,"req~ssr-strict-declared-graph-finding-missing-decl~1"))) = true := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

private def unsupported (s : Setup) : Bool :=
  !runs s && !groupRun s && !admittedAssurance s 31 && processUnassessed s &&
    (prepare s).errors.contains (.route 31,.unestablished .assurance .unsupported) &&
    (reportFor s).scopes.all ScopeRow.unassessed

private def peerWork (m : Mode) (timed : Bool) (contexts : List Nat) : Setup :=
  let s := supplier m timed true []
  let p := {endpoint with key := 92, sources := [supply], contexts}
  {s with
    routes := s.routes ++ [p]
    evidence.compatRecords := s.evidence.compatRecords.map fun c => {c with contexts := [7,8]}}

/-- R6-03. Two disjoint certificates cannot be combined. An empty peer context
cannot borrow the requesting endpoint's context. Timing stays local to that endpoint. -/
theorem peer_contexts : (allModes.all fun m =>
    let s := peerWork m false [8]
    let t := peerWork m true [8]
    let separate := {s with routes := s.routes.map fun r =>
      if r.key == 92 then {r with routeId := 32} else r}
    let split := {s with evidence.certificates := s.evidence.certificates ++
      s.evidence.certificates.map fun w => {w with contexts := [8]}}
    let fixed := {s with evidence.certificates :=
      s.evidence.certificates.map fun w => {w with contexts := [7,8]}}
    (orders split).all unsupported && unsupported (peerWork m false []) &&
      [t,separate,fixed].all fun z => runs z && groupRun z) = true := by decide +kernel

/-- R6-03. Installed membership and compatibility are independent. Only the claimed
package gets the wider comparison. Its failed check keeps the requesting endpoint key. -/
theorem peer_components : (allModes.all fun m =>
    let s := peerWork m false [7]
    let unlinked := {s with
      routes := s.routes.map fun r =>
        if r.key == 92 then {r with sources := [supply,component]} else r
      evidence.graph := some [component,supply]
      evidence.declared := component :: s.evidence.declared
      evidence.compatRecords := s.evidence.compatRecords.map fun c =>
        {c with components := component :: c.components}}
    let installed := some (component :: s.evidence.declared)
    let good := {unlinked with evidence.members := installed}
    let bad := {good with evidence.compatRecords := s.evidence.compatRecords}
    let key := (packageTarget (some 91) (.route 31, some (52,7)),compatRule)
    runs good && groupRun good && (orders unlinked).all unsupported &&
      (orders bad).all fun z => unsupported z && (m == .off || failed z key))
    = true := by decide +kernel

/-- Only the selected helper or adapter contributes context 8. Both guarantees are
established, but changing the placement cannot rescue an incomplete route certificate. -/
theorem peer_helper_contexts : (allModes.all fun m =>
    [{site with runtime := true},{site with kind := .helper}].all fun u =>
      let s := shared m u
      let t := {s with
        helperContexts := [(41,[8])]
        guarantees := s.guarantees.map fun d => {d with contexts := some [7,8]}
        evidence.compatRecords := s.evidence.compatRecords.map fun c => {c with contexts := [7,8]}}
      let certs := t.evidence.certificates.map fun w => {w with contexts := [7,8]}
      let ok := {t with evidence.certificates := certs, evidence.processCertificates := certs}
      runs ok && groupRun ok && !processUnassessed ok && gs.all (establishedFor t sc) &&
        (orders t).all unsupported && unsupported (placedUse t u true)) = true := by decide +kernel

/-! ## Direct component use in the stored setup report -/

private def componentSetup (m : Mode) (derived : Bool) : Setup :=
  let part : UseSite := {part := component, kind := .component, role := 0}
  let r := {endpoint with dependencies := if derived then [component] else []}
  let e := {facts with uses := if derived then [] else [part], asil := false, level := some .qm}
  {mode := m, routes := [r], evidence := e, capacity := 4096, placed := true,
   utcNs := some 0, releaseDay := 0, provider := 9, contract := supply, check := ⟨9,supply,true⟩}

private def cleanUse (p : Report) : Bool :=
  let key : CheckKey := (.setup, useRule)
  (p.checks.filter (·.key == key)) == [⟨key,.passed,[]⟩] && !p.unrun.contains key &&
    (siteRules.drop 2).all fun rule =>
      !p.checks.any (·.key == (.setup,rule)) && !p.unrun.contains (.setup,rule)

/-- A dependency and an explicit component have the same direct check. After a missing
graph and inventory, only the membership comparison skips. An outside use still fails. -/
theorem component_use_status : (active.all fun m =>
    let t := componentSetup m true
    let u := componentSetup m false
    observedGraph t == observedGraph u && [t,u].all fun s =>
      let limited := {s with
        evidence.asil := true, evidence.graph := none, evidence.members := none}
      (prepare s).stored.any (fun p => cleanUse p &&
        p.checks.contains ⟨(.setup,membershipRule),.passed,[]⟩) &&
      (prepare limited).stored.any (fun p => cleanUse p &&
        p.unrun.contains (.setup,membershipRule)) &&
      [s,limited].all fun z => failed {z with evidence.outside := [component]} (.setup,useRule))
    = true := by decide +kernel

/-- A peer's inventory supplies the transitive component in either endpoint order.
The group stores the same independent pass in its member report at the exact bound. -/
theorem peer_inventory_use_status : (active.all fun m =>
    (orders (shared m site)).all fun s =>
      let z := {s with capacity := requiredCapacity s}
      let g := {emptyGroup with mode := m, members := [⟨31,2,2,z⟩], omitted := []}
      let bound := requiredGroupCapacity g
      s.evidence.uses.isEmpty && (observedGraph z).uses.any (·.part == deep) &&
        (prepare z).stored.any cleanUse &&
        (enterGroup {g with capacity := bound}).report.any (fun p =>
          p.members.any (fun o => o.stored.any cleanUse)) &&
        (enterGroup {g with capacity := bound - 1}).preflight == some .storage &&
        (prepare {z with capacity := z.capacity - 1}).stored.isNone &&
        failed {s with evidence.outside := [deep]} (.setup,useRule))
    = true := by decide +kernel

-- A package alone never creates physical work. Off never stores a setup report.
#guard
  let s := componentSetup .locked true
  let t := {s with routes := [{endpoint with dependencies := [pack]}]}
  (observedGraph t).uses.isEmpty && !(plannedKeys t).contains (.setup,useRule) &&
    (prepare {s with mode := .off}).stored.isNone

end AdmissionRegression

/-! ## `HAMMER-FIX-B` `H2-11b` / `H2-11c`: adoption words, cited revisions and dual clock faults -/

/-- (`H2-11c`, `req~ssr-mode-entry-provider-failed-error~1`): a failing time-provider setup check
is named whether or not the wall clock is readable. -/
theorem core_errors_provider_failed_any_clock (s : Setup)
    (hBad : s.check ≠ ⟨s.provider, s.contract, true⟩) :
    (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈ coreErrors s ∧
    (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈
      setupErrors s := by
  have hCore :
      (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈
        coreErrors s := by
    simp [coreErrors, hBad]
  exact ⟨hCore, by simp [setupErrors, hCore]⟩

/-- (`H2-11c`, `req~ssr-mode-entry-clock-unreadable-error~1`,
`req~ssr-mode-entry-provider-failed-error~1`): when the wall clock is unreadable and the
time-provider setup check fails at once, both independent faults are named; neither masks the
other. -/
theorem core_errors_dual_clock_faults (s : Setup) (hNone : s.utcNs = none)
    (hBad : s.check ≠ ⟨s.provider, s.contract, true⟩) :
    (Subject.transport, Cause.clocks s.provider s.clockReadDiagnosis) ∈ setupErrors s ∧
    (Subject.transport, Cause.providerFailed s.provider s.providerCheckDiagnosis) ∈
      setupErrors s :=
  ⟨(core_errors_clock_unreadable_names_provider s hNone).2,
    (core_errors_provider_failed_any_clock s hBad).2⟩

/-- (`H2-11c` flipped, non-vacuous): the probe's dual-fault setup now carries both causes, in
the order clock first, provider second; the single-fault controls are unchanged. -/
theorem hammer_b_h2_11c_blocked :
    let dual : Setup :=
      { mode := .off, routes := [], evidence := {}, capacity := 64, provider := 7,
        utcNs := none, releaseDay := 100, contract := .package 1 1,
        check := ⟨7, .package 1 1, false⟩, placed := true }
    coreErrors dual =
      [(.transport, .clocks 7 .nonSetter), (.transport, .providerFailed 7 .providerSetter)] ∧
    coreErrors { dual with utcNs := some (100 * 86400 * 10^9) } =
      [(.transport, .providerFailed 7 .providerSetter)] ∧
    coreErrors { dual with check := ⟨7, .package 1 1, true⟩ } =
      [(.transport, .clocks 7 .nonSetter)] := by
  decide

/-- The reported adoption word is never blank. -/
theorem adoptionWord_nonBlank (w : Option String) : nonBlank (adoptionWord w) = true := by
  have draft : nonBlank "Draft" = true := by decide
  cases w with
  | none => exact draft
  | some w => by_cases h : nonBlank w = true <;> simp [adoptionWord, h, draft]

/-- A recorded non-blank adoption word is reported verbatim; a blank one is reported as Draft. -/
theorem adoptionWord_some (w : String) :
    adoptionWord (some w) = if nonBlank w then w else "Draft" := rfl

/-- (`H2-11b`, `req~ssr-strict-report-status-words-adoption~1`): every reported status row,
single-setup or group, carries a non-blank adoption word and is otherwise the governed
`statusAt` row. -/
theorem statusAtReported_word (repository : String) (statuses : List ItemStatus) (sid : String) :
    let row := statusAtReported repository statuses sid
    row = { statusAt repository statuses sid with
      adoption := some (adoptionWord (statusAt repository statuses sid).adoption) } ∧
    ∃ w, row.adoption = some w ∧ nonBlank w = true :=
  ⟨rfl, _, rfl, adoptionWord_nonBlank _⟩

/-- (`H2-11b` flipped, universal over the probe's shape): a single matching record with any
adoption string `adopt` is reported verbatim exactly when `adopt` is non-blank, and as Draft
otherwise (including `""` and whitespace-only strings). -/
theorem statusAtReported_single (repo sid adopt : String) (rev : Nat)
    (hrev : ((sid.splitOn "~").getLast?.bind String.toNat?).getD 0 = rev) :
    (statusAtReported repo [⟨repo, sid, rev, some adopt⟩] sid).adoption =
      some (if nonBlank adopt then adopt else "Draft") := by
  simp [statusAtReported, statusAt, hrev, List.eraseDups, List.eraseDupsBy,
    List.eraseDupsBy.loop, adoptionWord]

/-- The governed lookup reports the revision parsed from the identifier, defaulting to `0`. -/
theorem statusAt_revision (repository : String) (statuses : List ItemStatus) (sid : String) :
    (statusAt repository statuses sid).revision =
      ((sid.splitOn "~").getLast?.bind String.toNat?).getD 0 := by
  unfold statusAt
  dsimp only
  split
  · next row h =>
    have mem : row ∈ [row] := List.mem_cons_self
    rw [← h] at mem
    have := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  · rfl

/-- (`H2-11b`): a malformed cited identifier is refused by name, never given revision `0`. -/
theorem statusAtChecked_malformed (repository : String) (statuses : List ItemStatus)
    (sid : String) (bad : sidRevision? sid = none) :
    statusAtChecked repository statuses sid = .error (.malformedSid sid) := by
  simp [statusAtChecked, bad]

/-- (`H2-11b`): every row the checked lookup returns has the strict, positive revision of its
identifier, and is the reported row. -/
theorem statusAtChecked_ok (repository : String) (statuses : List ItemStatus) (sid : String)
    (row : ItemStatus) (ok : statusAtChecked repository statuses sid = .ok row) :
    row = statusAtReported repository statuses sid ∧ sidRevision? sid = some row.revision ∧
      0 < row.revision := by
  unfold statusAtChecked at ok
  split at ok
  · contradiction
  · next n hn =>
    cases ok
    have rev : (statusAtReported repository statuses sid).revision = n := by
      show (statusAt repository statuses sid).revision = n
      rw [statusAt_revision]
      unfold sidRevision? at hn
      split at hn
      · next k nm r hs =>
        split at hn
        · simp only [Option.filter] at hn
          split at hn
          · next m hm =>
            split at hn
            · cases hn; simp [hs, hm]
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    have pos : 0 < n := by
      unfold sidRevision? at hn
      split at hn
      · split at hn
        · simp only [Option.filter] at hn
          split at hn
          · split at hn
            · next hp => cases hn; exact of_decide_eq_true hp
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    exact ⟨rfl, rev ▸ hn, rev ▸ pos⟩

/-- (`H2-11b` flipped, non-vacuous): for every identifier and repository, an empty or
whitespace-only recorded adoption is reported as Draft (malformed identifiers:
`statusAtChecked_malformed`, with the evaluated witnesses in `Examples.Safety`). -/
theorem hammer_b_h2_11b_blocked (repo sid : String) (rev : Nat)
    (hrev : ((sid.splitOn "~").getLast?.bind String.toNat?).getD 0 = rev) :
    (statusAtReported repo [⟨repo, sid, rev, some ""⟩] sid).adoption = some "Draft" ∧
    (statusAtReported repo [⟨repo, sid, rev, some "   "⟩] sid).adoption = some "Draft" := by
  refine ⟨?_, ?_⟩ <;>
    rw [statusAtReported_single _ _ _ _ hrev] <;> decide

/-! ## `SPW-4-SAFETY`: universal laws driving every remaining `Startup` public `T1_CRITICAL`
declaration (and `Setup.withSelection`) to `T4_WELL_PROVED` with zero unpinned error ctors -/

/-- `reviewed` accepts two empty inventories for any review list. -/
theorem reviewed_nil_true (reviews : List (Option Site × Option Site)) :
    reviewed [] [] reviews = true := by
  simp [reviewed]

/-- `reviewed` accepts identical inventories whenever locations have no duplicates. -/
theorem reviewed_same_nodup_true (xs : List Site)
    (reviews : List (Option Site × Option Site))
    (hnodup : (xs.map Site.location).Nodup) :
    reviewed xs xs reviews = true := by
  simp [reviewed, hnodup]

/-- `reviewed` rejects any baseline inventory with duplicate locations. -/
theorem reviewed_dup_old_false (old new : List Site)
    (reviews : List (Option Site × Option Site))
    (hdup : ¬ (old.map Site.location).Nodup) :
    reviewed old new reviews = false := by
  simp [reviewed, hdup]

/-- `reviewed` rejects an unreviewed added site. -/
theorem reviewed_unreviewed_addition_false (s : Site) :
    reviewed [] [s] [] = false := by
  simp [reviewed]

/-- `reviewed` accepts an added site when `(none, some s)` appears in `reviews`. -/
theorem reviewed_addition_with_review_true (s : Site) :
    reviewed [] [s] [(none, some s)] = true := by
  simp [reviewed]

/-- `GuaranteeDecl.complete` is `true` when all seven dimensions are present and nonblank,
with explicit `.notApplicable` failure causes. -/
theorem guaranteeDecl_complete_true_notApplicable (d : GuaranteeDecl)
    (k : ScopeKind) (c cl cx ph : Nat) (cs cls cxs phs : List Nat) (dom : Domain)
    (hk : d.kind = some k) (hc : d.covered = some (c :: cs))
    (hcl : d.closure = some (cl :: cls)) (hcx : d.contexts = some (cx :: cxs))
    (hph : d.phases = some (ph :: phs)) (hdom : d.domain = some dom)
    (hcau : d.causes = some .notApplicable) :
    GuaranteeDecl.complete d = true := by
  simp [GuaranteeDecl.complete, present, hk, hc, hcl, hcx, hph, hdom, hcau]

/-- `GuaranteeDecl.complete` is `true` when all seven dimensions are present and nonblank,
with a nonempty `.named` failure-cause list. -/
theorem guaranteeDecl_complete_true_named (d : GuaranteeDecl)
    (k : ScopeKind) (c cl cx ph fc : Nat) (cs cls cxs phs fcs : List Nat) (dom : Domain)
    (hk : d.kind = some k) (hc : d.covered = some (c :: cs))
    (hcl : d.closure = some (cl :: cls)) (hcx : d.contexts = some (cx :: cxs))
    (hph : d.phases = some (ph :: phs)) (hdom : d.domain = some dom)
    (hcau : d.causes = some (.named (fc :: fcs))) :
    GuaranteeDecl.complete d = true := by
  simp [GuaranteeDecl.complete, present, hk, hc, hcl, hcx, hph, hdom, hcau]

/-- `GuaranteeDecl.complete` is `false` when `kind` is omitted. -/
theorem guaranteeDecl_complete_false_no_kind (d : GuaranteeDecl) (h : d.kind = none) :
    GuaranteeDecl.complete d = false := by
  simp [GuaranteeDecl.complete, h]

/-- `GuaranteeDecl.complete` is `false` when `covered` is explicitly blank (`some []`). -/
theorem guaranteeDecl_complete_false_empty_covered (d : GuaranteeDecl)
    (h : d.covered = some []) :
    GuaranteeDecl.complete d = false := by
  simp [GuaranteeDecl.complete, present, h]

/-- `GuaranteeDecl.complete` is `false` when `causes` is an empty `.named []` list. -/
theorem guaranteeDecl_complete_false_empty_causes (d : GuaranteeDecl)
    (h : d.causes = some (.named [])) :
    GuaranteeDecl.complete d = false := by
  simp [GuaranteeDecl.complete, h]

/-- `GuaranteeDecl.complete` is `false` when `domain` is omitted. -/
theorem guaranteeDecl_complete_false_no_domain (d : GuaranteeDecl) (h : d.domain = none) :
    GuaranteeDecl.complete d = false := by
  simp [GuaranteeDecl.complete, h]

/-- `Setup.withSelection` with a locked selection sets `locked = true` and `mode = .locked`. -/
theorem setup_withSelection_locked_true (s : Setup) (sel : Selection true) :
    (Setup.withSelection s sel).locked = true ∧
      (Setup.withSelection s sel).mode = .locked := by
  cases sel
  simp [Setup.withSelection, Selection.mode]

/-- `Setup.withSelection` never weakens an existing `s.locked = true` strict-build lock. -/
theorem setup_withSelection_preserves_existing_lock (s : Setup) {locked : Bool}
    (sel : Selection locked) (h : s.locked = true) :
    (Setup.withSelection s sel).locked = true := by
  simp [Setup.withSelection, h]

/-- On an unlocked setup, `Setup.withSelection` with an unlocked selection keeps `locked = false`
and installs `sel.mode`. -/
theorem setup_withSelection_unlocked_mode (s : Setup) (sel : Selection false)
    (h : s.locked = false) :
    (Setup.withSelection s sel).locked = false ∧
      (Setup.withSelection s sel).mode = sel.mode := by
  simp [Setup.withSelection, h]

/-- `PackageRow.classify` maps `some .supported` to `.supported`. -/
theorem packageRow_classify_supported (p : PackageRow) (h : p.authority = some .supported) :
    PackageRow.classify p = .supported := by
  simp [PackageRow.classify, h]

/-- `PackageRow.classify` maps a non-blank extension composer to `.extension c`. -/
theorem packageRow_classify_extension_nonBlank (p : PackageRow) (c : String)
    (h : p.authority = some (.extension c)) (hnb : nonBlank c = true) :
    PackageRow.classify p = .extension c := by
  simp [PackageRow.classify, h, hnb]

/-- `PackageRow.classify` maps a blank extension composer to `.unauthorized`. -/
theorem packageRow_classify_extension_blank (p : PackageRow) (c : String)
    (h : p.authority = some (.extension c)) (hb : nonBlank c = false) :
    PackageRow.classify p = .unauthorized := by
  simp [PackageRow.classify, h, hb]

/-- `PackageRow.classify` maps `some .gap` to `.gap`. -/
theorem packageRow_classify_gap (p : PackageRow) (h : p.authority = some .gap) :
    PackageRow.classify p = .gap := by
  simp [PackageRow.classify, h]

/-- `PackageRow.classify` maps absent authority (`none`) to `.unauthorized`. -/
theorem packageRow_classify_none (p : PackageRow) (h : p.authority = none) :
    PackageRow.classify p = .unauthorized := by
  simp [PackageRow.classify, h]

/-- `Attempt.written` is `true` when `stored = some rep`. -/
theorem attempt_written_some (a : Attempt) (rep : Report) (h : a.stored = some rep) :
    Attempt.written a = true := by
  simp [Attempt.written, h]

/-- `Attempt.written` is `false` when `stored = none`. -/
theorem attempt_written_none (a : Attempt) (h : a.stored = none) :
    Attempt.written a = false := by
  simp [Attempt.written, h]

/-- `Attempt.written a = true` iff `a.stored.isSome = true`. -/
theorem attempt_written_eq_true_iff (a : Attempt) :
    Attempt.written a = true ↔ a.stored.isSome = true := Iff.rfl

/-- `Attempt.written a = false` iff `a.stored = none`. -/
theorem attempt_written_eq_false_iff (a : Attempt) :
    Attempt.written a = false ↔ a.stored = none := by
  cases h : a.stored <;> simp [Attempt.written, h]

/-- `selectedSite` is `true` for an explicitly selected `.helper`. -/
theorem selectedSite_helper_true (u : UseSite) (hs : u.selected = true)
    (hk : u.kind = .helper) :
    selectedSite u = true := by
  simp [selectedSite, hs, hk]

/-- `selectedSite` is `true` for an explicitly selected `.adapter`. -/
theorem selectedSite_adapter_true (u : UseSite) (hs : u.selected = true)
    (hk : u.kind = .adapter) :
    selectedSite u = true := by
  simp [selectedSite, hs, hk]

/-- `selectedSite` is `false` whenever `u.selected = false`. -/
theorem selectedSite_unselected_false (u : UseSite) (hs : u.selected = false) :
    selectedSite u = false := by
  simp [selectedSite, hs]

/-- `selectedSite` is `false` for `.component` uses regardless of `selected`. -/
theorem selectedSite_component_false (u : UseSite) (hk : u.kind = .component) :
    selectedSite u = false := by
  simp [selectedSite, hk]

/-- `selectedSite` is `false` for `.forbiddenCrate` uses regardless of `selected`. -/
theorem selectedSite_forbiddenCrate_false (u : UseSite) (hk : u.kind = .forbiddenCrate) :
    selectedSite u = false := by
  simp [selectedSite, hk]

/-- `participants` equals `roleConsumers s false UseSite.participates`. -/
theorem participants_eq_roleConsumers (s : Setup) :
    participants s = roleConsumers s false UseSite.participates := rfl

/-- With no routes and no evidence uses, `participants` is empty. -/
theorem participants_empty_uses (s : Setup) (hr : s.routes = []) (hu : s.evidence.uses = []) :
    participants s = [] := by
  simp [participants, roleConsumers, hr, hu]

/-- With no routes and one participating evidence use `u`, `participants` yields
`[(none, u.part)]`. -/
theorem participants_no_routes_participating (s : Setup) (u : UseSite)
    (hr : s.routes = []) (hu : s.evidence.uses = [u]) (hp : u.participates = true) :
    participants s = [(none, u.part)] := by
  simp [participants, roleConsumers, hr, hu, hp]

/-- With no routes and one non-participating evidence use `u`, `participants` is empty. -/
theorem participants_no_routes_nonparticipating (s : Setup) (u : UseSite)
    (hr : s.routes = []) (hu : s.evidence.uses = [u]) (hp : u.participates = false) :
    participants s = [] := by
  simp [participants, roleConsumers, hr, hu, hp]

/-- `supplierEdges` is empty whenever `contractDependencies` is empty. -/
theorem supplierEdges_empty_when_no_contractDeps (s : Setup)
    (hc : s.contractDependencies = []) :
    supplierEdges s = [] := by
  simp [supplierEdges, hc]

/-- `supplierEdges` is empty whenever `packageDependencies` is empty. -/
theorem supplierEdges_empty_when_no_packageDeps (s : Setup)
    (hp : s.packageDependencies = []) :
    supplierEdges s = [] := by
  have hfilt : s.contractDependencies.filter s.packageDependencies.contains = [] := by
    simp [hp]
  simp [supplierEdges, hfilt]

/-- A paired contract/package dependency matching an assured helper selection and its `choicesFor`
appears in `supplierEdges`. -/
theorem supplierEdges_admission_mem (s : Setup) (rid : Option Nat) (p cfg : Source)
    (g : ResourceGuarantee)
    (hc : (cfg, helperId p, g) ∈ s.contractDependencies)
    (hp : (cfg, helperId p, g) ∈ s.packageDependencies)
    (hsel : (rid, p) ∈ helperSelections s)
    (hch : cfg ∈ choicesFor s (helperId p)) :
    HelperEdge.mk rid (helperId p) (some p) g ∈ supplierEdges s := by
  simp only [supplierEdges, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  left
  refine ⟨(rid, p), hsel, (cfg, helperId p, g), ⟨hc, hp⟩, ?_⟩
  simp [hch]

/-- A paired contract/package dependency matching a route's `claimConfigurations` produces its
`explicitEdge` in `supplierEdges`. -/
theorem supplierEdges_claim_mem (s : Setup) (r : Route) (cfg : Source) (id : Nat)
    (g : ResourceGuarantee)
    (hr : r ∈ s.routes)
    (hc : (cfg, id, g) ∈ s.contractDependencies)
    (hp : (cfg, id, g) ∈ s.packageDependencies)
    (ht : cfg ∈ r.claimConfigurations) :
    explicitEdge s (r.routeId, id, g) ∈ supplierEdges s := by
  simp only [supplierEdges, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  right
  refine ⟨r, hr, (cfg, id, g), ⟨hc, hp⟩, ?_⟩
  simp [ht]

/-- `dependencyGap` returns `none` whenever `(sc, g)` is not a mandatory helper guarantee. -/
theorem dependencyGap_not_mandatory (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (h : mandatoryHelper s sc g = false) :
    dependencyGap s sc g = none := by
  simp [dependencyGap, h]

/-- `dependencyGap` always returns `none` on a `.route` scope. -/
theorem dependencyGap_route_none (s : Setup) (id : Nat) (g : ResourceGuarantee) :
    dependencyGap s (.route id) g = none := by
  unfold dependencyGap
  split <;> rfl

/-- When a mandatory helper has no route-scoped missing edge and no contract dependency for its
selected package, `dependencyGap` pins `some .contract`. -/
theorem dependencyGap_missing_contract (s : Setup) (id : Nat) (g : ResourceGuarantee)
    (hmand : mandatoryHelper s (.helper id) g = true)
    (hnoroute : ∀ e ∈ helperEdges s, e.route = none)
    (hnocfg : helperPackage s id = none) :
    dependencyGap s (.helper id) g = some .contract := by
  have hfind : ((helperEdges s).findSome? fun edge =>
      edge.route.bind fun r =>
        if edge.helper == id && edge.guarantee == g &&
            (edge.part.isNone || !(s.routeDependencies.contains (r, id, g) ||
              (helperPackage s id).any fun p => s.packageDependencies.contains (p, id, g)))
        then some r else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro e he
    simp [hnoroute e he]
  simp only [dependencyGap, hmand, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hfind]
  simp [hnocfg]

/-- When a mandatory helper has a contract dependency for its unique package `pkg`, no route
missing edge, and lacks the matching package dependency, `dependencyGap` pins `some .package`. -/
theorem dependencyGap_missing_package (s : Setup) (id : Nat) (g : ResourceGuarantee)
    (pkg : Source)
    (hmand : mandatoryHelper s (.helper id) g = true)
    (hnoroute : ∀ e ∈ helperEdges s, e.route = none)
    (hpkg : helperPackage s id = some pkg)
    (hcon : (pkg, id, g) ∈ s.contractDependencies)
    (hnp : (pkg, id, g) ∉ s.packageDependencies) :
    dependencyGap s (.helper id) g = some .package := by
  have hfind : ((helperEdges s).findSome? fun edge =>
      edge.route.bind fun r =>
        if edge.helper == id && edge.guarantee == g &&
            (edge.part.isNone || !(s.routeDependencies.contains (r, id, g) ||
              (helperPackage s id).any fun p => s.packageDependencies.contains (p, id, g)))
        then some r else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro e he
    simp [hnoroute e he]
  simp only [dependencyGap, hmand, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hfind]
  simp [hpkg, hcon, hnp]

/-- When a mandatory helper has a unique package `pkg` backed by both contract and package
dependencies and no route missing edge, `dependencyGap` returns `none`. -/
theorem dependencyGap_satisfied_none (s : Setup) (id : Nat) (g : ResourceGuarantee)
    (pkg : Source)
    (hmand : mandatoryHelper s (.helper id) g = true)
    (hnoroute : ∀ e ∈ helperEdges s, e.route = none)
    (hpkg : helperPackage s id = some pkg)
    (hcon : (pkg, id, g) ∈ s.contractDependencies)
    (hp : (pkg, id, g) ∈ s.packageDependencies) :
    dependencyGap s (.helper id) g = none := by
  have hfind : ((helperEdges s).findSome? fun edge =>
      edge.route.bind fun r =>
        if edge.helper == id && edge.guarantee == g &&
            (edge.part.isNone || !(s.routeDependencies.contains (r, id, g) ||
              (helperPackage s id).any fun p => s.packageDependencies.contains (p, id, g)))
        then some r else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro e he
    simp [hnoroute e he]
  simp only [dependencyGap, hmand, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hfind]
  simp [hpkg, hcon, hp]

/-- An unresolved route-scoped head edge in `helperEdges s` pins `some (.dependency r)`. -/
theorem dependencyGap_unresolved_route_edge (s : Setup) (r id : Nat) (g : ResourceGuarantee)
    (rest : List HelperEdge)
    (hmand : mandatoryHelper s (.helper id) g = true)
    (hedges : helperEdges s = ⟨some r, id, none, g⟩ :: rest) :
    dependencyGap s (.helper id) g = some (.dependency r) := by
  simp [dependencyGap, hmand, hedges]

/-- `selectionParts` is always empty for a `.route` scope. -/
theorem selectionParts_route_nil (s : Setup) (id : Nat) :
    selectionParts s (.route id) = [] := by
  simp [selectionParts]

/-- `selectionParts` is empty whenever `participants s = []`. -/
theorem selectionParts_empty_participants (s : Setup) (sc : GuaranteeScope)
    (h : participants s = []) :
    selectionParts s sc = [] := by
  simp [selectionParts, h]

/-- Membership in `selectionParts s (.helper id)` holds iff some participant has `helperId = id`. -/
theorem selectionParts_mem_iff (s : Setup) (id : Nat) (src : Source) :
    src ∈ selectionParts s (.helper id) ↔
      ∃ rid, (rid, src) ∈ participants s ∧ helperId src = id := by
  simp only [selectionParts, List.mem_filterMap, beq_iff_eq, GuaranteeScope.helper.injEq]
  constructor
  · rintro ⟨⟨rid, p⟩, hmem, heq⟩
    split at heq
    · next hid =>
      cases heq
      exact ⟨rid, hmem, hid.symm⟩
    · cases heq
  · rintro ⟨rid, hmem, hid⟩
    exact ⟨(rid, src), hmem, by simp [hid]⟩

/-- Every element of `selectionParts s (.helper id)` satisfies `helperId src = id`. -/
theorem selectionParts_helperId_eq (s : Setup) (id : Nat) (src : Source)
    (h : src ∈ selectionParts s (.helper id)) :
    helperId src = id := by
  obtain ⟨_, _, hid⟩ := (selectionParts_mem_iff s id src).mp h
  exact hid

/-- When `participants s` is a singleton matching `id`, `selectionParts` returns `[src]`. -/
theorem selectionParts_singleton_match (s : Setup) (rid : Option Nat) (src : Source)
    (h : participants s = [(rid, src)]) :
    selectionParts s (.helper (helperId src)) = [src] := by
  simp [selectionParts, h]

/-- `operationBound` is `false` when `s.operations` is empty. -/
theorem operationBound_nil_false (s : Setup) (d : GuaranteeDecl) (msg op : Nat)
    (h : s.operations = []) :
    operationBound s d msg op = false := by
  simp [operationBound, h]

/-- `operationBound` is `false` when `d.configuration` is omitted (`none`). -/
theorem operationBound_none_config_false (s : Setup) (d : GuaranteeDecl) (msg op : Nat)
    (h : d.configuration = none) :
    operationBound s d msg op = false := by
  simp [operationBound, h]

/-- `operationBound` is `false` when `d.configuration` names a `.part` rather than a `.package`. -/
theorem operationBound_part_config_false (s : Setup) (d : GuaranteeDecl)
    (pid rev msg op : Nat) (h : d.configuration = some (.part pid rev)) :
    operationBound s d msg op = false := by
  unfold operationBound
  simp only [List.any_eq_false]
  intro w _
  cases w.configuration with
  | part _ _ => simp
  | package _ _ => simp [h]

/-- `operationBound` is `true` when an operation witness matches `d`, `msg`, `op`, and a uniquely
resolved package with matching valid releaser. -/
theorem operationBound_true_of_valid_witness (s : Setup) (d : GuaranteeDecl)
    (w : OperationEvidence) (row : PackageRow) (id rev msg op : Nat)
    (hw : w ∈ s.operations)
    (hsc : w.scope = d.scope) (hg : w.guarantee = d.guarantee)
    (hop : w.operation = op) (hmsg : w.message = msg)
    (hcfg : w.configuration = .package id rev)
    (hdcfg : d.configuration = some (.package id rev))
    (hdev : d.evidence = some w.record)
    (hres : resolvePackage s.evidence id rev = .unique row)
    (hauth : row.authority = some w.releaser)
    (hval : w.releaser.valid = true) :
    operationBound s d msg op = true := by
  unfold operationBound
  rw [List.any_eq_true]
  exact ⟨w, hw, by simp [hsc, hg, hop, hmsg, hcfg, hdcfg, hdev, hres, hauth, hval]⟩

/-- `operationBound` is `false` when the sole witness has an invalid releaser. -/
theorem operationBound_false_of_invalid_releaser (s : Setup) (d : GuaranteeDecl)
    (w : OperationEvidence) (msg op : Nat)
    (hs : s.operations = [w]) (hinv : w.releaser.valid = false) :
    operationBound s d msg op = false := by
  unfold operationBound
  simp only [hs, List.any_cons, List.any_nil, Bool.or_false]
  cases w.configuration with
  | part _ _ => simp
  | package id rev =>
    cases hr : resolvePackage s.evidence id rev <;> simp [hr, hinv]

/-- `coverageGap` pins `some .reachability` when no reachability analysis matches `(scope, g)`. -/
theorem coverageGap_no_reachability (s : Setup) (d : GuaranteeDecl)
    (h : s.reachability.filter (fun x => x.scope == d.scope && x.guarantee == d.guarantee) = []) :
    coverageGap s d = some .reachability := by
  simp [coverageGap, h]

/-- `coverageGap` pins `some .competingAnalyses` when two or more reachability analyses match. -/
theorem coverageGap_competingAnalyses (s : Setup) (d : GuaranteeDecl)
    (x₁ x₂ : Reachability) (rest : List Reachability)
    (h : s.reachability.filter (fun x => x.scope == d.scope && x.guarantee == d.guarantee) =
      x₁ :: x₂ :: rest) :
    coverageGap s d = some .competingAnalyses := by
  simp [coverageGap, h]

/-- `coverageGap` pins `some .roots` when the unique matching reachability has empty `roots`. -/
theorem coverageGap_empty_roots (s : Setup) (d : GuaranteeDecl) (x : Reachability)
    (h : s.reachability.filter (fun y => y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (hr : x.roots = []) :
    coverageGap s d = some .roots := by
  simp [coverageGap, h, hr]

/-- `coverageGap` pins `some (.message x.message d.message)` when roots are nonempty and the
declared message differs from the analyzed message. -/
theorem coverageGap_message_mismatch (s : Setup) (d : GuaranteeDecl) (x : Reachability)
    (r₀ : Nat) (rs : List Nat)
    (h : s.reachability.filter (fun y => y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (hr : x.roots = r₀ :: rs) (hm : d.message ≠ some x.message) :
    coverageGap s d = some (.message x.message d.message) := by
  simp [coverageGap, h, hr, hm]

/-- `coverageGap` returns `none` when the single-operation analysis matches `d` and is bound. -/
theorem coverageGap_none_singleton (s : Setup) (d : GuaranteeDecl) (x : Reachability) (op : Nat)
    (h : s.reachability.filter (fun y => y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (hroots : x.roots = [op]) (hreached : x.reached = [op])
    (hcov : d.covered = some [op]) (hclo : d.closure = some [op])
    (hmsg : d.message = some x.message) (hb : operationBound s d x.message op = true) :
    coverageGap s d = none := by
  simp [coverageGap, h, hroots, hreached, hcov, hclo, hmsg, hb]

/-- `evidenceGap` pins `some .record` when earlier checks pass and `evidence` or `configuration`
is omitted. -/
theorem evidenceGap_missing_record (s : Setup) (d : GuaranteeDecl)
    (hch : choiceGap s d = none) (hdep : dependencyGap s d.scope d.guarantee = none)
    (hcmp : componentGap s d = none)
    (hmiss : d.evidence = none ∨ d.configuration = none) :
    evidenceGap s d = some .record := by
  rcases hmiss with hev | hcfg
  · simp [evidenceGap, hch, hdep, hcmp, hev]
  · simp [evidenceGap, hch, hdep, hcmp, hcfg]

/-- `evidenceGap` pins `some .context` when earlier checks pass and runnable contexts are empty. -/
theorem evidenceGap_missing_context (s : Setup) (d : GuaranteeDecl) (ev cfg : Source)
    (hch : choiceGap s d = none) (hdep : dependencyGap s d.scope d.guarantee = none)
    (hcmp : componentGap s d = none)
    (hev : d.evidence = some ev) (hcfg : d.configuration = some cfg)
    (hcov : coverageGap s d = none) (hctx : scopeContexts s d.scope = []) :
    evidenceGap s d = some .context := by
  simp [evidenceGap, hch, hdep, hcmp, hev, hcfg, hcov, hctx]

/-- `evidenceGap` pins `some .compatibility` when contexts are covered but compatibility fails. -/
theorem evidenceGap_missing_compatibility (s : Setup) (d : GuaranteeDecl) (ev cfg : Source)
    (c : Nat) (cs : List Nat)
    (hch : choiceGap s d = none) (hdep : dependencyGap s d.scope d.guarantee = none)
    (hcmp : componentGap s d = none)
    (hev : d.evidence = some ev) (hcfg : d.configuration = some cfg)
    (hcov : coverageGap s d = none) (hctx : scopeContexts s d.scope = c :: cs)
    (hall : (c :: cs).all (d.contexts.getD []).contains = true)
    (hcompat : packageCompatCovered s.evidence cfg (scopeParts s d.scope)
      ((c :: cs) ++ d.contexts.getD []) = false) :
    evidenceGap s d = some .compatibility := by
  simp only [List.cons_append] at hcompat
  simp [evidenceGap, hch, hdep, hcmp, hev, hcfg, hcov, hctx, hall, hcompat]

/-- `evidenceGap` returns `none` when all prerequisite, coverage, context, and compatibility
checks succeed. -/
theorem evidenceGap_none_when_complete (s : Setup) (d : GuaranteeDecl) (ev cfg : Source)
    (c : Nat) (cs : List Nat)
    (hch : choiceGap s d = none) (hdep : dependencyGap s d.scope d.guarantee = none)
    (hcmp : componentGap s d = none)
    (hev : d.evidence = some ev) (hcfg : d.configuration = some cfg)
    (hcov : coverageGap s d = none) (hctx : scopeContexts s d.scope = c :: cs)
    (hall : (c :: cs).all (d.contexts.getD []).contains = true)
    (hcompat : packageCompatCovered s.evidence cfg (scopeParts s d.scope)
      ((c :: cs) ++ d.contexts.getD []) = true) :
    evidenceGap s d = none := by
  simp only [List.cons_append] at hcompat
  simp [evidenceGap, hch, hdep, hcmp, hev, hcfg, hcov, hctx, hall, hcompat]

/-- Pair eta law for `PackageRequest`. -/
theorem packageRequest_pair_eta : ∀ req : PackageRequest, (req.1, req.2) = req := fun _ => rfl

/-- Helper-scoped `PackageRequest` values target `Subject.setup`. -/
theorem packageRequest_helper_subject :
    ∀ (id : Nat) (rev : Option (Nat × Nat)),
      (packageTarget none ((.helper id, rev) : PackageRequest)).subject = .setup :=
  fun _ _ => rfl

/-- Route-scoped `PackageRequest` values target `Subject.route rid`. -/
theorem packageRequest_route_subject :
    ∀ (ep rid : Nat) (rev : Option (Nat × Nat)),
      (packageTarget (some ep) ((.route rid, rev) : PackageRequest)).subject = .route rid :=
  fun _ _ _ => rfl

/-- An omitted-revision helper `PackageRequest` classifies as `.missing`. -/
theorem packageRequest_helper_none_missing :
    ∀ (e : Evidence) (id : Nat),
      (classifyCombination e ((.helper id, none) : PackageRequest)).authority = .missing :=
  fun _ _ => rfl

/-- When a route cites no packages, `routeRequests` produces `[(.route r.routeId, none)]`. -/
theorem routeRequests_empty_cited (r : Route) (h : citedPackages r = []) :
    routeRequests r = [(.route r.routeId, none)] := by
  simp [routeRequests, h]

/-- When a route cites packages `p :: ps`, `routeRequests` maps each to
`(.route r.routeId, some _)`. -/
theorem routeRequests_nonempty_cited (r : Route) (p : Nat × Nat) (ps : List (Nat × Nat))
    (h : citedPackages r = p :: ps) :
    routeRequests r = (p :: ps).map fun x => (.route r.routeId, some x) := by
  simp [routeRequests, h]

/-- `routeRequests` is always nonempty for every route. -/
theorem routeRequests_nonempty (r : Route) : routeRequests r ≠ [] := by
  unfold routeRequests
  cases citedPackages r <;> simp

/-- Every request in `routeRequests r` has scope `.route r.routeId`. -/
theorem routeRequests_scope_eq (r : Route) (req : PackageRequest) (h : req ∈ routeRequests r) :
    req.1 = .route r.routeId := by
  unfold routeRequests at h
  cases hc : citedPackages r with
  | nil =>
    simp [hc] at h
    rw [h]
  | cons p ps =>
    simp only [hc, List.mem_map] at h
    rcases h with ⟨x, _, hx⟩
    rw [← hx]

/-- `combinations` is empty when both `s.routes` and `helperRequests s` are empty. -/
theorem combinations_empty (s : Setup) (hr : s.routes = []) (hh : helperRequests s = []) :
    combinations s = [] := by
  simp [combinations, hr, hh]

/-- Every request from any route in `s.routes` belongs to `combinations s`. -/
theorem combinations_route_mem (s : Setup) (r : Route) (req : PackageRequest)
    (hr : r ∈ s.routes) (hreq : req ∈ routeRequests r) :
    req ∈ combinations s := by
  simp only [combinations, List.mem_append, List.mem_eraseDups, List.mem_flatMap]
  exact Or.inl ⟨r, hr, hreq⟩

/-- Every helper request belongs to `combinations s`. -/
theorem combinations_helper_mem (s : Setup) (req : PackageRequest)
    (hreq : req ∈ helperRequests s) :
    req ∈ combinations s := by
  simp only [combinations, List.mem_append]
  exact Or.inr hreq

/-- With no routes, `combinations s` equals `helperRequests s`. -/
theorem combinations_no_routes (s : Setup) (hr : s.routes = []) :
    combinations s = helperRequests s := by
  simp [combinations, hr]

/-- `helperRecord` is `false` for a missing helper selection (`(.helper id, none)`). -/
theorem helperRecord_missing_false (s : Setup) (id : Nat) :
    helperRecord s (.helper id, none) = false := by
  simp [helperRecord, classifyCombination]

/-- `helperRecord` is `false` for a uniquely resolved `.gap` package. -/
theorem helperRecord_gap_false (s : Setup) (sc : GuaranteeScope) (id rev : Nat)
    (row : PackageRow)
    (hres : resolvePackage s.evidence id rev = .unique row)
    (hgap : row.authority = some .gap) :
    helperRecord s (sc, some (id, rev)) = false := by
  simp [helperRecord, classifyCombination, hres, PackageResolution.unoffered, hgap]

/-- `helperRecord` is `true` for a uniquely resolved `.supported` package. -/
theorem helperRecord_supported_true (s : Setup) (sc : GuaranteeScope) (id rev : Nat)
    (row : PackageRow)
    (hres : resolvePackage s.evidence id rev = .unique row)
    (hsup : row.authority = some .supported) :
    helperRecord s (sc, some (id, rev)) = true := by
  simp [helperRecord, classifyCombination, hres, PackageResolution.unoffered,
    PackageRow.classify, hsup]

/-- `helperRecord` is `true` for an `.ambiguous` package resolution (which classifies as
`.unauthorized`, distinct from `.gap` and `.missing`). -/
theorem helperRecord_ambiguous_true (s : Setup) (sc : GuaranteeScope) (id rev : Nat)
    (hres : resolvePackage s.evidence id rev = .ambiguous) :
    helperRecord s (sc, some (id, rev)) = true := by
  simp [helperRecord, classifyCombination, hres, PackageResolution.unoffered]

/-- `ScopeField.ambiguousValue` is `true` on `.ambiguous`. -/
theorem scopeField_ambiguousValue_ambiguous {α : Type} :
    ScopeField.ambiguousValue (α := α) .ambiguous = true := rfl

/-- `ScopeField.ambiguousValue` is `false` on `.missing`. -/
theorem scopeField_ambiguousValue_missing {α : Type} :
    ScopeField.ambiguousValue (α := α) .missing = false := rfl

/-- `ScopeField.ambiguousValue` is `false` on every `.verbatim v`. -/
theorem scopeField_ambiguousValue_verbatim {α : Type} (v : α) :
    ScopeField.ambiguousValue (.verbatim v) = false := rfl

/-- Exact characterization of `ScopeField.ambiguousValue f = true`. -/
theorem scopeField_ambiguousValue_eq_true_iff {α : Type} (f : ScopeField α) :
    ScopeField.ambiguousValue f = true ↔ f = .ambiguous := by
  cases f <;> simp [ScopeField.ambiguousValue]

/-- `ScopeField.missingValue` is `true` on `.missing` for any blankness predicate. -/
theorem scopeField_missingValue_missing {α : Type} (blank : α → Bool) :
    ScopeField.missingValue blank .missing = true := rfl

/-- `ScopeField.missingValue` is `false` on `.ambiguous` for any blankness predicate. -/
theorem scopeField_missingValue_ambiguous {α : Type} (blank : α → Bool) :
    ScopeField.missingValue blank .ambiguous = false := rfl

/-- `ScopeField.missingValue` is `true` on `.verbatim x` whenever `blank x = true`. -/
theorem scopeField_missingValue_verbatim_blank {α : Type} (blank : α → Bool) (x : α)
    (h : blank x = true) :
    ScopeField.missingValue blank (.verbatim x) = true := by
  simp [ScopeField.missingValue, h]

/-- `ScopeField.missingValue` is `false` on `.verbatim x` whenever `blank x = false`. -/
theorem scopeField_missingValue_verbatim_nonblank {α : Type} (blank : α → Bool) (x : α)
    (h : blank x = false) :
    ScopeField.missingValue blank (.verbatim x) = false := by
  simp [ScopeField.missingValue, h]

/-- `scopeRules` contains exactly two policy rules. -/
theorem scopeRules_length : scopeRules.length = 2 := rfl

/-- `scopeRules` contains the missing-dimension rule identifier. -/
theorem scopeRules_missing_mem :
    "req~ssr-strict-rule-policy-conflict~2" ∈ scopeRules := by
  simp [scopeRules]

/-- `scopeRules` contains the ambiguous-scope rule identifier. -/
theorem scopeRules_ambiguous_mem :
    "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2" ∈ scopeRules := by
  simp [scopeRules]

/-- `scopeRules` has no duplicate rule identifiers. -/
theorem scopeRules_nodup : scopeRules.Nodup := by
  simp [scopeRules]

/-- Running an `AdmissionCheck` whose prerequisite returns `false` always returns `none`. -/
theorem admissionCheck_run_false :
    ∀ (k : CheckKey) (f : Unit → Option Finding),
      runAdmission ((k, fun _ => false, f) : AdmissionCheck) = none :=
  fun _ _ => rfl

/-- Running an `AdmissionCheck` whose prerequisite returns `true` invokes its body. -/
theorem admissionCheck_run_true :
    ∀ (k : CheckKey) (f : Unit → Option Finding),
      runAdmission ((k, fun _ => true, f) : AdmissionCheck) = f () :=
  fun _ _ => rfl

/-- Projecting `.1` from an `AdmissionCheck` returns its `CheckKey`. -/
theorem admissionCheck_key_fst :
    ∀ (k : CheckKey) (p : Unit → Bool) (f : Unit → Option Finding),
      ((k, p, f) : AdmissionCheck).1 = k :=
  fun _ _ _ => rfl

/-- Any `AdmissionCheck` returning `some f` had its prerequisite return `true` and its body
return `some f`. -/
theorem admissionCheck_run_some_implies :
    ∀ (t : AdmissionCheck) (f : Finding),
      runAdmission t = some f → t.2.1 () = true ∧ t.2.2 () = some f := by
  intro t f h
  unfold runAdmission at h
  cases hp : t.2.1 () with
  | false => simp [hp] at h
  | true =>
    simp [hp] at h
    exact ⟨rfl, h⟩

/-- `evidenceReady` is `false` when no unique `helperPackage` is selected. -/
theorem evidenceReady_none_false (s : Setup) (id : Nat) (h : helperPackage s id = none) :
    evidenceReady s id = false := by
  simp [evidenceReady, h]

/-- `evidenceReady` is `false` when `helperPackage` selects a `.part` instead of a `.package`. -/
theorem evidenceReady_part_false (s : Setup) (id pid rev : Nat)
    (h : helperPackage s id = some (.part pid rev)) :
    evidenceReady s id = false := by
  simp [evidenceReady, h, releaserBound]

/-- `evidenceReady` is `true` when `helperPackage` selects a uniquely resolved `.supported`
package. -/
theorem evidenceReady_supported_true (s : Setup) (id pid rev : Nat) (row : PackageRow)
    (h : helperPackage s id = some (.package pid rev))
    (hres : resolvePackage s.evidence pid rev = .unique row)
    (hsup : row.authority = some .supported) :
    evidenceReady s id = true := by
  simp [evidenceReady, h, releaserBound, hres, hsup, Authority.valid]

/-- `evidenceReady` is `false` when the selected package disclosure is `.missing`. -/
theorem evidenceReady_missing_package_false (s : Setup) (id pid rev : Nat)
    (h : helperPackage s id = some (.package pid rev))
    (hres : resolvePackage s.evidence pid rev = .missing) :
    evidenceReady s id = false := by
  simp [evidenceReady, h, releaserBound, hres]

/-- `namedRefusal` always preserves the subject of the error pair. -/
theorem namedRefusal_preserves_subject (s : Setup) (err : Subject × Cause) :
    (namedRefusal s err).1 = err.1 := by
  rcases err with ⟨sub, c⟩
  cases c with
  | endingPath rid k =>
    unfold namedRefusal
    dsimp only
    cases (buildFindings s).find? (fun f =>
      f.rule == "req~ssr-strict-rule-ending-path~2" && dispatch s.mode f == some sub) <;> rfl
  | _ => rfl

/-- `namedRefusal` leaves any non-`endingPath` cause unchanged. -/
theorem namedRefusal_non_endingPath (s : Setup) (sub : Subject) (c : Cause)
    (h : ∀ rid k, c ≠ .endingPath rid k) :
    namedRefusal s (sub, c) = (sub, c) := by
  cases c with
  | endingPath rid k => exact absurd rfl (h rid k)
  | _ => rfl

/-- In `Mode.off`, `namedRefusal` never replaces an `endingPath` refusal with a policy finding. -/
theorem namedRefusal_endingPath_off_unchanged (s : Setup) (sub : Subject) (rid k : Nat)
    (hoff : s.mode = .off) :
    namedRefusal s (sub, .endingPath rid k) = (sub, .endingPath rid k) := by
  have hfind : ((buildFindings s).find? fun f =>
      f.rule == "req~ssr-strict-rule-ending-path~2" && dispatch s.mode f == some sub) = none := by
    rw [List.find?_eq_none]
    intro f _
    simp [hoff, dispatch]
  simp [namedRefusal, hfind]

/-- When an enforcing `endingPath` finding matches `sub`, `namedRefusal` replaces `.endingPath`
with `.policy f`. -/
theorem namedRefusal_endingPath_replaces_with_policy (s : Setup) (sub : Subject) (rid k : Nat)
    (f : Finding)
    (hfind : (buildFindings s).find? (fun x =>
      x.rule == "req~ssr-strict-rule-ending-path~2" && dispatch s.mode x == some sub) = some f) :
    namedRefusal s (sub, .endingPath rid k) = (sub, .policy f) := by
  simp [namedRefusal, hfind]

/-- When no matching enforcing `endingPath` finding exists, `namedRefusal` retains `.endingPath`. -/
theorem namedRefusal_endingPath_no_finding (s : Setup) (sub : Subject) (rid k : Nat)
    (hfind : (buildFindings s).find? (fun x =>
      x.rule == "req~ssr-strict-rule-ending-path~2" && dispatch s.mode x == some sub) = none) :
    namedRefusal s (sub, .endingPath rid k) = (sub, .endingPath rid k) := by
  simp [namedRefusal, hfind]

/-- `boundaries` carries all 11 independent observation-limit entries. -/
theorem boundaries_length : boundaries.length = 11 := rfl

/-- All 11 boundary SIDs in `boundaries` are distinct. -/
theorem boundaries_keys_nodup : (boundaries.map Prod.fst).Nodup := by
  simp [boundaries]

/-- Every boundary statement in `boundaries` is non-empty. -/
theorem boundaries_nonempty_statements :
    ∀ b ∈ boundaries, b.2 ≠ "" := by
  intro b hb
  simp only [boundaries, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- Every boundary citation in `boundaries` appears in `basicDuties`. -/
theorem boundaries_in_basicDuties :
    ∀ b ∈ boundaries, b.1 ∈ basicDuties := by
  intro b hb
  simp only [basicDuties, List.mem_append, List.mem_map]
  exact Or.inr ⟨b, hb, rfl⟩

/-- `packageRules` has exactly 3 package-validation rules. -/
theorem packageRules_length : packageRules.length = 3 := rfl

/-- `packageRules` contains the unoffered-package rule. -/
theorem packageRules_unoffered_mem :
    "req~ssr-strict-rule-package-unoffered~1" ∈ packageRules := by
  simp [packageRules]

/-- `packageRules` contains the missing-releaser rule. -/
theorem packageRules_releaser_mem :
    "req~ssr-strict-rule-package-releaser-missing~1" ∈ packageRules := by
  simp [packageRules]

/-- `packageRules` contains the missing-compatibility rule. -/
theorem packageRules_compat_mem :
    "req~ssr-strict-rule-package-compat-missing~1" ∈ packageRules := by
  simp [packageRules]

/-- Every route always includes the three core failure/deviation rules plus `membershipRule` and
`useRule` in `routeRules`. -/
theorem routeRules_base_mem (s : Setup) (r : Route) :
    "req~ssr-strict-known-failure-refused~1" ∈ routeRules s r ∧
      "req~ssr-strict-deviation-refused~2" ∈ routeRules s r ∧
      "req~ssr-strict-known-failure-scope-no-unproved-exclusion~1" ∈ routeRules s r ∧
      membershipRule ∈ routeRules s r ∧ useRule ∈ routeRules s r := by
  cases hu : r.uses with
  | nil => simp [routeRules, hu]
  | cons u us => simp [routeRules, hu, siteRules]

/-- A route with nonempty `uses` includes every rule in `siteRules`. -/
theorem routeRules_nonempty_uses_siteRules (s : Setup) (r : Route) (u : UseSite)
    (us : List UseSite) (hu : r.uses = u :: us) (rule : String) (hrule : rule ∈ siteRules) :
    rule ∈ routeRules s r := by
  simp only [routeRules, hu, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hrule)))

/-- An owned effective route includes `"req~ssr-strict-rule-ending-path~2"` in `routeRules`. -/
theorem routeRules_owns_endingPath (s : Setup) (r : Route)
    (howns : (effectiveRoute r s.evidence).owns = true) :
    "req~ssr-strict-rule-ending-path~2" ∈ routeRules s r := by
  simp [routeRules, howns]

/-- A route with a declared `budget` includes `budgetRule s.mode` in `routeRules`. -/
theorem routeRules_budget_mem (s : Setup) (r : Route) (b : Nat) (hb : r.budget = some b) :
    budgetRule s.mode ∈ routeRules s r := by
  simp [routeRules, hb]

/-- On a non-QM transport with a non-detector route, `routeRules` includes the report-mode or
refusal-mode neither-ASIL rule according to `s.mode`. -/
theorem routeRules_non_qm_non_detector (s : Setup) (r : Route)
    (hlev : transportLevel s.evidence.level ≠ .qm)
    (hdet : isDetector s.routes r.routeId = false) :
    (s.mode = .report → "req~ssr-qos-neither-asil-reported~2" ∈ routeRules s r) ∧
      (s.mode ≠ .report → "req~ssr-qos-neither-asil-refused~2" ∈ routeRules s r) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · simp [routeRules, hlev, hdet, hm]
  · simp [routeRules, hlev, hdet, hm]

/-- `packageTarget` on a route scope sets `subject = .route rid`. -/
theorem packageTarget_route (ep : Option Nat) (rid : Nat) (rev : Option (Nat × Nat)) :
    packageTarget ep (.route rid, rev) = ⟨.route rid, .package ep (.route rid) rev⟩ := rfl

/-- `packageTarget` on a helper scope sets `subject = .setup`. -/
theorem packageTarget_helper (ep : Option Nat) (hid : Nat) (rev : Option (Nat × Nat)) :
    packageTarget ep (.helper hid, rev) = ⟨.setup, .package ep (.helper hid) rev⟩ := rfl

/-- `packageTarget` projects `req.1.subject` as the `CheckTarget.subject`. -/
theorem packageTarget_subject (ep : Option Nat) (req : PackageRequest) :
    (packageTarget ep req).subject = req.1.subject := rfl

/-- `packageTarget` projects `.package ep req.1 req.2` as the `CheckTarget.input`. -/
theorem packageTarget_input (ep : Option Nat) (req : PackageRequest) :
    (packageTarget ep req).input = .package ep req.1 req.2 := rfl

/-- `packageTargets` is empty when both `helperRequests s` and `s.routes` are empty. -/
theorem packageTargets_empty (s : Setup) (hh : helperRequests s = []) (hr : s.routes = []) :
    packageTargets s = [] := by
  simp [packageTargets, hh, hr]

/-- Every helper request maps to a target in `packageTargets s`. -/
theorem packageTargets_helper_mem (s : Setup) (req : PackageRequest)
    (h : req ∈ helperRequests s) :
    packageTarget none req ∈ packageTargets s := by
  simp only [packageTargets, List.mem_append, List.mem_map]
  exact Or.inl ⟨req, h, rfl⟩

/-- Every request of an assured route in `s.routes` appears in `packageTargets s`. -/
theorem packageTargets_route_assured_mem (s : Setup) (r : Route) (lv : SafetyLevel)
    (req : PackageRequest) (hr : r ∈ s.routes) (ha : r.assurance = some lv)
    (hreq : req ∈ routeRequests r) :
    packageTarget (some r.key) req ∈ packageTargets s := by
  simp only [packageTargets, List.mem_append, List.mem_flatMap]
  right
  refine ⟨r, hr, ?_⟩
  simp only [ha, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, List.mem_map]
  exact ⟨req, hreq, rfl⟩

/-- An unassured route with no cited packages contributes no entry to `packageTargets s`. -/
theorem packageTargets_route_unassured_uncited_skipped (s : Setup) (r : Route)
    (hh : helperRequests s = []) (hr : s.routes = [r])
    (ha : r.assurance = none) (hc : citedPackages r = []) :
    packageTargets s = [] := by
  simp [packageTargets, hh, hr, ha, hc]

/-- `packageInputs` is empty whenever `t` is not in `packageTargets s`. -/
theorem packageInputs_not_in_targets (s : Setup) (t : CheckTarget)
    (h : t ∉ packageTargets s) :
    packageInputs s t = [] := by
  simp [packageInputs, h]

/-- `packageInputs` is always empty for a `.whole` check target. -/
theorem packageInputs_whole_nil (s : Setup) (t : CheckTarget) (h : t.input = .whole) :
    packageInputs s t = [] := by
  unfold packageInputs
  split
  · rfl
  · simp [h]

/-- For a target `t ∈ packageTargets s` with `.package ep sc req`, `packageInputs` returns
`[(sc, req)]`. -/
theorem packageInputs_package_mem (s : Setup) (t : CheckTarget) (ep : Option Nat)
    (sc : GuaranteeScope) (req : Option (Nat × Nat))
    (hmem : t ∈ packageTargets s) (hin : t.input = .package ep sc req) :
    packageInputs s t = [(sc, req)] := by
  simp [packageInputs, hmem, hin]

/-- `packageInputs` always has length at most `1`. -/
theorem packageInputs_length_le_one (s : Setup) (t : CheckTarget) :
    (packageInputs s t).length ≤ 1 := by
  unfold packageInputs
  split
  · simp
  · cases t.input <;> simp

/-- `packageReady` is `true` for any rule outside `packageRules`. -/
theorem packageReady_non_packageRule_true (s : Setup) (k : CheckKey)
    (h : k.2 ∉ packageRules) :
    packageReady s k = true := by
  simp [packageReady, h]

/-- `packageReady` is `false` for any package rule when `packageInputs s k.1 = []`. -/
theorem packageReady_empty_inputs_false (s : Setup) (k : CheckKey)
    (hrule : k.2 ∈ packageRules) (hin : packageInputs s k.1 = []) :
    packageReady s k = false := by
  simp [packageReady, hrule, hin]

/-- For a route-scoped target in `packageTargets s`, the unoffered-package rule is ready. -/
theorem packageReady_unoffered_route_true (s : Setup) (t : CheckTarget)
    (ep : Option Nat) (rid : Nat) (sc : GuaranteeScope) (req : Option (Nat × Nat))
    (hmem : t ∈ packageTargets s) (hsub : t.subject = .route rid)
    (hin : t.input = .package ep sc req) :
    packageReady s (t, "req~ssr-strict-rule-package-unoffered~1") = true := by
  have hpi := packageInputs_package_mem s t ep sc req hmem hin
  simp [packageReady, packageRules, hpi, hsub]

/-- For the missing-releaser rule, an omitted package revision (`none`) makes `packageReady`
false. -/
theorem packageReady_missing_pkg_false (s : Setup) (t : CheckTarget)
    (ep : Option Nat) (sc : GuaranteeScope)
    (hmem : t ∈ packageTargets s) (hin : t.input = .package ep sc none) :
    packageReady s (t, "req~ssr-strict-rule-package-releaser-missing~1") = false := by
  have hpi := packageInputs_package_mem s t ep sc none hmem hin
  simp [packageReady, packageRules, hpi]

/-- For any package rule on a route target with a uniquely resolved package revision,
`packageReady` is `true`. -/
theorem packageReady_unique_route_true (s : Setup) (t : CheckTarget) (rule : String)
    (ep : Option Nat) (rid id rev : Nat) (sc : GuaranteeScope) (row : PackageRow)
    (hrule : rule ∈ packageRules) (hmem : t ∈ packageTargets s)
    (hsub : t.subject = .route rid) (hin : t.input = .package ep sc (some (id, rev)))
    (hres : resolvePackage s.evidence id rev = .unique row) :
    packageReady s (t, rule) = true := by
  have hpi := packageInputs_package_mem s t ep sc (some (id, rev)) hmem hin
  simp [packageReady, hrule, hpi, hres, hsub]

/-- `groupCitations` begins with `"req~ssr-strict-rule-setup-alive~3"`. -/
theorem groupCitations_head :
    groupCitations.head? = some "req~ssr-strict-rule-setup-alive~3" := rfl

/-- `groupCitations` has length `basicDuties.length + 1`. -/
theorem groupCitations_length :
    groupCitations.length = basicDuties.length + 1 := rfl

/-- `"req~ssr-strict-rule-setup-alive~3"` always belongs to `groupCitations`. -/
theorem groupCitations_alive_mem :
    "req~ssr-strict-rule-setup-alive~3" ∈ groupCitations := List.mem_cons_self

/-- Every duty in `basicDuties` belongs to `groupCitations`. -/
theorem groupCitations_basicDuties_subset (d : String) (h : d ∈ basicDuties) :
    d ∈ groupCitations := List.mem_cons_of_mem _ h

/-- `enterGroup` refuses duplicate return-inventory IDs with `preflight = some .duplicateKey`. -/
theorem enterGroup_duplicateKey (g : GroupCall) (hoff : g.mode = .off)
    (hdup : ¬ g.inventory.Nodup) :
    enterGroup g = ⟨[], false, some .duplicateKey, none⟩ := by
  simp [enterGroup, hoff, hdup]

/-- In active modes, `enterGroup` refuses any group capacity strictly below
`requiredGroupCapacity g` with `preflight = some .storage`. -/
theorem enterGroup_storage_shortage (g : GroupCall) (hact : g.mode ≠ .off)
    (hcap : g.capacity < requiredGroupCapacity g) :
    enterGroup g = ⟨[], false, some .storage, none⟩ := by
  simp [enterGroup, hact, hcap]

/-- With unique inventory and sufficient capacity (e.g. `Mode.off`), any member whose mode
differs from `g.mode` pins `enterGroup` preflight to `some .capability`. -/
theorem enterGroup_mode_mismatch_capability (g : GroupCall) (m : GroupMember)
    (hoff : g.mode = .off) (hnodup : g.inventory.Nodup)
    (hm : m ∈ g.members) (hne : m.setup.mode ≠ g.mode) :
    enterGroup g = ⟨[], false, some .capability, none⟩ := by
  have hany : (g.members.any fun x => x.setup.mode != .off) = true := by
    rw [List.any_eq_true]
    exact ⟨m, hm, by simp [← hoff, hne]⟩
  simp only [enterGroup, hoff, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
    ite_false, hnodup, decide_true, Bool.not_true, hany, ite_true]

/-- When all preflight checks pass in `Mode.off`, `enterGroup` runs `finalizeGroup`. -/
theorem enterGroup_off_valid_finalizes (g : GroupCall) (hoff : g.mode = .off)
    (hnodup : g.inventory.Nodup) (hall : ∀ m ∈ g.members, m.setup.mode = .off) :
    enterGroup g = finalizeGroup g (runMembers true g.members) := by
  have hany : (g.members.any fun x => x.setup.mode != .off) = false := by
    rw [List.any_eq_false]
    intro x hx
    simp [hall x hx]
  simp only [enterGroup, hoff, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
    ite_false, hnodup, decide_true, Bool.not_true, hany]

/-- `GroupCall.lockConflict` is `false` for a group with no members. -/
theorem groupCall_lockConflict_nil_false (g : GroupCall) (h : g.members = []) :
    GroupCall.lockConflict g = false := by
  simp [GroupCall.lockConflict, h]

/-- `GroupCall.lockConflict` is `true` whenever any member has `strictLockConflict`. -/
theorem groupCall_lockConflict_true_of_member (g : GroupCall) (m : GroupMember)
    (hm : m ∈ g.members) (hconf : strictLockConflict m.setup = true) :
    GroupCall.lockConflict g = true := by
  unfold GroupCall.lockConflict
  rw [List.any_eq_true]
  exact ⟨m, hm, hconf⟩

/-- `GroupCall.lockConflict` is `false` when every member is unlocked (`locked = false`). -/
theorem groupCall_lockConflict_false_of_all_unlocked (g : GroupCall)
    (hall : ∀ m ∈ g.members, m.setup.locked = false) :
    GroupCall.lockConflict g = false := by
  unfold GroupCall.lockConflict
  rw [List.any_eq_false]
  intro m hm
  simp [strictLockConflict, hall m hm]

/-- `GroupCall.lockConflict` is `false` when every member selects `Mode.locked`. -/
theorem groupCall_lockConflict_false_of_all_locked_mode (g : GroupCall)
    (hall : ∀ m ∈ g.members, m.setup.mode = .locked) :
    GroupCall.lockConflict g = false := by
  unfold GroupCall.lockConflict
  rw [List.any_eq_false]
  intro m hm
  simp [strictLockConflict, hall m hm, selectMode]

/-- `groupDispositions` is empty when `r.outcomes` is empty. -/
theorem groupDispositions_empty_outcomes (g : GroupCall) (r : GroupResult)
    (h : r.outcomes = []) :
    groupDispositions g r = [] := by
  simp [groupDispositions, h]

/-- `groupDispositions` is empty when no outcome in `r.outcomes` was attempted. -/
theorem groupDispositions_unattempted_skipped (g : GroupCall) (r : GroupResult)
    (h : ∀ o ∈ r.outcomes, o.attempted = false) :
    groupDispositions g r = [] := by
  unfold groupDispositions
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  simp [h o ho]

/-- For a singleton attempted outcome matching the sole member `m`, `groupDispositions` records
`[(m.id, memberDispositions m)]`. -/
theorem groupDispositions_singleton_attempted (g : GroupCall) (r : GroupResult)
    (m : GroupMember) (o : GroupOutcome)
    (hm : g.members = [m]) (ho : r.outcomes = [o])
    (hatt : o.attempted = true) (hid : o.id = m.id) :
    groupDispositions g r = [(m.id, memberDispositions m)] := by
  simp [groupDispositions, hm, ho, hatt, hid]

/-- An outcome whose `id` is absent from `g.members` produces no disposition entry. -/
theorem groupDispositions_missing_member_skipped (g : GroupCall) (r : GroupResult)
    (o : GroupOutcome) (hm : g.members = []) (ho : r.outcomes = [o]) :
    groupDispositions g r = [] := by
  simp [groupDispositions, hm, ho]

/-- The first projection of `enterGroupDisposed g` is always `enterGroupLocked g`. -/
theorem enterGroupDisposed_fst (g : GroupCall) :
    (enterGroupDisposed g).1 = enterGroupLocked g := rfl

/-- The second projection of `enterGroupDisposed g` is
`groupDispositions g (enterGroupLocked g)`. -/
theorem enterGroupDisposed_snd (g : GroupCall) :
    (enterGroupDisposed g).2 = groupDispositions g (enterGroupLocked g) := rfl

/-- A non-uniformly locked group is refused with `some .capability` and empty dispositions. -/
theorem enterGroupDisposed_nonuniform_refused (g : GroupCall) (h : g.lockUniform = false) :
    enterGroupDisposed g = (⟨[], false, some .capability, none⟩, []) := by
  simp [enterGroupDisposed, enterGroupLocked, h, groupDispositions]

/-- A uniformly locked group with a lock conflict is refused with `some (.policy strictLockFinding)`
and empty dispositions. -/
theorem enterGroupDisposed_lockConflict_refused (g : GroupCall)
    (hunif : g.lockUniform = true) (hconf : g.lockConflict = true) :
    enterGroupDisposed g = (⟨[], false, some (.policy strictLockFinding), none⟩, []) := by
  simp [enterGroupDisposed, enterGroupLocked, hunif, hconf, groupDispositions]

/-! ## Wave 0D `P4-X8`: capacity and setup preparation under lock drift

`Locked` is selectable only on a locked image (`image_locked`). A setup that runs `Locked` but
whose own lock flag is unset has drifted from its image. The capacity preflight charged the
strict-lock row from the flag alone, so the drifted setup was sized one row below the
image-bound one. `requiredCapacity` now charges the row whenever the setup carries the lock or
runs `Locked`, and the whole preparation no longer depends on the drifted flag. -/

/-- A setup running `Locked` never has a strict-lock conflict, whatever its lock flag. -/
theorem strictLockConflict_locked_mode (s : Setup) (b : Bool) (h : s.mode = .locked) :
    strictLockConflict { s with locked := b } = false := by
  simp [strictLockConflict, h, selectMode]

/-- (`P4-X8`, off-by-one closed): for a setup running `Locked`, the capacity preflight is the
same whatever the lock flag says, so lock drift can no longer under-size it by one row. -/
theorem requiredCapacity_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    requiredCapacity { s with locked := b } = requiredCapacity s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- (`P4-X8`): the worst-case finding bound of a setup running `Locked` ignores the lock flag. -/
theorem findingBound_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    findingBound { s with locked := b } = findingBound s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- (`P4-X8`): setup preparation of a setup running `Locked` is the same whatever the lock flag
says: same builds, refusals, report, stored report and dispositions. Binding the flag to a
locked image therefore changes nothing for a setup that already runs `Locked`. -/
theorem prepare_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    prepare { s with locked := b } = prepare s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- (`P4-X8`): `requiredCapacity` charges the lock row as one additive summand, exactly `1` for a
locked setup or a setup running `Locked` and `0` otherwise, so a setup with neither is sized
exactly as before. -/
theorem requiredCapacity_lock_row (s : Setup) :
    requiredCapacity s =
      (6 + (helperEdges s).length + s.evidence.packages.length + (combinations s).length +
        s.evidence.issues.length + 4 * (guaranteeScopes s).length +
        2 * (2 * (plannedKeys s).length + (checklist s).length) + 7 * findingBound s +
        (2 * s.evidence.issues.length + s.evidence.acks.length) * (1 + s.routes.length) +
        7 * s.routes.length +
        (3 * s.routes.length * s.routes.length + 4 + 5 * s.routes.length + findingBound s +
          4 * (guaranteeScopes s).length + (helperRequests s).length)) +
        (if s.locked || s.mode == .locked then 1 else 0) ∧
    (s.locked = true ∨ s.mode = .locked →
        (if s.locked || s.mode == .locked then 1 else 0) = 1) ∧
      (s.locked = false ∧ s.mode ≠ .locked →
        (if s.locked || s.mode == .locked then 1 else 0) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold requiredCapacity
    dsimp only
    generalize (2 * s.evidence.issues.length + s.evidence.acks.length) * (1 + s.routes.length) = A
    generalize 3 * s.routes.length * s.routes.length = B
    omega
  · rintro (h | h) <;> simp [h]
  · rintro ⟨h, m⟩
    simp [h, m]

/-- (`P4-X8`, no build under a refused state): under a strict-lock conflict setup preparation
runs no route build in any mode and always refuses. -/
theorem prepare_lock_conflict_runs_nothing (s : Setup) (conflict : strictLockConflict s = true) :
    (prepare s).builds = [] ∧ (prepare s).errors ≠ [] := by
  refine ⟨?_, prepare_lock_refused s conflict⟩
  unfold prepare
  split
  · simp
  · split
    · rfl
    · simp [buildsFor, conflict]

/-- (`P4-X8`): binding a non-`Locked` deployment state to a locked image is a strict-lock
conflict, so the image-bound preparation runs no route build and refuses. -/
theorem prepare_image_bound_refuses (s : Setup) (i : Image) (lockedImage : i.locked = true)
    (nonLocked : s.mode ≠ .locked) :
    strictLockConflict { s with locked := i.locked } = true ∧
      (prepare { s with locked := i.locked }).builds = [] ∧
      (prepare { s with locked := i.locked }).errors ≠ [] := by
  have conflict : strictLockConflict { s with locked := i.locked } = true := by
    cases hm : s.mode <;> simp_all [strictLockConflict, selectMode]
  exact ⟨conflict, prepare_lock_conflict_runs_nothing _ conflict⟩

/-- (`P4-X8`): binding a setup to the lock of the image whose state it may run changes neither
its preparation nor its capacity. On a locked image the admitted state is `Locked`; on an
unlocked image a setup claiming no lock is already bound. -/
theorem prepare_image_bound (s : Setup) (i : Image) (allowed : imageMode i s.mode = true)
    (honest : i.locked = false → s.locked = false) :
    prepare { s with locked := i.locked } = prepare s ∧
      requiredCapacity { s with locked := i.locked } = requiredCapacity s := by
  cases hi : i.locked with
  | true =>
    have m := image_locked i s.mode hi allowed
    exact ⟨prepare_lock_drift s true m, requiredCapacity_lock_drift s true m⟩
  | false =>
    have same : ({ s with locked := false } : Setup) = s := by
      have hs := honest hi
      cases s
      simp only at hs
      simp [hs]
    rw [same]
    exact ⟨rfl, rfl⟩

/-! ### Build, release and route-rule guards (v0.8.0, HOLD-020 and HOLD-021) -/

/-- An embedded panic check without abort fails the build gate. -/
theorem buildGate_embedded_requires_abort (i : Image) (e : i.embedded = true)
    (a : i.abort = false) : buildGate i = false := by
  simp [buildGate, e, a]

/-- An unreviewed element build inventory fails the build gate, whatever the panic settings. -/
theorem buildGate_requires_element_review (i : Image)
    (h : reviewed i.element.baseline i.element.compiled i.element.buildReviews = false) :
    buildGate i = false := by
  simp [buildGate, h]

/-- The build gate holds exactly when an embedded check aborts and all three build
inventories are reviewed. -/
theorem buildGate_iff (i : Image) :
    buildGate i = true ↔ (i.embedded = true → i.abort = true) ∧
      reviewed i.element.baseline i.element.compiled i.element.buildReviews = true ∧
      reviewed i.wire.baseline i.wire.compiled i.wire.buildReviews = true ∧
      reviewed i.binding.baseline i.binding.compiled i.binding.buildReviews = true := by
  cases he : i.embedded <;> cases ha : i.abort <;> simp [buildGate, he, ha]

/-- Release requires overflow checking. -/
theorem releaseGate_requires_overflow_checks (i : Image) (ds : List Source)
    (h : i.overflowChecks = false) : releaseGate i ds = false := by
  simp [releaseGate, h]

/-- Release rejects a configured test hook. -/
theorem releaseGate_rejects_test_configuration (i : Image) (ds : List Source)
    (h : i.testConfigured = true) : releaseGate i ds = false := by
  simp [releaseGate, h]

/-- Release rejects an observed graph other than the declared one. -/
theorem releaseGate_rejects_other_graph (i : Image) (ds : List Source) (h : i.linked ≠ ds) :
    releaseGate i ds = false := by
  simp [releaseGate, h]

/-- Release requires the reviewed final wire inventory. -/
theorem releaseGate_requires_wire_release_review (i : Image) (ds : List Source)
    (h : reviewed i.wire.baseline i.wire.released i.wire.releaseReviews = false) :
    releaseGate i ds = false := by
  simp [releaseGate, h]

/-- A QM transport adds neither neither-ASIL rule, whatever the detector role. -/
theorem routeRules_qm_no_neither (s : Setup) (r : Route)
    (hq : transportLevel s.evidence.level = .qm) :
    "req~ssr-qos-neither-asil-refused~2" ∉ routeRules s r ∧
      "req~ssr-qos-neither-asil-reported~2" ∉ routeRules s r := by
  by_cases hu : r.uses = [] <;> by_cases hm : s.mode = .report <;>
    simp [routeRules, hq, siteRules, membershipRule, useRule, budgetRule, hu, hm]

/-- A detector route adds neither neither-ASIL rule, whatever the transport level. -/
theorem routeRules_detector_no_neither (s : Setup) (r : Route)
    (hd : isDetector s.routes r.routeId = true) :
    "req~ssr-qos-neither-asil-refused~2" ∉ routeRules s r ∧
      "req~ssr-qos-neither-asil-reported~2" ∉ routeRules s r := by
  by_cases hu : r.uses = [] <;> by_cases hm : s.mode = .report <;>
    simp [routeRules, hd, siteRules, membershipRule, useRule, budgetRule, hu, hm]

end UPProtocol.Safety
