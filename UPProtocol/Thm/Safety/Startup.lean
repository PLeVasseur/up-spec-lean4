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

/-! ## Stage 5 one-way entry and external-supervisor restart premise
(`req~ssr-mode-one-way~2`) -/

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

These regression cases include positive controls
and one concrete check per Stage 5 item. -/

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

/-! ## Dual-claim refusal completeness and enriched `advance` diagnostics
for route and provider failures -/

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

/-! ## Strict-build lock enforcement across entry points -/

/-- Unlocked builds never trigger a strict-build lock conflict, keeping unlocked setup and group
behavior invariant (`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem strict_lock_unlocked_invariant (s : Setup) (h : s.locked = false) :
    strictLockConflict s = false ∧ strictLockErrors s = [] := by
  simp [strictLockConflict, strictLockErrors, h]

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

/-! ## Refusal-path one-disposition-per-owned-resource duty, hardened
against duplicate identities and unlawful retention -/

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

/-! ## External-supervisor reset-domain
restart premise -/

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
`aou~seooc-whole-domain-restart~1`). -/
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
participant can never stand in for an omitted one (`aou~seooc-whole-domain-restart~1`).
-/
theorem restart_blocked_by_duplicate_participants (group : List Phase) (d : ResetDomain)
    (dup : ¬ (d.participants.map DomainParticipant.id).Nodup) :
    ¬ ∃ e : SupervisorDomainEnd group, e.domain = d := by
  rintro ⟨e, rfl⟩
  exact dup e.participantsUnique

/-- The supervisor's token history is never empty for a non-empty domain, so the fresh token
strictly exceeds at least one recorded handle and is never vacuously `0`, even when every member is
running or stopped (`req~ssr-mode-fresh-no-reuse-runtime-value~1`). -/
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
`req~ssr-mode-restart~1`). -/
theorem restart_refuses_prior_tokens (group : List Phase) (ended : SupervisorDomainEnd group)
    (t : Nat) (prior : t ∈ ended.domain.tokenHistory) (s : Setup) :
    ∀ p ∈ restartGroup group ended,
      advance p (.enter t s) = (p, some (advanceError none .setup .consumed)) := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  have ne : t ≠ ended.freshToken := Nat.ne_of_lt (ended.tokenFresh t prior)
  simp [advance, ne]

/-! ## Custom-platform contract-test evidence check -/

/-- Non-custom setups (`customPlatform = false`) produce zero custom-platform findings and retain
bit-identical `plannedKeys`, `transitionFindings`, `findingBound`, and `requiredCapacity`
independently of `customEvidence`, preserving `enterGroup` thresholds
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
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`). -/
theorem custom_platform_findings_iff (s : Setup) :
    customPlatformFindings s =
      if s.mode != .off && s.customPlatform && !s.customEvidence.any nonBlank then
        [customPlatformFinding] else [] := rfl

/-- Every whitespace-only evidence name, of any length (spaces, tabs, line breaks, ...), leaves
an active custom platform with the forbidden custom-platform finding, exactly as absent or empty
evidence does (`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`).
-/
theorem custom_platform_whitespace_evidence_flagged (s : Setup) (ev : String)
    (ws : ∀ c ∈ ev.toList, c.isWhitespace = true) (active : s.mode ≠ .off) :
    customPlatformFindings { s with customPlatform := true, customEvidence := some ev } =
      [customPlatformFinding] := by
  have blank := whitespace_not_nonBlank ev ws
  simp [customPlatformFindings, blank, active]

/-- Whitespace-only evidence refuses setup in `Enforce` and `Locked` exactly like missing evidence
(`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`).
-/
theorem custom_platform_whitespace_evidence_refused (s : Setup) (ev : String)
    (ws : ∀ c ∈ ev.toList, c.isWhitespace = true)
    (hMode : s.mode = .enforce ∨ s.mode = .locked) :
    (prepare { s with customPlatform := true, customEvidence := some ev }).errors ≠ [] :=
  (custom_platform_enforce_locked_refused
    { s with customPlatform := true, customEvidence := some ev }
    hMode rfl (by simp [whitespace_not_nonBlank ev ws])).2.2

/-! ## Clock-unreadability and provider-check identity & diagnosis -/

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

/-! ## Named `QoS` capability mismatch propagation -/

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

/-! ## Strict-lock report, image-lock and group seams -/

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
`req~ssr-strict-report-skipped-checks~1`). -/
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

/-- The setup helper never weakens an existing strict-build lock (`req~ssr-strict-lock~1`).
-/
theorem withSelection_locked {locked : Bool} (s : Setup) (sel : Selection locked) :
    (s.withSelection sel).locked = (s.locked || locked) := rfl

/-- Re-selecting `Off`, `Report` or `Enforce` on an already locked setup keeps the lock and is
refused by the strict-build lock in every entry point: `prepare` refuses, and `advance` never
enters (`req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`). -/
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
it, so it never has a strict-lock conflict (`req~ssr-strict-lock~1`). -/
theorem forImage_bound (s : Setup) (i : Image) (sel : Selection i.locked) :
    (s.forImage i sel).locked = i.locked ∧ strictLockConflict (s.forImage i sel) = false :=
  ⟨rfl, selection_no_conflict s sel⟩

/-- Mixed-lock groups are refused before any member is attempted. -/
theorem enterGroupLocked_mixed_refused (g : GroupCall) (mixed : g.lockUniform = false) :
    enterGroupLocked g = ⟨[], false, some .capability, none⟩ := by
  simp [enterGroupLocked, mixed]

/-- Uniform groups with any member's strict-lock conflict are refused before any member is
attempted, naming the strict-lock finding (`req~ssr-strict-lock-deployment-data-refused~1`).
-/
theorem enterGroupLocked_conflict_refused (g : GroupCall) (uniform : g.lockUniform = true)
    (conflict : g.lockConflict = true) :
    enterGroupLocked g = ⟨[], false, some (.policy strictLockFinding), none⟩ := by
  simp [enterGroupLocked, uniform, conflict]

/-- Without a lock issue the wrapper is exactly the governed `enterGroup`. -/
theorem enterGroupLocked_eq (g : GroupCall) (uniform : g.lockUniform = true)
    (free : g.lockConflict = false) : enterGroupLocked g = enterGroup g := by
  simp [enterGroupLocked, uniform, free]

/-- No member of a lock-mixed or lock-conflicting group reaches `.running` or `.safeStop`: the
wrapper returns no outcome at all. -/
theorem enterGroupLocked_no_partial_running (g : GroupCall)
    (issue : g.lockUniform = false ∨ g.lockConflict = true) :
    (enterGroupLocked g).outcomes = [] := by
  rcases issue with h | h
  · simp [enterGroupLocked_mixed_refused g h]
  · cases hu : g.lockUniform
    · simp [enterGroupLocked_mixed_refused g hu]
    · simp [enterGroupLocked_conflict_refused g hu h]

/-- A fresh attempted member's group outcome carries exactly its individual `prepare` errors. -/
theorem attemptMember_errors (m : GroupMember) (fresh : m.token = m.next) :
    (attemptMember m).errors = (prepare m.setup).errors := by
  simp [attemptMember, fresh]

/-- A stale handle starts no check and transfers nothing: no disposition. -/
theorem memberDispositions_stale (m : GroupMember) (stale : m.token ≠ m.next) :
    memberDispositions m = [] := by
  simp [memberDispositions, stale]

/-- A refused fresh member carries every lawful owned disposition of its setup, exactly as its
individual `prepare` executed them (`req~ssr-init-one-disposition~2`). -/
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
member's dispositions (`req~ssr-init-one-disposition~2`). -/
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

/-! ## Disposition and refusal tag pinning (zero tag discard) -/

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

/-! ### Acknowledgements need one resolved target and its current revision -/

/-- An active deviation on part 8 revision 3. -/
private def deviation : Issue :=
  { source := .part 8 3, id := 42, revision := 2, qualifier := some 5, failure := false }

/-! ### A required guarantee must be uniquely, completely and actually established -/

/-! ### `def~sdk-guarantee-scope-status~3`: the five reachable status triples -/

/-! ### Detector routes need a deadline on every receive endpoint, in every mode -/

/-! ### The report obligation pins every field -/

/-! ### Validated releaser and revision-bound compatibility witness -/

/-! ### Stage 5 items -/
-- `req~ssr-qos-consistent-declarations~2`,
-- `req~ssr-qos-consistent-overflow~2`, `req~ssr-qos-consistent-history~2`
-- Omitted settings resolve to the documented default first.
/-- A documented-defaults profile. -/
private def defaults : SharedDefaults := ⟨true, false, 0⟩
/-- An endpoint of route 12 with the given shared declaration. -/
private def declared (key : Nat) (d : SharedDecl) : Route :=
  let q := d.resolve defaults qos
  { route with key, requested := q, offered := q }
-- `req~ssr-strict-declared-graph-admit-asil-helper~2`: selecting one helper never admits another.
/-- A startup helper in the claimed graph. -/
private def helper (part : Source) (selected : Bool) : UseSite :=
  { part, kind := .helper, role := 1, declaredRole := some 1, permitted := [1], selected,
    accounted := true }

/-! ### Startup regressions -/

/-! ## Group preflight and complete reports -/

/-! ## Declared graph, ownership and mandatory support -/

/-! ## Scope inventory, helper dependencies and exact transitive evidence -/

/-! ## Shared duration, detector and transport-level regressions -/

/-! ## Admitted scope, classification, clock and revision-specific status -/

/-! ## Regressions for setup-wide decisions and complete finalization -/

/-! ### Claim and setter diagnostics -/

/-! ### Strict lock, cleanup and restart -/

/-! ### Custom-platform contract-test evidence regressions -/

/-! ### Clock-provider identity and diagnosis regressions -/

/-! ### Seven-field `QoS` mismatch regressions -/


/-! ### Regression cases for the strict lock, evidence names,
resource accounting and restart -/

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
private def admits (s : Setup) := (prepare s).errors.isEmpty
private def ending := "req~ssr-strict-rule-ending-path~2"
private def seen (s : Setup) (sid : String) := (prepare s).stored.any fun x =>
  x.findings.any fun f => f.rule == sid
private def wide (m : Mode) := {make m with routes := []}
private def absent (m : Mode) := {wide m with evidence.uses := [{site with kind := .helper}]}
private def missed (m : Mode) :=
  {clean m with operations := (clean m).operations.filter fun w =>
      w.guarantee != ResourceGuarantee.cleanup || w.operation != 3}
private def competing (m : Mode) :=
  {absent m with helperPackages := [(41,pack),(41,.package 50 5)],
                 evidence.packages := [offered,{offered with revision := 5}]}
private def runs (s : Setup) :=
  advance (.init 2) (.enter 2 s) == (.running s.routes,none)
private def ownPkg := Source.package 52 7
private def hdep (g : ResourceGuarantee) := (ownPkg,41,g)
private def both (m : Mode) :=
  let ps := [pack, Source.package 50 5]
  {competing m with
    helperParts := [(41,component :: ps)], evidence.members := some (component :: supply :: ps),
    evidence.declared := component :: supply :: ps, evidence.compatibility := ps,
    evidence.compatRecords := ps.map fun p =>
      ⟨p,.supported,[component,supply] ++ ps.filter (· != p),[7]⟩}

private def admissionTarget (subject : Subject) (g : ResourceGuarantee) : CheckTarget :=
  ⟨subject, .admission (some 31) component g [pack]⟩

private def failed (s : Setup) (key : CheckKey) : Bool :=
  (prepare s).stored.any fun rep =>
    rep.checks.any fun c => c.key == key && c.outcome == .failed &&
      c.findings.any fun f => f.severity == .forbidden && rep.findings.contains f

private def conflict (s : Setup) : Bool :=
  let alternatives := [pack, Source.package 50 5]
  !admits s && (prepare s).stored.any fun rep =>
    rep.classes == [⟨sc,some (50,4),some (50,4),.supported⟩,
                    ⟨sc,some (50,5),some (50,5),.supported⟩] &&
    rep.refusals.contains (.setup,.packageChoice 41 alternatives) &&
    !seen s "req~ssr-strict-rule-package-unoffered~1"

private def bound (text : String) (duties : List String) (items : List ItemStatus) : Bool :=
  boundaries.length == 11 && boundaries.all fun (sid, sentence) =>
    text.contains sentence && duties.contains sid && items.any (·.sid == sid)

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


/-! ## Declaration prerequisites and active package reach -/

/-! ## Shared-route requests and distinct supplier records -/

/-! ## Shared graph, process and assurance coverage -/

/-! ## Direct component use in the stored setup report -/

end AdmissionRegression

/-! ## Adoption words, cited revisions and dual clock faults -/

/-- (`req~ssr-mode-entry-provider-failed-error~1`): a failing time-provider setup check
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

/-- (`req~ssr-mode-entry-clock-unreadable-error~1`,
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

/-- The reported adoption word is never blank. -/
theorem adoptionWord_nonBlank (w : Option String) : nonBlank (adoptionWord w) = true := by
  have draft : nonBlank "Draft" = true := by decide
  cases w with
  | none => exact draft
  | some w => by_cases h : nonBlank w = true <;> simp [adoptionWord, h, draft]

/-- A recorded non-blank adoption word is reported verbatim; a blank one is reported as Draft. -/
theorem adoptionWord_some (w : String) :
    adoptionWord (some w) = if nonBlank w then w else "Draft" := rfl

/-- (`req~ssr-strict-report-status-words-adoption~1`): every reported status row,
single-setup or group, carries a non-blank adoption word and is otherwise the governed
`statusAt` row. -/
theorem statusAtReported_word (repository : String) (statuses : List ItemStatus) (sid : String) :
    let row := statusAtReported repository statuses sid
    row = { statusAt repository statuses sid with
      adoption := some (adoptionWord (statusAt repository statuses sid).adoption) } ∧
    ∃ w, row.adoption = some w ∧ nonBlank w = true :=
  ⟨rfl, _, rfl, adoptionWord_nonBlank _⟩

/-- (flipped, universal over the probe's shape): a single matching record with any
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

/-- A malformed cited identifier is refused by name, never given revision `0`. -/
theorem statusAtChecked_malformed (repository : String) (statuses : List ItemStatus)
    (sid : String) (bad : sidRevision? sid = none) :
    statusAtChecked repository statuses sid = .error (.malformedSid sid) := by
  simp [statusAtChecked, bad]

/-- Every row the checked lookup returns has the strict, positive revision of its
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

/-- (flipped, non-vacuous): for every identifier and repository, an empty or
whitespace-only recorded adoption is reported as Draft (malformed identifiers:
`statusAtChecked_malformed`, with the evaluated witnesses in `Examples.Safety`). -/
theorem hammer_b_h2_11b_blocked (repo sid : String) (rev : Nat)
    (hrev : ((sid.splitOn "~").getLast?.bind String.toNat?).getD 0 = rev) :
    (statusAtReported repo [⟨repo, sid, rev, some ""⟩] sid).adoption = some "Draft" ∧
    (statusAtReported repo [⟨repo, sid, rev, some "   "⟩] sid).adoption = some "Draft" := by
  refine ⟨?_, ?_⟩ <;>
    rw [statusAtReported_single _ _ _ _ hrev] <;> decide

/-! ## Universal laws driving every remaining `Startup` public `T1_CRITICAL`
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

/-! ## Capacity and setup preparation under lock drift

`Locked` is selectable only on a locked image (`image_locked`). A setup that runs `Locked` but
whose own lock flag is unset has drifted from its image. The capacity preflight charged the
strict-lock row from the flag alone, so the drifted setup was sized one row below the
image-bound one. `requiredCapacity` now charges the row whenever the setup carries the lock or
runs `Locked`, and the whole preparation no longer depends on the drifted flag. -/

/-- A setup running `Locked` never has a strict-lock conflict, whatever its lock flag. -/
theorem strictLockConflict_locked_mode (s : Setup) (b : Bool) (h : s.mode = .locked) :
    strictLockConflict { s with locked := b } = false := by
  simp [strictLockConflict, h, selectMode]

/-- (off-by-one closed): for a setup running `Locked`, the capacity preflight is the
same whatever the lock flag says, so lock drift can no longer under-size it by one row. -/
theorem requiredCapacity_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    requiredCapacity { s with locked := b } = requiredCapacity s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- The worst-case finding bound of a setup running `Locked` ignores the lock flag. -/
theorem findingBound_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    findingBound { s with locked := b } = findingBound s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- Setup preparation of a setup running `Locked` is the same whatever the lock flag
says: same builds, refusals, report, stored report and dispositions. Binding the flag to a
locked image therefore changes nothing for a setup that already runs `Locked`. -/
theorem prepare_lock_drift (s : Setup) (b : Bool) (h : s.mode = .locked) :
    prepare { s with locked := b } = prepare s := by
  cases s
  cases h
  rename_i locked owned
  cases b <;> cases locked <;> rfl

/-- `requiredCapacity` charges the lock row as one additive summand, exactly `1` for a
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

/-- (no build under a refused state): under a strict-lock conflict setup preparation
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

/-- Binding a non-`Locked` deployment state to a locked image is a strict-lock
conflict, so the image-bound preparation runs no route build and refuses. -/
theorem prepare_image_bound_refuses (s : Setup) (i : Image) (lockedImage : i.locked = true)
    (nonLocked : s.mode ≠ .locked) :
    strictLockConflict { s with locked := i.locked } = true ∧
      (prepare { s with locked := i.locked }).builds = [] ∧
      (prepare { s with locked := i.locked }).errors ≠ [] := by
  have conflict : strictLockConflict { s with locked := i.locked } = true := by
    cases hm : s.mode <;> simp_all [strictLockConflict, selectMode]
  exact ⟨conflict, prepare_lock_conflict_runs_nothing _ conflict⟩

/-- Binding a setup to the lock of the image whose state it may run changes neither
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

/-! ### Build, release and route-rule guards -/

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

theorem strict_nonempty (w : StrictWitness) (ok : strictIssue w = none) :
    w.routes ≠ [] ∧ w.reset.members ≠ [] ∧ w.returns.2 ≠ 0 := by
  simp [strictIssue] at ok
  grind

end UPProtocol.Safety
