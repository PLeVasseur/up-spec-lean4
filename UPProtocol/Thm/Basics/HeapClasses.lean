import UPProtocol.Spec.Basics.HeapClasses
import UPProtocol.Spec.Basics.Ledger
import UPProtocol.Thm.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and scoped establishment checks.
`allocation_declared`, `undeclared_refused`, `survival_composed` and `survival_domain`.
`supplied_permits_valid`, `shared_reconciled`, `derived?_prepared`, `refusal_complete`,
`runtime_rows_ignore_setup`, `survival_resolved`, `permit_identity` and `ledger_initialized`.
`disposition_wait_refused`, `setup_cleanup_safe`, `destruction_cleanup_safe` and
`runtime_cleanup_safe` cover allocations reached by cleanup.
`direct_inventory`, `admitted_direct`, `direct_report` and `direct_permit_and_exposure` tie
destructor operations to the checked deployment and its report.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:272–274,738–740,790–792,868–975,
`req~sdk-heap-states-truthfully~2`, `req~sdk-heap-class2-permit-operations~2`,
`req~sdk-heap-class2-permit~2`, `req~sdk-heap-route-class-checked~2`,
basics/resources/heap-refusals-and-reports.adoc:163–172,351–412,449–534,592–633,657–659,
`req~sdk-heap-startup-report-class~1`, `req~sdk-heap-startup-report-wire-allocates~1`,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-startup-report-class2-permit~3`,
`req~sdk-heap-startup-report-guarantee-status~3`, `req~sdk-heap-startup-report-class2-exposure~2`,
`req~sdk-heap-startup-report-class2-exposure-apart~2`,
basics/resources/resource-guarantees.adoc:25,33–78,176–221,348–379,392–409,420–468,497–562,
`req~sdk-guarantee-four-kinds~1`, `req~sdk-guarantee-nonwaiting-acquisition~1`,
`req~sdk-guarantee-recoverable-exhaustion~1`, `req~sdk-guarantee-recoverable-exhaustion-no-panic~1`,
`req~sdk-guarantee-recoverable-exhaustion-no-process-end~1`,
`req~sdk-guarantee-scope-separation~1`, `req~sdk-guarantee-no-implicit-coupling~1`,
`req~sdk-guarantee-panic-free-cleanup-no-panic~1`,
`req~sdk-guarantee-panic-free-cleanup-no-abort~1`,
`def~sdk-guarantee-scope-status~3`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`, `req~sdk-guarantee-deployed-scope~1`,
`req~sdk-guarantee-destructor-establishment~1`, `req~sdk-guarantee-destructor-nonwaiting-release~1`,
`req~sdk-guarantee-destructor-nothing-else~1`, `req~sdk-guarantee-policy-mechanism-established~1`,
basics/configurations.adoc, `req~sdk-owned-frame-extension-admitted-by-setup-checks~2`.
-/

namespace UPProtocol.Basics.Heap

open HeapClass

/-- The derived class is the least upper bound of precisely the inputs supplied. -/
theorem highest_iff (classes : List HeapClass) (cap : HeapClass) :
    rank (highest classes) ≤ rank cap ↔ ∀ c ∈ classes, rank c ≤ rank cap := by
  induction classes with
  | nil => cases cap <;> decide
  | cons c cs ih =>
    rw [highest, List.forall_mem_cons, ← ih]
    split <;> omega

/-- Each input, including a final provider or a release-only decoder, contributes its floor. -/
theorem includes_each (classes : List HeapClass) (c : HeapClass) (used : c ∈ classes) :
    rank c ≤ rank (highest classes) :=
  (highest_iff classes _).mp (Nat.le_refl _) c used

variable {r : Route}

/-- A refusal is the complete structured refusal of this route, and it is never empty. -/
theorem reason_applies (e : Refusal) (h : prepare r = .error e) :
    e = refusal r ∧ issues r .eachPart ≠ [] := by
  unfold prepare prepareIn at h
  split at h
  · contradiction
  · rename_i i is he
    cases h
    exact ⟨rfl, by simp [issues, he]⟩

/-- Every issue of an admitted route is absurd: the computed set is empty. -/
theorem no_issue (w : Prepared r) {i : Issue} (h : i ∈ issues r .eachPart) : False := by
  have h' : i ∈ issuesIn r [] .eachPart := h
  rw [w.checked] at h'
  cases h'

/-- A part fault appears in the route's findings, attributed to its part. -/
theorem part_issue (r : Route) (ch : Attachment) (site : Site) (mem : site ∈ inventory r)
    (c : Cause) (fault : c ∈ faults r.id r.native ch site) :
    ⟨r.id, some site.actor, c⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some site.actor, c⟩ : Issue) ∈ (inventory r).flatMap fun site =>
      (faults r.id r.native ch site).map (fun c => ⟨r.id, some site.actor, c⟩) :=
    List.mem_flatMap.mpr ⟨site, mem, List.mem_map.mpr ⟨_, fault, rfl⟩⟩
  simp only [issues, issuesIn, List.mem_append]
  simp only [hx, true_or, or_true]

/-- An admitted route has no part fault anywhere in its inventory. -/
theorem prepared_faults (w : Prepared r) (site : Site) (mem : site ∈ inventory r) :
    faults r.id r.native .eachPart site = [] := by
  cases hf : faults r.id r.native .eachPart site with
  | nil => rfl
  | cons c cs =>
    exact (no_issue w (part_issue r .eachPart site mem c (by simp [hf]))).elim

/-- An admitted route contains a used wire, and every installed declaration passed. -/
theorem inventory_checked (w : Prepared r) :
    (∃ wire ∈ r.wires, wire.sends ∨ wire.receives) ∧
    ∀ site ∈ inventory r, faults r.id r.native .eachPart site = [] := by
  refine ⟨?_, prepared_faults w⟩
  have h := w.checked
  simp [issuesIn] at h
  grind

/-- `mapM` over parts that each state their class is the list of those classes. -/
theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) (l : List α)
    (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- `filterMap` over parts that each state their class is the list of those classes. -/
theorem filterMap_some {α β : Type} (f : α → Option β) (g : α → β) (l : List α)
    (h : ∀ x ∈ l, f x = some (g x)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.filterMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- A used part with no stated class leaves the route maximum unavailable. -/
theorem mapM_none {α β : Type} (f : α → Option β) (l : List α) (x : α) (mem : x ∈ l)
    (h : f x = none) : l.mapM f = none := by
  induction l with
  | nil => cases mem
  | cons a as ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · simp [h]
    · cases f a <;> simp [ih m]

/-- A used part stating no class makes `derived?` unavailable, so no route-level class
comparison is made against a maximum that silently omitted that part. -/
theorem derived?_none (r : Route) (site : Site) (mem : site ∈ inventory r) (used : site.used)
    (absent : site.entry.declaration.stated = none) :
    derived? r = none ∧ ((derived? r).elim [] fun m => compareClass m r.declared) = [] := by
  have h : derived? r = none := by
    unfold derived?
    rw [mapM_none _ _ site (List.mem_filter.mpr ⟨mem, used⟩) absent]
    rfl
  exact ⟨h, by rw [h]; rfl⟩

/-- On an admitted route every used part states its class, so the maximum is available and equals
the fold. -/
theorem derived?_prepared (w : Prepared r) : derived? r = some (derived r) := by
  have stated (site : Site) (mem : site ∈ (inventory r).filter (·.used)) :
      site.entry.declaration.stated = some (actual site.entry) := by
    have h := (prepared_faults w site (List.mem_filter.mp mem).1)
    have c : compareClass (actual site.entry) site.entry.declaration.stated = [] := by
      simp [faults] at h
      grind
    cases hc : site.entry.declaration.stated <;> simp [compareClass, hc] at c ⊢
    exact c
  unfold derived? derived
  rw [mapM_some _ (fun s => actual s.entry) _ stated,
    filterMap_some _ (fun s => actual s.entry) _ stated]
  rfl

/-- A route-level class finding appears in the route's findings. -/
theorem route_class_issue (r : Route) (ch : Attachment) (m : HeapClass) (hd : derived? r = some m)
    (c : Cause) (hc : c ∈ compareClass m r.declared) : ⟨r.id, none, c⟩ ∈ issues r ch := by
  have hx : (⟨r.id, none, c⟩ : Issue) ∈
      ((derived? r).elim [] (fun m => compareClass m r.declared)).map
        (fun cause => Issue.mk r.id none cause) := by
    rw [hd]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  simp only [issues, issuesIn, List.mem_append]
  simp only [hx, true_or, or_true]

/-- The route cannot overstate or understate its used-part maximum. -/
theorem admitted_exact (w : Prepared r) : r.declared = some (startupReport r w).level := by
  have hd := derived?_prepared w
  change r.declared = some (derived r)
  cases hc : r.declared with
  | none =>
    exact (no_issue w (route_class_issue r .eachPart _ hd .missingClass
      (by simp [compareClass, hc]))).elim
  | some c =>
    by_cases eq : c = derived r
    · rw [eq]
    · exact (no_issue w (route_class_issue r .eachPart _ hd (.mismatch (derived r) c)
        (by simp [compareClass, hc, eq]))).elim

/-- Every used declaration contributes to the admitted maximum. -/
theorem covers_part (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (c : HeapClass) (stated : site.entry.declaration.stated = some c) :
    rank c ≤ rank (startupReport r w).level := by
  apply includes_each
  exact List.mem_filterMap.mpr ⟨site, List.mem_filter.mpr ⟨mem, used⟩, stated⟩

/-- Both unused and used declarations must agree with the independently prepared lifecycle. -/
theorem declaration_checked (w : Prepared r) (site : Site) (mem : site ∈ inventory r) :
    site.entry.declaration.stated = some (actual site.entry) := by
  have h := (inventory_checked w).2 site mem
  have c : compareClass (actual site.entry) site.entry.declaration.stated = [] := by
    simp [faults] at h
    grind
  cases hc : site.entry.declaration.stated <;> simp [compareClass, hc] at c ⊢
  exact c

/-- Whenever attachment is required for a used part, the accepted part carries a matching
permit. -/
theorem attached (w : Prepared r) (site : Site) (mem : site ∈ inventory r) (used : site.used)
    (need : needsPermit .eachPart site.actor (actual site.entry)) : covered r.id site := by
  have h := (inventory_checked w).2 site mem
  simp [faults, need, used] at h
  grind

/-- An unused direction never needs a permit when it omits one, even when it states Class 2
(`req~sdk-heap-missing-class-refused~3`). Any supplied permit is still checked by
`attachmentsValid`. -/
theorem unused_no_permit (route : Nat) (native : Bool) (choice : Attachment) (site : Site)
    (unused : site.used = false)
    (omitted : site.entry.declaration.permit = none ∧ site.entry.declaration.shared = none) :
    Cause.permit ∉ faults route native choice site := by
  simp [faults, unused, attachmentsValid, omitted.1, omitted.2, compareClass]
  grind

/-- Any supplied permit that fails scope, envelope, or applicability validation is refused by name
regardless of whether the site is used or states Class 2 (`req~sdk-heap-missing-class-refused~3`,
`req~sdk-heap-class2-permit-envelope-no-count-only~2`). -/
theorem supplied_invalid_permit_refused (route : Nat) (native : Bool) (choice : Attachment)
    (site : Site) (bad : attachmentsValid route site = false) :
    Cause.permit ∈ faults route native choice site := by
  simp [faults, bad]

/-- Each contributor retains its scoped permit even if a decoder raises the maximum. -/
theorem permit_survives (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) :
    site ∈ (startupReport r w).sites ∧ ∃ c, site.entry.middleware = some c ∧
      coveredBy (siteScope r.id site c) site.entry.declaration := by
  have h := attached w site mem used (by simp [needsPermit, level])
  simp only [covered, Bool.and_eq_true, Option.any_eq_true] at h
  exact ⟨mem, h.2⟩

/-- Deliberate negative control: the binding-only reading would omit a Class 2 provider that
`req~sdk-heap-class2-permit~2` requires to carry a permit; only `eachPart` certifies. -/
theorem attachment_gap :
    needsPermit .bindingOnly (.provider 9) .class2PermittedMiddleware = false ∧
    needsPermit .eachPart (.provider 9) .class2PermittedMiddleware = true := by decide

/-- Per-part interpretation binds every Class 2 contributor to its own scope. -/
theorem each_part_covered (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) :
    covered r.id site :=
  attached w site mem used (by simp [needsPermit, level])

/-- A covering permit names every reached dependency of the deployment, so a
dependency added to the deployment and declaration without the permit is refused. -/
theorem covered_dependencies (route : Nat) (site : Site) (h : covered route site) :
    ∃ c, site.entry.middleware = some c ∧
      ((∃ p, site.entry.declaration.permit = some p ∧
          p.scope.dependencies = site.entry.dependencies) ∨
        ∃ sh, site.entry.declaration.shared = some sh ∧ siteScope route site c ∈ sh.members) := by
  simp only [covered, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨c, hc, hcov⟩ := h.2
  refine ⟨c, hc, ?_⟩
  simp only [coveredBy, Bool.or_eq_true, Option.any_eq_true] at hcov
  rcases hcov with ⟨p, hp, m⟩ | ⟨sh, hs, m⟩
  · exact Or.inl ⟨p, hp, dependency_bound _ _ m⟩
  · exact Or.inr ⟨sh, hs, shared_member _ _ m⟩

private theorem maximum_member (classes : List HeapClass)
    (level : highest classes = .class2PermittedMiddleware) :
    .class2PermittedMiddleware ∈ classes := by
  induction classes with
  | nil => contradiction
  | cons c cs ih =>
    rw [highest] at level
    split at level
    · exact List.mem_cons.mpr (Or.inl level.symm)
    · exact List.mem_cons.mpr (Or.inr (ih level))

/-- Every Class 2 report has a used site with an actual matching named permit. -/
theorem class_two_witness (w : Prepared r)
    (level : (startupReport r w).level = .class2PermittedMiddleware) :
    ∃ site ∈ (startupReport r w).sites, site.used ∧
      ∃ c, site.entry.middleware = some c ∧
        coveredBy (siteScope r.id site c) site.entry.declaration := by
  change derived r = _ at level
  unfold derived at level
  obtain ⟨site, mem, stated⟩ := List.mem_filterMap.mp (maximum_member _ level)
  obtain ⟨listed, used⟩ := List.mem_filter.mp mem
  rw [declaration_checked w site listed] at stated
  exact ⟨site, listed, used, (permit_survives w site listed used (Option.some.inj stated)).2⟩

/-- If every used site states Class 1, no unused direction can lift the maximum. -/
theorem used_only (r : Route)
    (h : ∀ s ∈ inventory r, s.used → s.entry.declaration.stated = some .class1NoHeap) :
    derived r = .class1NoHeap := by
  have le : rank (derived r) ≤ rank .class1NoHeap := by
    apply (highest_iff _ _).mpr
    intro c hc
    obtain ⟨site, mem, state⟩ := List.mem_filterMap.mp hc
    obtain ⟨mem, used⟩ := List.mem_filter.mp mem
    rw [h site mem used] at state
    cases state
    exact Nat.le_refl _
  cases hd : derived r <;> simp [hd, rank] at le ⊢

/-- The startup report requires all mixed binding permit details
even when Class 3 sets the maximum. -/
theorem mixed_report (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (bind : binding site.actor)
    (level : actual site.entry = .class2PermittedMiddleware) :
    let report := startupReport r w
    report.bindingAllocates ∧ site ∈ report.sites ∧
    (∃ c, site.entry.middleware = some c ∧
      coveredBy (siteScope r.id site c) site.entry.declaration) ∧
    ∀ path ∈ reached site.entry,
      (path.policy.processLoss ≠ some false → (site.actor, path) ∈ report.exposure) ∧
      (path.policy.exhaustion.isSome → (site.actor, path) ∈ report.failures) := by
  obtain ⟨listed, permit⟩ := permit_survives w site mem used level
  refine ⟨?_, listed, permit, ?_⟩
  · have eq : site.entry = r.transport.2 := by
      simp [inventory, directions] at mem
      unfold binding at bind
      grind
    rw [eq] at level
    change heapActive r.transport.2 = true
    unfold actual at level
    split at level <;> simp_all
  · intro path reachedPath
    have included : site ∈ (inventory r).filter (·.used) := List.mem_filter.mpr ⟨mem, used⟩
    constructor <;> intro h <;>
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
        ⟨site, included, List.mem_map.mpr ⟨path, reachedPath, rfl⟩⟩, by simpa using h⟩

/-- A native route excludes an allocating nonbinding direction or provider in use. -/
theorem native_inputs (w : Prepared r) (native : r.native) (s : Site) (mem : s ∈ inventory r)
    (used : s.used) (nonbinding : binding s.actor = false) :
    s.entry.declaration.stated = some .class1NoHeap := by
  rw [declaration_checked w s mem]
  have h := (inventory_checked w).2 s mem
  simp [faults, used, native, nonbinding] at h
  grind

/-- A missing class always appears as an attributed reason, even in an unused direction. -/
theorem missing_direction (r : Route) (a : Attachment) (site : Site) (mem : site ∈ inventory r)
    (absent : site.entry.declaration.stated = none) :
    ⟨r.id, some site.actor, .missingClass⟩ ∈ issues r a :=
  part_issue r a site mem _ (by simp [faults, compareClass, absent])

/-- Absence alone cannot establish acquisition or recoverability, even in decoder scope. -/
theorem absent_limits (req : Requirement) (e : Entry) (h : e.teardown = .absent)
    (ok : destruction req e) : req.property = .cleanup ∨ req.property = .release := by
  simp [destruction, h] at ok
  exact ok

/-- Positive no-teardown rule (`req~sdk-guarantee-destructor-establishment~1`,
`req~sdk-guarantee-destructor-nonwaiting-release~1`): affirmative `.absent` evidence alone
establishes both abnormal-termination-free cleanup and non-waiting release for decoded-value
destruction, regardless of `e.independentEndings` (unrelated returns) or any mechanism. -/
theorem absent_establishes_destruction (req : Requirement) (e : Entry) (h : e.teardown = .absent) :
    destruction { req with property := .cleanup } e = true ∧
    destruction { req with property := .release } e = true := by
  simp [destruction, h]

/-- Uninspected teardown never qualifies via an empty allocator inventory. -/
theorem unknown_teardown (req : Requirement) (e : Entry) (h : e.teardown = .unknown) :
    destruction req e = false := by simp [destruction, h]

/-- A waiting provider blocks an acquisition claim, even with immediate reached paths. -/
theorem provider_conflict (req : Requirement) (e : Entry) (n : Nat) (p : Policy)
    (who : req.actor = .provider n) (kind : req.property = .acquire)
    (wide : e.providerPolicy = some p) (waits : p.acquisition ≠ .immediate) :
    runtimeSupports req e = false := by
  simp [runtimeSupports, wide, who, enforced, kind, supports, waits, serviced]

/-- If a waiting release qualifies, it has a matching immediate, charged, isolated service. -/
theorem release_evidence (req : Requirement) (alt : Option Service) (p : Policy)
    (kind : req.property = .release) (waits : p.release ≠ .immediate ∨ p.retirement ≠ .immediate)
    (ok : enforced req alt p) :
    ∃ s, alt = some s ∧ req.mechanism = some s.id ∧ s.handoff = .immediate ∧
      s.chargedUntilCompletion ∧ ∀ k : Protected, k ∈ s.isolated := by
  have physical : supports p .release = false := by simp [supports]; grind
  simp [enforced, kind, physical, serviced, Option.any_eq_true] at ok
  obtain ⟨_, s, hs, name, valid⟩ := ok
  simp [Service.valid] at valid
  refine ⟨s, hs, name, by grind, by grind, ?_⟩
  intro k
  cases k <;> grind

/-- Positive setup evidence includes the direct allocator on the failure path. -/
theorem setup_acquisition (r : Route) (s : SetupSite) (id mechanism : Nat)
    (only : r.setup = [s]) (who : s.actor = .source id)
    (fast : s.acquisition.acquisition = .immediate)
    (cleanup : s.dispositionAllocates → s.disposition.acquisition = .immediate)
    (paths : ∀ p ∈ s.acquisitionPaths ++ s.dispositionPaths,
      p.operation ≠ .ending → p.policy.acquisition = .immediate) :
    established r ⟨.source id, .startup, .acquire, true, some mechanism⟩ := by
  simp [established, only, who, setupSupports, dependencySupports, enforced, serviced, supports,
    fast, List.all_eq_true]
  simp only [List.mem_append] at paths
  grind

/-- Every allocating edge is covered by both acquisition and exhaustion checks. -/
theorem setup_allocation_support (q : Requirement) (s : SetupSite)
    (g : q.property = .acquire ∨ q.property = .recover) (ok : setupSupports q s)
    (p : SetupPath) (hp : p ∈ s.acquisitionPaths ++ s.dispositionPaths)
    (alloc : p.operation ≠ .ending) : supports p.policy q.property := by
  simp only [setupSupports, Bool.and_eq_true, List.all_eq_true] at ok
  have edge : dependencySupports q s.service p := by
    rcases List.mem_append.mp hp with h | h
    · have h' := ok.1.1 p h
      rcases g with g | g <;> simpa [g] using h'
    · exact ok.1.2 p h
  rcases g with g | g <;> simp [dependencySupports, g, alloc, enforced, serviced] at edge ⊢ <;>
    exact edge.2

/-- Recovery covers every reached allocating dependency, even in failure cleanup. -/
theorem setup_allocation_recovery (q : Requirement) (s : SetupSite) (g : q.property = .recover)
    (ok : setupSupports q s) (p : SetupPath) (hp : p ∈ s.acquisitionPaths ++ s.dispositionPaths)
    (alloc : p.operation ≠ .ending) : supports p.policy .recover := by
  simpa [g] using setup_allocation_support q s (.inr g) ok p hp alloc

/-- Non-waiting acquisition constrains the primary call, failure allocator and both path lists. -/
theorem setup_acquisition_evidence (q : Requirement) (s : SetupSite)
    (g : q.property = .acquire) (ok : setupSupports q s) :
    s.acquisition.acquisition = .immediate ∧
    (s.dispositionAllocates → s.disposition.acquisition = .immediate) ∧
    ∀ p ∈ s.acquisitionPaths ++ s.dispositionPaths,
      p.operation ≠ .ending → p.policy.acquisition = .immediate := by
  refine ⟨?_, ?_, fun p hp ha => ?_⟩
  · simp [setupSupports, g, enforced, serviced, supports] at ok
    exact ok.2.1.2
  · intro h
    simp [setupSupports, g, h, enforced, serviced, supports] at ok
    exact ok.2.2.2
  · simpa [g, supports] using setup_allocation_support q s (.inl g) ok p hp ha

/-- An allocating cleanup edge excludes both losses without requiring a refusal code. -/
theorem cleanup_dependency (q : Requirement) (svc : Option Service) (p : SetupPath)
    (g : q.property = .cleanup) (ok : dependencySupports q svc p) :
    (p.operation ≠ .allocation → supports p.policy .cleanup) ∧
    (p.operation ≠ .ending →
      p.policy.processLoss = some false ∧ p.policy.abnormalLoss = some false) := by
  simp [dependencySupports, g, enforced, serviced, lossFree] at ok
  grind

/-- Failure disposition checks the direct allocator and every nested operation. -/
theorem setup_cleanup_safe (q : Requirement) (s : SetupSite) (g : q.property = .cleanup)
    (ok : setupSupports q s) :
    supports s.disposition .cleanup ∧
    (s.dispositionAllocates →
      s.disposition.processLoss = some false ∧ s.disposition.abnormalLoss = some false) ∧
    (∀ p ∈ s.dispositionPaths, dependencySupports q s.service p) ∧
    ∀ p ∈ s.acquisitionPaths, p.operation ≠ .allocation → dependencySupports q s.service p := by
  simp only [setupSupports, Bool.and_eq_true, List.all_eq_true] at ok
  have direct := ok.2
  simp [g, endingSupports, enforced, serviced, lossFree] at direct
  refine ⟨direct.1.2, ?_, ok.1.2, ?_⟩
  · grind
  · intro p hp h
    simpa [h] using ok.1.1 p hp

/-- Every operation reached by teardown code passes the applicable check alongside the code. -/
theorem destruction_dependencies (q : Requirement) (e : Entry) (policy : Policy)
    (code : e.teardown = .code policy) (ok : destruction q e) :
    ∀ p ∈ e.endings, dependencySupports q e.service p := by
  simp only [destruction, code, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.2

/-- Code-present destruction cannot hide a terminating direct or nested allocation. -/
theorem destruction_cleanup_safe (q : Requirement) (e : Entry) (policy : Policy)
    (code : e.teardown = .code policy) (g : q.property = .cleanup) (ok : destruction q e) :
    (e.teardownAllocates → policy.processLoss = some false ∧ policy.abnormalLoss = some false) ∧
    ∀ p ∈ e.endings, p.operation ≠ .ending →
      p.policy.processLoss = some false ∧ p.policy.abnormalLoss = some false := by
  refine ⟨?_, fun p hp => (cleanup_dependency q e.service p g
    (destruction_dependencies q e policy code ok p hp)).2⟩
  intro h
  simp [destruction, code, g, endingSupports, h, lossFree] at ok
  exact ok.1.2.2

/-- Whole-part and matching trigger checks also cover independent release or retirement. -/
theorem runtime_cleanup_safe (q : Requirement) (e : Entry) (g : q.property = .cleanup)
    (ok : runtimeSupports q e) (p : SetupPath) (hp : p ∈ e.endings ++ e.independentEndings)
    (covered : q.scope = .part ∨ q.scope = .trigger p.trigger) (alloc : p.operation ≠ .ending) :
    p.policy.processLoss = some false ∧ p.policy.abnormalLoss = some false := by
  simp only [runtimeSupports, Bool.and_eq_true, List.all_eq_true] at ok
  apply (cleanup_dependency q e.service p g (ok.1.2 p
    (List.mem_filter.mpr ⟨List.mem_append_right _ hp, ?_⟩))).2 alloc
  rcases covered with h | h <;> simp [h]

/-- Any waiting startup source defeats its acquisition claim. -/
theorem startup_wait (r : Route) (s : SetupSite) (id mechanism : Nat)
    (mem : s ∈ r.setup) (who : s.actor = .source id)
    (waits : s.acquisition.acquisition ≠ .immediate) :
    established r ⟨.source id, .startup, .acquire, true, some mechanism⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp [established, setupSupports, enforced, supports, serviced] at h
  grind

/-- An allocating failure-disposition path that fails recovery defeats `.startup` recovery
(`req~sdk-guarantee-recoverable-exhaustion-no-process-end~1`,
`req~sdk-guarantee-deployed-scope~1`), even when startup acquisition itself is recoverable. -/
theorem startup_recovery_checks_disposition (r : Route) (s : SetupSite) (id : Nat)
    (m : Option Nat) (mem : s ∈ r.setup) (who : s.actor = .source id)
    (allocs : s.dispositionAllocates = true) (bad : supports s.disposition .recover = false) :
    established r ⟨.source id, .startup, .recover, true, m⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp [established, setupSupports, enforced, serviced] at h
  grind

theorem mem_uniq {α : Type} [DecidableEq α] (a : α) (l : List α) : a ∈ uniq l ↔ a ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons b bs ih =>
    by_cases h : b ∈ uniq bs
    · simp only [uniq, h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | m)
        · exact ih.mp h
        · exact m
    · simp only [uniq, h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_uniq {α : Type} [DecidableEq α] (l : List α) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons b bs ih =>
    by_cases h : b ∈ uniq bs
    · simp only [uniq, h, ↓reduceIte]
      exact ih
    · simp only [uniq, h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Setup conflicts are exactly the requested keys that are required and left
unestablished by the shared per-key evidence resolution. -/
theorem conflict_exact (r : Route) (k : ScopeKey) :
    k ∈ conflicts r ↔
      (∃ q ∈ r.guarantees, q.key = k) ∧ keyRequired r k ∧ keyEstablished r k = false := by
  simp [conflicts, mem_uniq]

/-- Every unestablished required key appears by actor and key in the findings. -/
theorem named_conflict (r : Route) (ch : Attachment) (k : ScopeKey) (mem : k ∈ conflicts r) :
    ⟨r.id, some k.actor, .conflict k⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some k.actor, .conflict k⟩ : Issue) ∈
      (conflicts r).map (fun k => (⟨r.id, some k.actor, .conflict k⟩ : Issue)) :=
    List.mem_map.mpr ⟨k, mem, rfl⟩
  simp only [issues, issuesIn, List.mem_append]
  simp only [hx, true_or, or_true]

/-- An admitted route has no conflicting key. -/
theorem prepared_no_conflict (w : Prepared r) : conflicts r = [] := by
  cases hc : conflicts r with
  | nil => rfl
  | cons k ks => exact (no_issue w (named_conflict r .eachPart k (by simp [hc]))).elim

/-- Each explicitly required key is established by the same resolution as its report row. -/
theorem required_established (w : Prepared r) (g : Requirement)
    (mem : g ∈ r.guarantees) (req : g.required) : keyEstablished r g.key := by
  have kr : keyRequired r g.key = true := List.any_eq_true.mpr ⟨g, mem, by simp [req]⟩
  cases est : keyEstablished r g.key
  · have : g.key ∈ conflicts r := (conflict_exact r g.key).mpr ⟨⟨g, mem, rfl⟩, kr, est⟩
    rw [prepared_no_conflict w] at this
    cases this
  · rfl

/-- A service is evidence only for the release guarantee, so an unrelated service can
never establish acquisition, cleanup or recovery. -/
theorem services_release_only (r : Route) (k : ScopeKey) (other : k.property ≠ .release) :
    mechanismsFor r k = none :: requestedMechanisms r k ++ recordedMechanisms r k := by
  simp [mechanismsFor, serviceMechanisms, other]

/-- Every service mechanism names a valid service of the part. -/
theorem service_valid (r : Route) (k : ScopeKey) (m : Option Nat)
    (mem : m ∈ serviceMechanisms r k) :
    ∃ svc ∈ scopedServices r k, svc.valid ∧ m = some svc.id := by
  unfold serviceMechanisms at mem
  split at mem
  · obtain ⟨svc, hs, h⟩ := List.mem_filterMap.mp mem
    split at h
    · exact ⟨svc, hs, by assumption, (Option.some.inj h).symm⟩
    · cases h
  · cases mem

/-- A runtime key draws service evidence only from the part's runtime inventory entry, never from
a setup site. -/
theorem runtime_services (r : Route) (k : ScopeKey) (runtime : k.scope ≠ .startup) :
    scopedServices r k =
      ((inventory r).filter (fun s => decide (s.actor = k.actor))).filterMap (·.entry.service) := by
  simp [scopedServices, runtime]

/-- Setup data never changes the establishment or mechanism of a runtime scope: adding unrelated
startup evidence (sites, their services and policies) cannot change a runtime row. -/
theorem runtime_rows_ignore_setup (r : Route) (setup : List SetupSite) (k : ScopeKey)
    (runtime : k.scope ≠ .startup) :
    keyEstablished { r with setup } k = keyEstablished r k ∧
      keyMechanism { r with setup } k = keyMechanism r k := by
  have hm : mechanismsFor { r with setup } k = mechanismsFor r k := by
    simp [mechanismsFor, requestedMechanisms, recordedMechanisms, serviceMechanisms, scopedServices,
      runtime, inventory]
  have he (m : Option Nat) :
      established { r with setup } (probe { r with setup } k m) = established r (probe r k m) := by
    unfold established probe keyRequired
    cases hs : k.scope with
    | startup => exact absurd hs runtime
    | _ => rfl
  simp only [keyEstablished, keyMechanism, hm, he, and_self]

/-- A recorded startup-scope mechanism never establishes a runtime scope. -/
theorem runtime_rows_ignore_startup_mechanisms (r : Route) (extra : List ScopedMechanism)
    (startup : ∀ m ∈ extra, m.scope = .startup) (k : ScopeKey) (runtime : k.scope ≠ .startup) :
    keyEstablished { r with scopedMechanisms := r.scopedMechanisms ++ extra } k =
      keyEstablished r k := by
  have hf : extra.filter (fun m => decide (m.actor = k.actor ∧ m.property = k.property) &&
      m.scope.covers k.scope) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m mem
    rw [startup m mem]
    cases hs : k.scope <;> simp_all [CoverageScope.covers]
  have hm : mechanismsFor { r with scopedMechanisms := r.scopedMechanisms ++ extra } k =
      mechanismsFor r k := by
    simp only [mechanismsFor, recordedMechanisms, List.filter_append, hf, List.append_nil]
    rfl
  simp only [keyEstablished, hm]
  rfl

/-- Every requested key is a candidate, independently of its status. -/
theorem requested_candidate (r : Route) (q : Requirement) (mem : q ∈ r.guarantees) :
    q.key ∈ candidates r := by
  simp only [candidates, mem_uniq, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨q, mem, rfl⟩)

/-- Every used part's whole-part scope is a candidate for each guarantee, with or without any
request. -/
theorem part_candidate (r : Route) (s : Site) (mem : s ∈ inventory r) (used : s.used)
    (g : Guarantee) : (⟨s.actor, .part, g⟩ : ScopeKey) ∈ candidates r := by
  simp only [candidates, mem_uniq, List.mem_append]
  left; right
  refine List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨mem, by simp [used]⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨.part, by simp [runtimeScopes], ?_⟩
  cases g <;> simp [allGuarantees]

/-- Totality: every active candidate scope is reported once with its exact status. -/
theorem scope_status (w : Prepared r) (k : ScopeKey) (mem : k ∈ candidates r)
    (act : active r k) : statusRow r k ∈ (startupReport r w).scopes :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨mem, act⟩, rfl⟩

/-- Every reported row is the status of one active candidate key. -/
theorem scope_sound (w : Prepared r) (c : Coverage) (mem : c ∈ (startupReport r w).scopes) :
    ∃ k ∈ candidates r, active r k ∧ c = statusRow r k := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  obtain ⟨m, a⟩ := List.mem_filter.mp hk
  exact ⟨k, m, a, rfl⟩

/-- Uniqueness: no key is reported twice, so a duplicated request with opposite required bits
receives one merged row. -/
theorem scope_unique (w : Prepared r) :
    ((startupReport r w).scopes.map (·.request.key)).Nodup := by
  have keys : ((candidates r).filter (active r)).map (fun k => (statusRow r k).request.key) =
      (candidates r).filter (active r) := by
    rw [show (fun k => (statusRow r k).request.key) = id from rfl, List.map_id]
  show (((candidates r).filter (active r)).map (statusRow r)).map (·.request.key) |>.Nodup
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [keys]
  exact (nodup_uniq _).filter _

/-- The three flags follow `def~sdk-guarantee-scope-status~3`: admitted exactly when required
and established on a route whose preparation succeeded. An unrequested established scope is never
admitted, and a refused route admits nothing. -/
theorem row_flags (r : Route) (k : ScopeKey) :
    (statusRow r k).admitted = ((statusRow r k).request.required &&
        (statusRow r k).established && (issues r .eachPart).isEmpty) ∧
      ((statusRow r k).request.required = false → (statusRow r k).admitted = false) ∧
      ((issues r .eachPart).isEmpty = false → (statusRow r k).admitted = false) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · simp only [statusRow, statusRowIn, probe] at h ⊢
    simp [h]
  · simp only [statusRow, statusRowIn] at h ⊢
    simp [h]

/-- On an admitted route every required request reports `(true, true, true)`. -/
theorem required_admitted (w : Prepared r) (q : Requirement) (mem : q ∈ r.guarantees)
    (req : q.required) :
    statusRow r q.key ∈ (startupReport r w).scopes ∧ (statusRow r q.key).request.required ∧
      (statusRow r q.key).established ∧ (statusRow r q.key).admitted := by
  have kr : keyRequired r q.key = true := List.any_eq_true.mpr ⟨q, mem, by simp [req]⟩
  have est : keyEstablished r q.key = true := required_established w q mem req
  refine ⟨scope_status w _ (requested_candidate r q mem) (by simp [active, kr]), ?_, ?_, ?_⟩ <;>
    simp [statusRow, statusRowIn, probe, kr, est, w.checked]

/-- A required row in a successful composed report has all three flags set, even if
preparation would have failed in isolation. -/
theorem required_row_in {peers : List Peer} (w : PreparedIn peers r) (row : Coverage)
    (mem : row ∈ (startupReportIn peers r w).scopes) (req : row.request.required) :
    row.established ∧ row.admitted := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  change keyRequired r k = true at req
  have est : keyEstablished r k := by
    obtain ⟨q, hq, hkey⟩ := List.any_eq_true.mp req
    have key : q.key = k := by simpa using (Bool.and_eq_true _ _ |>.mp hkey).1
    apply Classical.byContradiction
    intro bad
    have conflict := (conflict_exact r k).mpr
      ⟨⟨q, hq, key⟩, req, Bool.eq_false_iff.mpr bad⟩
    have issue : Issue.mk r.id (some k.actor) (.conflict k) ∈ issuesIn r peers .eachPart := by
      simp only [issuesIn, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨k, conflict, rfl⟩)))))
    rw [w.checked] at issue
    cases issue
  simp [statusRowIn, req, est, w.checked]

/-- A route-wide mismatch does not retroactively make a part's own checks fail. -/
theorem independent_part (r : Route) (level : Option HeapClass) (site : Site) :
    let changed := { r with declared := level }
    inventory changed = inventory r ∧
      faults changed.id changed.native .eachPart site = faults r.id r.native .eachPart site :=
  ⟨rfl, rfl⟩

/-- Agreement of the declared and derived maxima alone cannot authorize a route: an
omitted allocating part is always reported by name. -/
theorem undeclared_refused (r : Route) (ch : Attachment) (a : Actor) (listed : a ∈ allocators r)
    (missing : a ∉ r.allocating) : ⟨r.id, some a, .undeclaredAllocation⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some a, .undeclaredAllocation⟩ : Issue) ∈
      ((allocators r).filter (fun a => !r.allocating.contains a)).map
        (fun a => (⟨r.id, some a, .undeclaredAllocation⟩ : Issue)) :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨listed, by simpa using missing⟩, rfl⟩
  simp only [issues, issuesIn, List.mem_append]
  simp only [hx, true_or, or_true]

/-- A declared allocation for a part that is unused or does not allocate is reported by name. -/
theorem spurious_refused (r : Route) (ch : Attachment) (a : Actor) (declared : a ∈ r.allocating)
    (absent : a ∉ allocators r) : ⟨r.id, some a, .spuriousAllocation⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some a, .spuriousAllocation⟩ : Issue) ∈
      (r.allocating.filter (fun a => !(allocators r).contains a)).map
        (fun a => (⟨r.id, some a, .spuriousAllocation⟩ : Issue)) :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨declared, by simpa using absent⟩, rfl⟩
  simp only [issues, issuesIn, List.mem_append]
  simp only [hx, true_or, or_true]

/-- Every used allocating part of an admitted route is named in its route-level
allocation declaration, independently of the class maximum. -/
theorem allocation_declared (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (allocates : actual site.entry ≠ .class1NoHeap) :
    site.actor ∈ r.allocating := by
  have listed : site.actor ∈ allocators r :=
    List.mem_map.mpr ⟨site, List.mem_filter.mpr ⟨mem, by simp [used, allocates]⟩, rfl⟩
  by_cases h : site.actor ∈ r.allocating
  · exact h
  · exact (no_issue w (undeclared_refused r .eachPart _ listed h)).elim

/-- The declaration never names a part that is unused or does not allocate. -/
theorem allocation_exact (w : Prepared r) (a : Actor) (mem : a ∈ r.allocating) :
    a ∈ allocators r := by
  by_cases h : a ∈ allocators r
  · exact h
  · exact (no_issue w (spurious_refused r .eachPart a mem h)).elim

/-- A failing required survival claim is refused by name with its exposed operations. -/
theorem survival_refused (r : Route) (ch : Attachment) (c : SurvivalClaim) (mem : c ∈ r.survival)
    (needed : c.required) (bad : survives r c = false) :
    ⟨r.id, none, .survival c (exposures r c)⟩ ∈ issues r ch := by
  have hx : (⟨r.id, none, .survival c (exposuresIn r [] c)⟩ : Issue) ∈
      (r.survival.filter (fun c => c.required && !survivesIn r [] c)).map
        (fun c => Issue.mk r.id none (.survival c (exposuresIn r [] c))) :=
    List.mem_map.mpr
      ⟨c, List.mem_filter.mpr ⟨mem, by simp [needed, survives] at bad ⊢; exact bad⟩, rfl⟩
  simp only [issues, issuesIn, exposures, List.mem_append]
  simp only [hx, true_or, or_true]

/-- The composition decision itself discharges all required survival claims. -/
theorem prepared_survival_in {peers : List Peer} (w : PreparedIn peers r) (c : SurvivalClaim)
    (mem : c ∈ r.survival) (needed : c.required) : survivesIn r peers c := by
  cases h : survivesIn r peers c
  · have issue : Issue.mk r.id none (.survival c (exposuresIn r peers c)) ∈
        issuesIn r peers .eachPart := by
      simp only [issuesIn, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr
        ⟨c, List.mem_filter.mpr ⟨mem, by simp [needed, h]⟩, rfl⟩))
    rw [w.checked] at issue
    cases issue
  · rfl

/-- A required process survival claim holds on an admitted route as a composition. -/
theorem survival_composed (w : Prepared r) (c : SurvivalClaim) (mem : c ∈ r.survival)
    (needed : c.required) : survives r c := by
  cases h : survives r c
  · exact (no_issue w (survival_refused r .eachPart c mem needed h)).elim
  · rfl

/-- Survival covers every used part, so a local fact about one part never
suffices; every covered provider's own policy, including cleanup, is also locally
non-terminating even when it has no allocating path. -/
theorem survival_domain (r : Route) (c : SurvivalClaim) (ok : survives r c) (s : Site)
    (mem : s ∈ inventory r) (used : s.used) :
    s.actor ∈ c.domain ∧ (∀ p ∈ reached s.entry, localNonTermination p.policy) ∧
      providerLocal s := by
  simp only [survives, survivesIn, exposuresIn, List.isEmpty_iff, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ok
  have h := ok.1.1 s (List.mem_filter.mpr ⟨mem, by simp [used]⟩)
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨d, paths⟩, -⟩, prov⟩ := h
  refine ⟨?_, fun p hp => ?_, ?_⟩
  · by_cases hd : c.domain.contains s.actor = true
    · simpa using hd
    · simp at d
      exact d
  · have := paths p hp
    simpa using this
  · by_cases hl : providerLocal s = true
    · exact hl
    · simp [hl] at prov

/-- A surviving claim names only actors that resolve to an active (used) inventory part or setup
site, so an unused direction or unknown co-resident can never be silently absorbed. -/
theorem survival_resolved (r : Route) (c : SurvivalClaim) (ok : survives r c) (a : Actor)
    (mem : a ∈ c.domain) : resolved r a := by
  simp only [survives, survivesIn, exposuresIn, List.isEmpty_iff, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ok
  have h := ok.2 a mem
  cases hr : resolvedIn [r] a
  · simp [hr] at h
  · exact hr

/-- Composition survival over same-process co-residents guarantees that every claimed domain member
resolves to an active site or setup site, has no ambiguous co-resident inventory, and has no
adverse operation on any same-process co-resident route (`CP2`, `SG1`). -/
theorem survival_in_covers_coresidents (r : Route) (coresidents : List Peer) (c : SurvivalClaim)
    (ok : survivesIn r coresidents c) (a : Actor) (mem : a ∈ c.domain) :
    let peers := coresidents.filter (fun co => co.process == r.process)
    resolvedIn (r.peer :: peers) a ∧ ambiguousIn (r.peer :: peers) a = false ∧
      ∀ co ∈ peers, ∀ s ∈ co.sites, s.used → s.actor = a →
        (∀ p ∈ reached s.entry, localNonTermination p.policy) ∧
          teardownLocal s ∧ providerLocal s := by
  simp only [survivesIn, exposuresIn, List.isEmpty_iff, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ok
  have ha := ok.2 a mem
  cases hr : resolvedIn (r.peer :: coresidents.filter
      (fun co => co.process == r.process)) a
  · simp [hr] at ha
  · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff,
      List.flatMap_eq_nil_iff] at ha
    obtain ⟨hamb, hpeers⟩ := ha
    have hambF : ambiguousIn (r.peer :: coresidents.filter
        (fun co => co.process == r.process)) a = false := by
      cases h : ambiguousIn (r.peer :: coresidents.filter
          (fun co => co.process == r.process)) a
      · rfl
      · simp [h] at hamb
    refine ⟨hr, hambF, ?_⟩
    intro co hco s hs hused hact
    have hce := hpeers co hco
    simp only [coresidentExposures, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hce
    have hs' := hce.1 s (List.mem_filter.mpr ⟨hs, by simp [hused, hact]⟩)
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hs'
    obtain ⟨⟨hpaths, htd⟩, hprov⟩ := hs'
    refine ⟨fun p hp => by simpa using hpaths p hp, ?_, ?_⟩
    · cases ht : teardownLocal s
      · simp [ht] at htd
      · rfl
    · cases hp : providerLocal s
      · simp [hp] at hprov
      · rfl

/-- All setup dependencies of every claimed peer are also covered, including same-ID peers. -/
theorem survival_in_covers_setup (r : Route) (peers : List Peer) (c : SurvivalClaim)
    (ok : survivesIn r peers c) (co : Peer) (mem : co ∈ peers) (same : co.process = r.process)
    (s : SetupSite) (hs : s ∈ co.setup) (claimed : s.actor ∈ c.domain) :
    setupLocalNonTermination s := by
  have h := (survival_in_covers_coresidents r peers c ok _ claimed).1
  simp only [survivesIn, exposuresIn, List.isEmpty_iff, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ok
  have ha := ok.2 _ claimed
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ha
  have he := ha.2 co (List.mem_filter.mpr ⟨mem, by simp [same]⟩)
  simp only [coresidentExposures, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at he
  have hx := he.2 s (List.mem_filter.mpr ⟨hs, by simp⟩)
  cases hloc : setupLocalNonTermination s <;> simp_all only [Bool.false_eq_true,
    ↓reduceIte, reduceCtorEq]

/-- The report keeps each survival claim with its composed result. -/
theorem report_survival (w : Prepared r) (c : SurvivalClaim) (mem : c ∈ r.survival) :
    (c, survives r c) ∈ (startupReport r w).survival :=
  List.mem_map.mpr ⟨c, mem, rfl⟩

/-- The composition-aware report preserves every survival result and its process-attributed
exposures across co-resident routes. -/
theorem report_survival_in (coresidents : List Peer) (w : PreparedIn coresidents r)
    (c : SurvivalClaim) (mem : c ∈ r.survival) :
    (c, survivesIn r coresidents c) ∈ (startupReportIn coresidents r w).survival ∧
      (c, exposuresIn r coresidents c) ∈ (startupReportIn coresidents r w).compositionExposures :=
  ⟨List.mem_map.mpr ⟨c, mem, rfl⟩, List.mem_map.mpr ⟨c, mem, rfl⟩⟩

/-- Every supplied permit of an admitted Class 2 part is justified for its exact scope (LRC-19):
a valid shared reference never masks an unjustified direct attachment, nor the converse. -/
theorem supplied_permits_valid (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) :
    ∃ c, site.entry.middleware = some c ∧
      (∀ p, site.entry.declaration.permit = some p → matchesScope (siteScope r.id site c) p) ∧
      (∀ sh, site.entry.declaration.shared = some sh → sh.covers (siteScope r.id site c)) := by
  have h := prepared_faults w site mem
  have need : needsPermit .eachPart site.actor (actual site.entry) := by simp [needsPermit, level]
  have hv : covered r.id site = true ∧ attachmentsValid r.id site = true := by
    cases hc : covered r.id site <;> cases ha : attachmentsValid r.id site <;>
      simp [faults, need, used, hc, ha] at h ⊢
  obtain ⟨cov, valid⟩ := hv
  simp only [covered, Bool.and_eq_true, Option.any_eq_true] at cov
  obtain ⟨c, hc, _⟩ := cov.2
  refine ⟨c, hc, fun p hp => ?_, fun sh hs => ?_⟩
  · simp only [attachmentsValid, hp, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hc, level, decide_true, Bool.true_and, suppliedJustified, Option.all_some,
      Bool.and_eq_true] at valid
    exact valid.2.1
  · simp only [attachmentsValid, hs, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hc, level, decide_true, Bool.true_and, suppliedJustified, Option.all_some,
      Bool.and_eq_true] at valid
    exact valid.2.2

/-- Every site of an admitted route (used or unused, Class 1, 2 or 3) has valid, applicable permit
attachments (`req~sdk-heap-missing-class-refused~3`). -/
theorem all_supplied_permits_valid (w : Prepared r) (site : Site) (mem : site ∈ inventory r) :
    attachmentsValid r.id site = true := by
  cases ha : attachmentsValid r.id site
  · exact (no_issue w (part_issue r .eachPart site mem .permit
      (supplied_invalid_permit_refused r.id r.native .eachPart site ha))).elim
  · rfl

/-- A shared-record finding appears in the route's findings. -/
theorem shared_issue (r : Route) (ch : Attachment) (i : Issue) (mem : i ∈ sharedFaults r) :
    i ∈ issues r ch := by
  simp only [issues, issuesIn, List.mem_append]
  simp only [mem, or_true]

private theorem agreement_at (refs : List (Shared × Scope)) (sh : Shared) (sc : Scope)
    (hp : (sh, sc) ∈ refs) (hr : sharedAgreement refs) :
    (∀ x ∈ refs, x.1 = sh) ∧ sh.reconciles (refs.map (·.2)) := by
  simp only [sharedAgreement, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  exact ⟨fun x hx => hr.1 x hx (sh, sc) hp, hr.2 (sh, sc) hp⟩

/-- Each shared name on an admitted route resolves to one reconciled record (LRC-18): every
actual referencing participant cites the identical record, and that record's members are exactly
the participants' scopes from the independent inventory. -/
theorem shared_reconciled (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (c : Configuration) (hc : site.entry.middleware = some c) (sh : Shared)
    (hs : site.entry.declaration.shared = some sh) :
    (∀ x ∈ participantsOf r sh.name, x.1 = sh) ∧
      sh.reconciles ((participantsOf r sh.name).map (·.2)) := by
  have hp : (sh, siteScope r.id site c) ∈ participantsOf r sh.name := by
    refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr
      ⟨site, mem, ?_⟩, by simp⟩
    simp [hc, hs]
  have hn : sh.name ∈ uniq ((sharedParticipants r).map (·.1.name)) :=
    (mem_uniq _ _).mpr (List.mem_map.mpr ⟨_, (List.mem_filter.mp hp).1, rfl⟩)
  have hr : sharedReconciled r sh.name = true := by
    cases h : sharedReconciled r sh.name
    · have hx : (⟨r.id, none, .sharedRecord sh.name⟩ : Issue) ∈ sharedFaults r :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hn, by simp [h]⟩, rfl⟩
      exact (no_issue w (shared_issue r .eachPart _ hx)).elim
    · rfl
  exact agreement_at _ _ _ hp hr

/-- The combined bounds of every shared record on an admitted route are recomputed from the
actual participating scopes, so no participant can understate the combined demand. -/
theorem shared_bounds (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (c : Configuration) (hc : site.entry.middleware = some c) (sh : Shared)
    (hs : site.entry.declaration.shared = some sh) :
    let actual := (participantsOf r sh.name).map (·.2)
    sh.live = .derived (actual.map fun m => m.config.active * m.config.unitBytes).sum ∧
    sh.peak = .derived (actual.map fun m => m.config.limit * m.config.unitBytes).sum :=
  (reconciled_bounds _ _ (shared_reconciled w site mem c hc sh hs).2).2

/-- The refusal returned to the caller is observably complete (LRC-25,
`def~sdk-guarantee-refusal-record~1`,
`def~sdk-guarantee-scope-status~3`): it names the route, carries every issue (setup conflicts and
transition faults together), and holds a `(true, false, false)` entry for every failing scope. -/
theorem refusal_complete (e : Refusal) (h : prepare r = .error e) :
    e.route = r.id ∧ e.issues = issues r .eachPart ∧ e.issues ≠ [] ∧
      ∀ k ∈ conflicts r, statusRow r k ∈ e.diagnostic ∧ (statusRow r k).request.key = k ∧
        (statusRow r k).request.required = true ∧ (statusRow r k).established = false ∧
        (statusRow r k).admitted = false := by
  obtain ⟨rfl, ne⟩ := reason_applies e h
  refine ⟨rfl, rfl, ne, fun k mem => ?_⟩
  obtain ⟨-, kr, ke⟩ := (conflict_exact r k).mp mem
  exact ⟨List.mem_map.mpr ⟨k, mem, rfl⟩, rfl, by simp [statusRow, statusRowIn, probe, kr],
    by simp [statusRow, statusRowIn, ke], by simp [statusRow, statusRowIn, ke]⟩

/-- A waiting failure allocator forces a keyed refusal for the required startup acquisition.
Even naming a release service cannot establish this row. -/
theorem disposition_wait_refused (s : SetupSite) (hs : s ∈ r.setup)
    (alloc : s.dispositionAllocates) (waits : s.disposition.acquisition ≠ .immediate)
    (m : Option Nat) (need : ⟨s.actor, .startup, .acquire, true, m⟩ ∈ r.guarantees) :
    let k : ScopeKey := ⟨s.actor, .startup, .acquire⟩
    ∃ e, prepare r = .error e ∧ e.route = r.id ∧ statusRow r k ∈ e.diagnostic ∧
      (statusRow r k).request.key = k ∧ (statusRow r k).request.required = true ∧
      (statusRow r k).established = false ∧ (statusRow r k).admitted = false := by
  let k : ScopeKey := ⟨s.actor, .startup, .acquire⟩
  have failed : keyEstablished r k = false := by
    apply List.any_eq_false.mpr
    intro id _ ok
    have unsupported := fun h =>
      waits ((setup_acquisition_evidence (probe r k id) s rfl h).2.1 alloc)
    apply unsupported
    simp only [established, probe, k] at ok
    split at ok <;> first
      | contradiction
      | exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 s
          (List.mem_filter.mpr ⟨hs, by simp⟩)
  have conflict : k ∈ conflicts r := (conflict_exact r k).mpr
    ⟨⟨_, need, rfl⟩, List.any_eq_true.mpr ⟨_, need, by simp [Requirement.key, k]⟩, failed⟩
  cases h : prepare r with
  | ok w => rw [prepared_no_conflict w] at conflict; cases conflict
  | error e =>
    have refusal := refusal_complete e h
    exact ⟨e, rfl, refusal.1, refusal.2.2.2 k conflict⟩

/-- Diagnostic entries are selected only from failing required scopes. -/
theorem diagnostic_sound (e : Refusal) (h : prepare r = .error e) (c : Coverage)
    (mem : c ∈ e.diagnostic) : ∃ k ∈ conflicts r, c = statusRow r k := by
  obtain ⟨rfl, -⟩ := reason_applies e h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  exact ⟨k, hk, rfl⟩

/-- `req~sdk-heap-startup-report-class2-permit~3`: every used Class 2 part of an admitted route
has a reported permit identity, keyed by that part, naming the validated exact middleware build,
version/patch and configuration. -/
theorem permit_identity (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) :
    ∃ c, site.entry.middleware = some c ∧ ∃ pid, (site.actor, pid) ∈ (startupReport r w).permits ∧
      pid.build = c.build ∧ pid.patch = c.patch ∧ pid.config = c.config := by
  obtain ⟨c, hc, cov⟩ := (permit_survives w site mem used level).2
  refine ⟨c, hc, ?_⟩
  have sel : site ∈ (inventory r).filter
      (fun s => s.used && decide (actual s.entry = .class2PermittedMiddleware)) :=
    List.mem_filter.mpr ⟨mem, by simp [used, level]⟩
  show ∃ pid, (site.actor, pid) ∈ permitIdentities r ∧ _
  simp only [coveredBy, Bool.or_eq_true, Option.any_eq_true] at cov
  rcases cov with ⟨p, hp, m⟩ | ⟨sh, hs, -⟩
  · have hsc := (exact_identity _ p m).1
    exact ⟨.of p.name p.scope.config, List.mem_flatMap.mpr ⟨site, sel, by simp [hc, hp]⟩,
      by simp [PermitIdentity.of, hsc, siteScope], by simp [PermitIdentity.of, hsc, siteScope],
      by simp [PermitIdentity.of, hsc, siteScope]⟩
  · exact ⟨.of sh.name c, List.mem_flatMap.mpr ⟨site, sel, by simp [hc, hs]⟩, rfl, rfl, rfl⟩

/-- Ledger initialization follows from admission: every direct permit of an admitted Class 2 part
opens its usage ledger for that exact scope. -/
theorem ledger_initialized (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) (p : Permit)
    (hp : site.entry.declaration.permit = some p) :
    ∃ c, site.entry.middleware = some c ∧ (initial? (siteScope r.id site c) p).isSome := by
  obtain ⟨c, hc, pv, -⟩ := supplied_permits_valid w site mem used level
  exact ⟨c, hc, by simp [initial?, pv p hp]⟩

variable {others : List Peer}

private theorem checked_sites (w : PreparedIn others r) :
    ((inventory r).map Site.actor).Nodup ∧
    ∀ s ∈ inventory r, faults r.id r.native .eachPart s = [] := by
  have h := w.checked
  simp [issuesIn] at h
  grind

private theorem same_site {s t : Site} {sites : List Site}
    (unique : (sites.map Site.actor).Nodup) (hs : s ∈ sites) (ht : t ∈ sites)
    (same : s.actor = t.actor) : s = t := by
  induction sites with
  | nil => cases hs
  | cons a as ih =>
    simp [List.nodup_cons, List.mem_map] at unique
    simp only [List.mem_cons] at hs ht
    grind

/-- Every admitted part or trigger row uses evidence for this very site, even in a
multi-route composition. Another direction cannot lend it a policy. -/
theorem admitted_runtime (w : PreparedIn others r) (row : Coverage)
    (hr : row ∈ (startupReportIn others r w).scopes) (ha : row.admitted)
    (s : Site) (hs : s ∈ inventory r) (who : s.actor = row.request.actor)
    (scope : row.request.scope = .part ∨ ∃ n, row.request.scope = .trigger n) :
    ∃ m, runtimeSupports { row.request with mechanism := m } s.entry := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  change s.actor = k.actor at who
  change k.scope = .part ∨ ∃ n, k.scope = .trigger n at scope
  simp only [statusRowIn, Bool.and_eq_true] at ha
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp ha.1.2
  have hit : (inventory r).any fun t =>
      t.used && decide (t.actor = k.actor) && runtimeSupports (probe r k m) t.entry := by
    rcases scope with h | ⟨_, h⟩ <;> simpa only [established, probe, h] using hm
  obtain ⟨t, ht, ok⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain rfl := same_site (checked_sites w).1 hs ht (who.trans ok.1.2.symm)
  exact ⟨m, ok.2⟩

/-- A trigger checks every matching ending path. A part checks the full list, including
direct allocations, calls through dependencies and independent deferred returns. -/
theorem admitted_ending (w : PreparedIn others r) (row : Coverage)
    (hr : row ∈ (startupReportIn others r w).scopes) (ha : row.admitted)
    (s : Site) (hs : s ∈ inventory r) (who : s.actor = row.request.actor)
    (p : SetupPath) (hp : p ∈ endingPaths s.entry)
    (scope : row.request.scope = .part ∨ row.request.scope = .trigger p.trigger) :
    ∃ m, dependencySupports { row.request with mechanism := m } s.entry.service p := by
  obtain ⟨m, hm⟩ := admitted_runtime w row hr ha s hs who
    (scope.imp_right fun h => ⟨_, h⟩)
  simp only [runtimeSupports, Bool.and_eq_true, List.all_eq_true] at hm
  refine ⟨m, hm.1.2 p (List.mem_filter.mpr ⟨hp, ?_⟩)⟩
  rcases scope with h | h <;> simp [h]

/-- A grant through a site's indexed ledger selects a concrete acquisition in the deployment.
A matching contract on a pure ending cannot serve as the witness. -/
theorem grant_operation (route : Nat) (s : Site) (c : Configuration) (p : Permit)
    (b : Book (siteScope route s c) p) (req : Request) (d : Option RefusalCode) (t : Ticket)
    (grant : (step b (.reserve req d)).2 = .granted t) :
    p.scope = siteScope route s c ∧ t.scope = p.scope ∧ t.request = req ∧
      ∃ a ∈ operations s.entry, a.toPath = req.path ∧ a.operation ≠ .ending := by
  have hp := (exact_identity _ p b.license).1
  cases hc : check b req <;> cases d <;> simp [step, hc] at grant
  subst t
  refine ⟨hp, hp.symm, rfl, ?_⟩
  have ok : (siteScope route s c).canAllocate req.path := by
    cases bad : (siteScope route s c).canAllocate req.path with
    | true => rfl
    | false =>
      simp [check, authorized, bad] at hc
      grind
  simpa [Scope.canAllocate, siteScope, List.any_eq_true] using ok

/-- At a prepared site, every granted reservation satisfies each admitted acquisition or
recovery row for the whole part or the matching trigger, including repeated triggers. -/
theorem admitted_grant (w : PreparedIn others r) (row : Coverage)
    (hr : row ∈ (startupReportIn others r w).scopes) (ha : row.admitted)
    (s : Site) (hs : s ∈ inventory r) (who : s.actor = row.request.actor)
    (c : Configuration) (p : Permit) (b : Book (siteScope r.id s c) p)
    (req : Request) (d : Option RefusalCode) (t : Ticket)
    (grant : (step b (.reserve req d)).2 = .granted t)
    (scope : row.request.scope = .part ∨ row.request.scope = .trigger req.path.trigger)
    (g : row.request.property = .acquire ∨ row.request.property = .recover) :
    supports req.path.policy row.request.property := by
  obtain ⟨_, _, _, a, mem, same, alloc⟩ := grant_operation _ _ _ _ b req d t grant
  obtain ⟨m, ok⟩ := admitted_runtime w row hr ha s hs who (scope.imp_right fun h => ⟨_, h⟩)
  simp only [runtimeSupports, Bool.and_eq_true, List.all_eq_true] at ok
  rcases List.mem_append.mp mem with plain | tagged
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp plain
    change op = req.path at same
    subst op
    have h := ok.1.1.2 req.path (List.mem_filter.mpr ⟨hop, by
      rcases scope with h | h <;> simp [h]⟩)
    rcases g with h₁ | h₁ <;> simp [h₁, enforced, serviced] at h ⊢ <;> exact h.2
  · have h := ok.1.2 a (List.mem_filter.mpr ⟨tagged, by
      rcases scope with h | h <;> simp [h, same]⟩)
    rcases g with h₁ | h₁ <;>
      simp [h₁, dependencySupports, alloc, enforced, serviced, same] at h ⊢ <;> exact h.2

/-- For a decoder with no heap operations, whole-part ending evidence is exactly the
reviewed code policy (including the release service) and its mechanism. -/
theorem nonallocating_part (id : Nat) (p : Policy) (svc : Option Service)
    (g : Guarantee) (ending : g = .cleanup ∨ g = .release) (m : Option Nat)
    (d : Declaration) :
    let q : Requirement := ⟨.decode id, .part, g, true, m⟩
    let e : Entry := { teardown := .code p, teardownAllocates := false,
                       service := svc, declaration := d }
    runtimeSupports q e = enforced q svc p := by
  rcases ending with rfl | rfl <;>
    simp [runtimeSupports, teardownCovered, destruction, teardownAccounted,
      endingPaths, endingSupports, enforced]

/-- A decoded acquisition or recovery needs a real allocation and reviewed mechanism.
All direct records and all nested allocators obey the same property. -/
theorem destruction_allocations (q : Requirement) (e : Entry) (p : Policy)
    (code : e.teardown = .code p) (g : q.property = .acquire ∨ q.property = .recover)
    (ok : destruction q e) :
    q.mechanism.isSome ∧
    (e.teardownPaths ≠ [] ∨ ∃ a ∈ e.endings, a.operation ≠ .ending) ∧
    (∀ op ∈ e.teardownPaths, supports op.policy q.property) ∧
    ∀ a ∈ e.endings, a.operation ≠ .ending → supports a.policy q.property := by
  have nested : ∀ a ∈ e.endings, a.operation ≠ .ending →
      q.mechanism.isSome ∧ supports a.policy q.property := by
    intro a ha alloc
    have check := destruction_dependencies q e p code ok a ha
    rcases g with h | h <;>
      simpa [dependencySupports, h, alloc, enforced, serviced] using check
  refine ⟨?_, ?_, ?_, fun a ha alloc => (nested a ha alloc).2⟩
  all_goals
    rcases g with h | h <;> cases he : e.teardownAllocates <;>
      simp [destruction, code, h, he, teardownAccounted, List.all_eq_true, List.any_eq_true,
        enforced, serviced] at ok ⊢ <;> grind

/-- For code-present destruction the whole decoder verifies every applicable decoded row
under the same mechanism. An unrelated allocation alone cannot supply applicability. -/
theorem whole_covers_destruction (q : Requirement) (e : Entry) (id : Nat) (p : Policy)
    (decoder : q.actor = .decode id) (whole : q.scope = .part) (code : e.teardown = .code p)
    (applies : q.property = .cleanup ∨ q.property = .release ∨ e.teardownAllocates ∨
      ∃ a ∈ e.endings, a.operation ≠ .ending)
    (ok : runtimeSupports q e) : destruction { q with scope := .decoded } e := by
  simp only [runtimeSupports, Bool.and_eq_true, List.all_eq_true] at ok
  have all : ∀ a ∈ endingPaths e, dependencySupports q e.service a :=
    fun a ha => ok.1.2 a (List.mem_filter.mpr ⟨ha, by simp [whole]⟩)
  have ready := ok.1.1.1.1.1.1
  have direct : e.teardownAllocates →
      q.property = .acquire ∨ q.property = .recover → enforced q none p := by
    intro alloc g
    have agree := ready
    simp [teardownAccounted, code, alloc, List.all_eq_true] at agree
    obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ agree.1
    have h := all ⟨op, .both⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨op, hop, rfl⟩))
    rcases g with h₁ | h₁ <;> simpa [dependencySupports, h₁, agree.2 op hop] using h
  have dep : ∀ a ∈ e.endings, dependencySupports q e.service a :=
    fun a ha => all a (List.mem_append_right _ (List.mem_append_left _ ha))
  have covered := ok.2
  cases hg : q.property <;>
    simp [teardownCovered, decoder, whole, hg] at covered <;>
    simp [destruction, code, hg, List.all_eq_true, List.any_eq_true, endingSupports, enforced,
      dependencySupports, serviced, decoder] at ready direct dep covered applies ⊢ <;> grind

/-- An allocating destructor cannot be prepared on a bare policy or a conflicting record.
All of its direct operations are reconciled with the declaration, including domain order. -/
theorem direct_inventory (w : PreparedIn others r) (s : Site) (hs : s ∈ inventory r)
    (used : s.used) (p : Policy) (code : s.entry.teardown = .code p)
    (alloc : s.entry.teardownAllocates) :
    s.entry.teardownPaths ≠ [] ∧
    (∀ op ∈ s.entry.teardownPaths, op.policy = p ∧ op ∈ reached s.entry) ∧
    s.entry.declaration.paths = reached s.entry ∧
    s.entry.declaration.domains = (reached s.entry).map (fun op => (op.allocator, op.domain)) := by
  have h := (checked_sites w).2 s hs
  simp [faults, used] at h
  have ready : teardownAccounted s.actor true s.entry := by grind
  simp [teardownAccounted, code, alloc, List.all_eq_true] at ready
  refine ⟨ready.1, fun op hop => ⟨ready.2 op hop, ?_⟩, by grind, by grind⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨op, .both⟩,
    List.mem_append_left _ (List.mem_map.mpr ⟨op, hop, rfl⟩), rfl⟩)

/-- The direct policy of any allocating site satisfies the admitted acquisition or recovery
guarantee on the whole part. This also holds when the direct allocation is the only operation. -/
theorem admitted_direct (w : PreparedIn others r) (row : Coverage)
    (hr : row ∈ (startupReportIn others r w).scopes) (ha : row.admitted)
    (s : Site) (hs : s ∈ inventory r) (used : s.used) (who : s.actor = row.request.actor)
    (whole : row.request.scope = .part) (p : Policy) (code : s.entry.teardown = .code p)
    (alloc : s.entry.teardownAllocates) :
    (row.request.property = .acquire → p.acquisition = .immediate) ∧
    (row.request.property = .recover →
      (∃ c, p.exhaustion = some c ∧ c ≠ .ok) ∧
        p.processLoss = some false ∧ p.abnormalLoss = some false) ∧
    (row.request.property = .cleanup →
      p.processLoss = some false ∧ p.abnormalLoss = some false) := by
  obtain ⟨nonempty, paths, _⟩ := direct_inventory w s hs used p code alloc
  obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨m, h⟩ := admitted_ending w row hr ha s hs who ⟨op, .both⟩
    (List.mem_append_left _ (List.mem_map.mpr ⟨op, hop, rfl⟩)) (.inl whole)
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩
  · simp [dependencySupports, enforced, g, serviced, supports, (paths op hop).1] at h
    exact h.2
  · simp [dependencySupports, enforced, g, serviced, supports, (paths op hop).1,
      Option.any_eq_true] at h
    exact h.2
  · simp [dependencySupports, g, lossFree, (paths op hop).1] at h
    exact h.2

/-- Every allocating used decoder raises the route above Class 1, prevents native use and
appears in both the wire flag and the per-part allocation declaration of the startup report. -/
theorem direct_report (w : PreparedIn others r) (wire : Wire) (hw : wire ∈ r.wires)
    (used : wire.receives) (p : Policy) (code : wire.decoder.teardown = .code p)
    (alloc : wire.decoder.teardownAllocates) :
    let rep := startupReportIn others r w
    r.native = false ∧ rep.wireAllocates ∧ Actor.decode wire.id ∈ rep.allocating ∧
    wire.decoder.declaration.stated = some (actual wire.decoder) ∧
    actual wire.decoder ≠ .class1NoHeap ∧ rep.level ≠ .class1NoHeap := by
  let s : Site := ⟨.decode wire.id, wire.receives, wire.decoder⟩
  have hs : s ∈ inventory r := List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨wire, hw, by simp [directions, s]⟩))
  have active : heapActive wire.decoder := by simp [heapActive, code, alloc]
  have ne : actual wire.decoder ≠ .class1NoHeap := by simp [actual, active]; split <;> decide
  have hf := (checked_sites w).2 s hs
  simp [faults, s, used, ne, binding] at hf
  have stated : wire.decoder.declaration.stated = some (actual wire.decoder) := by
    have h := hf.1
    cases h' : wire.decoder.declaration.stated <;> simp [compareClass, h'] at h ⊢
    exact h
  have listed : Actor.decode wire.id ∈ allocators r :=
    List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simp [s, used, ne]⟩, rfl⟩
  have ok := w.checked
  simp [issuesIn] at ok
  refine ⟨by grind, List.any_eq_true.mpr ⟨wire, hw, by simp [used, active]⟩,
    show Actor.decode wire.id ∈ r.allocating from by grind, stated, ne, ?_⟩
  have cap : rank (actual wire.decoder) ≤ rank (derived r) :=
    includes_each _ _ (List.mem_filterMap.mpr ⟨s, List.mem_filter.mpr ⟨hs, used⟩, stated⟩)
  change derived r ≠ .class1NoHeap
  intro bad
  rw [bad] at cap
  cases c : actual wire.decoder <;> simp [c, rank] at cap ne

/-- The inventory reported for contracts is exactly the projection of the tagged permit. -/
theorem site_contracts (route : Nat) (s : Site) (c : Configuration) :
    (siteScope route s c).contracts = reached s.entry := by
  simp [Scope.contracts, siteScope, operations, reached, List.map_map, Function.comp_def]

/-- A prepared Class 2 site has an exact direct scope or an exact shared member.
Equality includes the entire ordered list of action tags, even for duplicate paths. -/
theorem permitted_inventory (w : PreparedIn others r) (s : Site) (hs : s ∈ inventory r)
    (used : s.used) (level : actual s.entry = .class2PermittedMiddleware) :
    ∃ c, s.entry.middleware = some c ∧
      ((∃ p, s.entry.declaration.permit = some p ∧ p.scope = siteScope r.id s c) ∨
       (∃ sh, s.entry.declaration.shared = some sh ∧ siteScope r.id s c ∈ sh.members)) := by
  have hf := (checked_sites w).2 s hs
  have need : needsPermit .eachPart s.actor (actual s.entry) := by simp [needsPermit, level]
  have cov : covered r.id s := by simp [faults, used, need] at hf; grind
  simp only [covered, Bool.and_eq_true, Option.any_eq_true] at cov
  obtain ⟨c, hc, proof⟩ := cov.2
  refine ⟨c, hc, ?_⟩
  simp only [coveredBy, Bool.or_eq_true, Option.any_eq_true] at proof
  rcases proof with ⟨p, hp, m⟩ | ⟨sh, hsh, m⟩
  · exact Or.inl ⟨p, hp, (exact_identity _ p m).1⟩
  · exact Or.inr ⟨sh, hsh, shared_member _ _ m⟩

/-- A used Class 2 site has a named direct or shared permit containing every reached path,
including each direct destructor trigger, exact allocator, domain, contract and policy. -/
theorem reached_permitted (w : PreparedIn others r) (s : Site) (hs : s ∈ inventory r)
    (used : s.used) (level : actual s.entry = .class2PermittedMiddleware)
    (op : Path) (hop : op ∈ reached s.entry) :
    (∃ p, s.entry.declaration.permit = some p ∧ op ∈ p.scope.contracts) ∨
    (∃ sh, s.entry.declaration.shared = some sh ∧
      ∃ sc ∈ sh.members, sc.actor = s.actor ∧ sc.route = r.id ∧ op ∈ sc.contracts) := by
  obtain ⟨c, _, direct | shared⟩ := permitted_inventory w s hs used level
  · obtain ⟨p, hp, eq⟩ := direct
    exact Or.inl ⟨p, hp, by rwa [eq, site_contracts]⟩
  · obtain ⟨sh, hsh, member⟩ := shared
    exact Or.inr ⟨sh, hsh, _, member, rfl, rfl, by rwa [site_contracts]⟩

/-- The same reached operation may have a known refusal and also disclose possible process
loss. Startup preserves the two independently, including for direct destruction. -/
theorem reached_reported (w : PreparedIn others r) (s : Site) (hs : s ∈ inventory r)
    (used : s.used) (op : Path) (hop : op ∈ reached s.entry) :
    let rep := startupReportIn others r w
    s ∈ rep.sites ∧
    (op.policy.processLoss ≠ some false → (s.actor, op) ∈ rep.exposure) ∧
    (op.policy.exhaustion.isSome → (s.actor, op) ∈ rep.failures) := by
  refine ⟨hs, ?_, ?_⟩ <;> intro h <;>
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hs, used⟩,
      List.mem_map.mpr ⟨op, hop, rfl⟩⟩, by simpa using h⟩

/-- Each direct allocation at a used Class 2 site is named in a permit, even when
another site determines the maximum. Its exposure cannot be hidden by a known refusal. -/
theorem direct_permit_and_exposure (w : PreparedIn others r) (s : Site) (hs : s ∈ inventory r)
    (used : s.used) (p : Policy) (code : s.entry.teardown = .code p)
    (alloc : s.entry.teardownAllocates) (level : actual s.entry = .class2PermittedMiddleware) :
    s.entry.teardownPaths ≠ [] ∧ ∀ op ∈ s.entry.teardownPaths,
      ((∃ permit, s.entry.declaration.permit = some permit ∧ op ∈ permit.scope.contracts) ∨
       (∃ sh, s.entry.declaration.shared = some sh ∧
          ∃ sc ∈ sh.members, sc.actor = s.actor ∧ sc.route = r.id ∧ op ∈ sc.contracts)) ∧
      (p.processLoss ≠ some false → (s.actor, op) ∈ (startupReportIn others r w).exposure) ∧
      (p.exhaustion.isSome → (s.actor, op) ∈ (startupReportIn others r w).failures) := by
  obtain ⟨nonempty, all, _⟩ := direct_inventory w s hs used p code alloc
  refine ⟨nonempty, fun op hop => ?_⟩
  obtain ⟨policy, reachedOp⟩ := all op hop
  refine ⟨reached_permitted w s hs used level op reachedOp, ?_⟩
  rw [← policy]
  exact (reached_reported w s hs used op reachedOp).2

namespace Regression

/-- A path policy that waits for nothing and never ends the process. -/
def calm : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    ⟨some false, some false⟩, ⟨some false, some false⟩, ⟨some false, some false⟩, some [1]⟩
/-- One reached middleware allocation path. -/
def step : Path := ⟨31, 12, 4, 22, calm⟩
/-- A small configuration for padding members. -/
def tiny : Configuration := ⟨"middleware", "1.0.2", "tiny", 1, 0, 128, none⟩
/-- The binding's exact scope on route 1. -/
def scB : Scope := ⟨1, .binding 1, peers, [step], []⟩
/-- The encoder's exact scope on route 1. -/
def scE : Scope := ⟨1, .encode 2, peers, [step], []⟩
/-- A fictitious padding member. -/
def scX : Scope := ⟨1, .provider 77, tiny, [step], []⟩
/-- A second fictitious padding member. -/
def scY : Scope := ⟨1, .provider 78, tiny, [step], []⟩
/-- A justified direct permit for the binding. -/
def good : Permit := ⟨"lock", scB, .derived 1024, .derived 1280⟩
/-- A direct permit justified only by a measured peak. -/
def measuredOnly : Permit := { good with peak := .measured 10 }
/-- A Class 2 middleware part with the given permits. -/
def part (p : Option Permit) (sh : Option Shared) (stated : Option HeapClass :=
    some .class2PermittedMiddleware) : Entry :=
  { middleware := some peers, paths := [step]
    declaration := { stated, paths := [step], domains := [(12, 4)], permit := p, shared := sh } }
/-- A nonallocating Class 1 part. -/
def quiet : Entry := { declaration := { stated := some .class1NoHeap } }
/-- Route 1 with a binding and one send-only wire. -/
def route (binding encoder : Entry) (allocating : List Actor) : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, binding), wires := [⟨2, encoder, quiet, true, false⟩], allocating }

/-- A single shared record naming both actual participants with their combined demand. -/
def whole : Shared := ⟨"S", [scB, scE], .derived 2048, .derived 2560⟩
/-- A record accurate only about the binding, padded with a fictitious member. -/
def partialB : Shared := ⟨"S", [scB, scX], .derived 1152, .derived 1408⟩
/-- A record accurate only about the encoder, padded with another fictitious member. -/
def partialE : Shared := ⟨"S", [scE, scY], .derived 1152, .derived 1408⟩

-- LRC-18 / L01: two different records named `S`, each accurate only about its citing part, are
-- refused by name; one record for both actual participants is admitted.
#guard partialB.covers scB && partialE.covers scE
#guard issues (route (part none (some partialB)) (part none (some partialE))
    [.binding 1, .encode 2])
  .eachPart = [⟨1, none, .sharedRecord "S"⟩]
#guard issues (route (part none (some whole)) (part none (some whole)) [.binding 1, .encode 2])
  .eachPart = []
-- A record listing a participant that never references it is refused too.
#guard issues (route (part none (some whole)) quiet [.binding 1]) .eachPart =
  [⟨1, none, .sharedRecord "S"⟩]

/-- A shared record covering only the binding. -/
def soloB : Shared := ⟨"S", [scB], .derived 1024, .derived 1280⟩

-- LRC-19 / L06: an unjustified direct permit is no longer masked by a valid shared reference.
#guard (soloB.covers scB && !matchesScope scB measuredOnly)
#guard issues (route (part (some measuredOnly) (some soloB)) quiet [.binding 1]) .eachPart =
  [⟨1, some (.binding 1), .permit⟩]
#guard issues (route (part (some good) (some soloB)) quiet [.binding 1]) .eachPart = []
#guard issues (route (part none (some soloB)) quiet [.binding 1]) .eachPart = []

-- LRC-26 / L07: a used part with no stated class leaves the maximum unavailable, so only the
-- attributed missing class is reported, with no spurious route-level mismatch.
#guard derived (route (part (some good) none none) quiet [.binding 1]) = .class1NoHeap
#guard derived? (route (part (some good) none none) quiet [.binding 1]) = none
#guard issues (route (part (some good) none none) quiet [.binding 1]) .eachPart =
  [⟨1, some (.binding 1), .missingClass⟩]

/-- The admitted base route. -/
def base : Route := route (part (some good) none) quiet [.binding 1]

-- LRC-27 / L08: a domain member absent from the route inventory is exposed as unresolved, so the
-- composition fails until the member resolves to an explicit part.
#guard exposures base ⟨[.binding 1, .encode 2, .provider 3], true⟩ = [.unresolved (.provider 3)]
#guard survives base ⟨[.binding 1, .encode 2], true⟩
#guard !survives base ⟨[.binding 1, .encode 2, .provider 3], true⟩

/-- Provider 3 with a non-waiting release policy at runtime and no mechanism of its own. -/
def provider3 : Entry :=
  { providerPolicy := some calm,
    declaration := { stated := some .class1NoHeap, policy := some calm } }
/-- A valid isolated release service. -/
def isolated (id : Nat) : Service :=
  ⟨id, .immediate, true, [.bounded, .releases, .transfers, .accounting, .health, .slots]⟩
/-- The runtime release key of provider 3. -/
def releaseKey : ScopeKey := ⟨.provider 3, .part, .release⟩
/-- Provider 3 at runtime, plus a startup-only disposition service 777 on the same provider. -/
def startupOnly : Route :=
  { base with
    providers := [(3, provider3)]
    setup := [{ actor := .provider 3, acquisition := calm, disposition := calm,
                service := some (isolated 777) }]
    guarantees := [⟨.provider 3, .part, .release, true, none⟩] }

-- LRC-23 / L04: startup-only evidence never establishes the runtime release row; an explicit
-- runtime-scoped mechanism does, and a startup-scoped one does not.
#guard !keyEstablished startupOnly releaseKey
#guard issues startupOnly .eachPart = [⟨1, some (.provider 3), .conflict releaseKey⟩]
#guard keyEstablished startupOnly ⟨.provider 3, .startup, .release⟩
#guard keyEstablished { startupOnly with scopedMechanisms := [⟨.provider 3, .part, .release, 5⟩] }
  releaseKey
#guard !keyEstablished { startupOnly with
    scopedMechanisms := [⟨.provider 3, .startup, .release, 5⟩] }
  releaseKey
#guard keyEstablished { startupOnly with mechanisms := [⟨.provider 3, .release, 5⟩] } releaseKey
#guard !keyEstablished { startupOnly with mechanisms := [⟨.provider 3, .release, 5⟩] }
  ⟨.provider 3, .startup, .acquire⟩

/-- Acquisition required on the binding with no mechanism. -/
def acquireKey : ScopeKey := ⟨.binding 1, .part, .acquire⟩
/-- A route that both omits the binding's class and leaves required acquisition unestablished. -/
def hidden : Route :=
  { route (part (some good) none none) quiet [.binding 1] with
    guarantees := [⟨.binding 1, .part, .acquire, true, none⟩] }

/-- The refusal summary: issue count, diagnostic keys and diagnostic status triples. -/
def refusalSummary (r : Route) : Option (List Issue × List (ScopeKey × Bool × Bool × Bool)) :=
  match prepare r with
  | .ok _ => none
  | .error e => some (e.issues, e.diagnostic.map fun c =>
      (c.request.key, c.request.required, c.established, c.admitted))

-- LRC-25 / L05 and `def~sdk-guarantee-scope-status~3`,
-- `req~sdk-heap-startup-report-guarantee-status~3`:
-- the caller receives the missing class and the conflict together, plus a `(true, false, false)`
-- diagnostic entry for the failing scope.
#guard refusalSummary hidden = some
  ([⟨1, some (.binding 1), .missingClass⟩, ⟨1, some (.binding 1), .conflict acquireKey⟩],
   [(acquireKey, true, false, false)])

/-- Pure report-content preview of a prepared route (not runtime emission; see `Transition`). -/
def report? (r : Route) : Option Report := (prepare r).toOption.map (startupReport r)

-- `req~sdk-heap-startup-report-class2-permit~3`: the reported permit identity is the name with the
-- validated build, version/patch and configuration, keyed by part.
#guard (report? base).map (·.permits) =
  some [(.binding 1, ⟨"lock", "middleware", "1.0.2", "eight-peers"⟩)]
#guard (report? (route (part none (some whole)) (part none (some whole))
    [.binding 1, .encode 2])).map
  (·.permits) = some [(.binding 1, ⟨"S", "middleware", "1.0.2", "eight-peers"⟩),
    (.encode 2, ⟨"S", "middleware", "1.0.2", "eight-peers"⟩)]

/-- The admitted base route with acquisition required and recorded. -/
def demanded : Route :=
  { base with guarantees := [⟨.binding 1, .part, .acquire, true, none⟩],
              mechanisms := [⟨.binding 1, .acquire, 7⟩] }

-- `def~sdk-guarantee-scope-status~3`: a required established scope of an admitted route reports
-- `(true, true, true)`; an unrequested established scope reports `(false, true, false)`.
#guard (report? demanded).any fun rep => rep.scopes.any fun c =>
  c.request.key == acquireKey && c.request.required && c.established && c.admitted
#guard (report? { base with mechanisms := [⟨.binding 1, .acquire, 7⟩] }).any fun rep =>
  rep.scopes.any fun c =>
    c.request.key == acquireKey && !c.request.required && c.established && !c.admitted

-- CA-02-B07 (CP2 / SG1): explicit survival domain covering a co-resident decoder fails when
-- co-resident Route A uses that decoder under a terminating Class 2 permit, naming process and
-- affected operation; unresolved or ambiguous members fail closed; safe co-resident succeeds;
-- local-only Route B preserves route-local Recoverable Exhaustion while A discloses exposure.
/-- A policy whose exhaustion can end the process. -/
def terminating : Policy := { calm with processLoss := some true }
/-- Terminating middleware path on decoder 2. -/
def termStep : Path := ⟨41, 12, 4, 22, terminating⟩
/-- Scope of decoder 2 on Route A (route 10) with terminating path. -/
def scDecA : Scope := ⟨10, .decode 2, peers, [termStep], []⟩
/-- Validated permit for Route A's terminating Class 2 decoder. -/
def permDecA : Permit := ⟨"dec-a", scDecA, .derived 1024, .derived 1280⟩
/-- Route A in process 7 using decoder 2 under a validated terminating Class 2 permit. -/
def routeA : Route :=
  { id := 10, process := 7, native := false, declared := some .class2PermittedMiddleware,
    transport := (10, { quiet with teardown := .absent }),
    wires := [⟨2, quiet,
      { middleware := some peers, paths := [termStep], teardown := .absent,
        declaration := { stated := some .class2PermittedMiddleware, paths := [termStep],
                         domains := [(12, 4)], permit := some permDecA } },
      false, true⟩],
    allocating := [.decode 2] }
/-- Safe co-resident Route A' in process 7 using decoder 2 with non-terminating Class 1 policy. -/
def routeASafe : Route :=
  { id := 11, process := 7, native := false, declared := some .class1NoHeap,
    transport := (11, quiet),
    wires := [⟨2, quiet, { quiet with teardown := .absent }, false, true⟩],
    allocating := [] }
/-- Route B in process 7 listing decoder 2 as unused locally and claiming survival over it. -/
def claimWithCo : SurvivalClaim := ⟨[.binding 20, .encode 2, .decode 2], true⟩
/-- Route B in process 7 with route-local recovery and an explicit co-resident survival claim. -/
def routeB : Route :=
  { id := 20, process := 7, native := false, declared := some .class1NoHeap,
    transport := (20, quiet),
    wires := [⟨2, quiet, { quiet with teardown := .absent }, true, false⟩],
    allocating := [],
    survival := [claimWithCo] }
/-- Local-only Route B control: requires route-local recovery on binding 20 without covering A. -/
def routeBLocal : Route :=
  let scB21 : Scope := ⟨21, .binding 21, peers, [step], []⟩
  let permB21 : Permit := ⟨"b-local", scB21, .derived 1024, .derived 1280⟩
  { id := 21, process := 7, native := false, declared := some .class2PermittedMiddleware,
    transport := (21, part (some permB21) none),
    wires := [⟨2, quiet, { quiet with teardown := .absent }, true, false⟩],
    allocating := [.binding 21],
    guarantees := [⟨.binding 21, .part, .recover, true, some 9⟩],
    survival := [⟨[.binding 21, .encode 2], true⟩] }

#guard (prepare routeA).toOption.isSome
#guard (report? routeA).any (fun rep => !rep.exposure.isEmpty)
-- Alone, unused `.decode 2` on Route B is unresolved (fail closed).
#guard !resolved routeB (.decode 2) && !survives routeB claimWithCo
#guard exposures routeB claimWithCo = [.unresolved (.decode 2)]
-- With co-resident Route A in process 7, Route B's survival fails naming process 7 and trigger 41.
#guard !survivesIn routeB [routeA] claimWithCo
#guard exposuresIn routeB [routeA] claimWithCo = [.coresident 7 10 (.decode 2) (some 41)]
-- With conflicting co-residents A and A', ambiguity is also flagged.
#guard .ambiguous 7 (.decode 2) ∈ exposuresIn routeB [routeA, routeASafe] claimWithCo
-- With safe co-resident Route A', survival succeeds while `derived?` stays used-only.
#guard survivesIn routeB [routeASafe] claimWithCo && derived? routeB = some .class1NoHeap
-- Local-only SG1 control: Route B keeps local recovery `(true, true, true)` and local survival.
#guard (prepare routeBLocal).toOption.isSome &&
  survivesIn routeBLocal [routeA] ⟨[.binding 21, .encode 2], true⟩

-- CA-02-B08: startup recovery checks allocations made by failure cleanup without conflating
-- acquisition-only or release-only queries.
/-- Startup source 5: recoverable acquisition, allocating cleanup with `processLoss=true`. -/
def badCleanupSite : SetupSite :=
  { actor := .source 5, acquisition := calm, disposition := terminating,
    dispositionAllocates := true }
/-- Startup source 5 with non-allocating failure cleanup (no exhaustion refusal needed). -/
def noAllocCleanupSite : SetupSite :=
  { actor := .source 5, acquisition := calm,
    disposition := { calm with exhaustion := none, processLoss := some true },
    dispositionAllocates := false }
/-- Startup source 5 whose acquisition waits while failure cleanup is immediate. -/
def slowAcqSite : SetupSite :=
  { actor := .source 5, acquisition := { calm with acquisition := .waits (some 1) none },
    disposition := calm, dispositionAllocates := false }

#guard !setupSupports ⟨.source 5, .startup, .recover, true, some 1⟩ badCleanupSite
#guard setupSupports ⟨.source 5, .startup, .acquire, true, some 1⟩ badCleanupSite
#guard setupSupports ⟨.source 5, .startup, .recover, true, some 1⟩ noAllocCleanupSite
#guard setupSupports ⟨.source 5, .startup, .release, true, some 1⟩ slowAcqSite
#guard !setupSupports ⟨.source 5, .startup, .acquire, true, some 1⟩ slowAcqSite

-- CA-02-B09: independent deferred frame return in `independentEndings` preserves the no-teardown
-- rule for `.decoded` destruction, while remaining observable at `.part` and `.trigger` scopes.
/-- A waiting deferred frame-return ending path. -/
def deferredReturn : Path :=
  ⟨55, 12, 4, 22, { calm with release := .waits (some 8) none }⟩
/-- Decoder with positive `.absent` teardown and one separate waiting frame-return ending. -/
def decWithReturn : Entry :=
  { independentEndings := [⟨deferredReturn, .ending⟩], teardown := .absent,
    declaration := { stated := some .class3SerializedAllocation,
                     domains := [(12, 4)], paths := [deferredReturn] } }
/-- Route using `decWithReturn`. -/
def returnRoute (gs : List Requirement) : Route :=
  { id := 30, native := false, declared := some .class3SerializedAllocation,
    transport := (30, quiet),
    wires := [⟨2, quiet, decWithReturn, false, true⟩],
    allocating := [.decode 2], guarantees := gs }

#guard (prepare (returnRoute [⟨.decode 2, .decoded, .cleanup, true, none⟩,
                              ⟨.decode 2, .decoded, .release, true, none⟩])).toOption.isSome
#guard !established (returnRoute []) ⟨.decode 2, .part, .release, true, some 1⟩
#guard !established (returnRoute []) ⟨.decode 2, .trigger 55, .release, true, some 1⟩
#guard !established (returnRoute []) ⟨.decode 2, .decoded, .acquire, true, some 1⟩

-- CA-02-B10: omission at an unused Class 2 site is allowed; a present invalid permit (wrong scope
-- or measured-only) is refused on both unused Class 2 and used Class 1 sites; a valid scoped
-- permit on an unused Class 2 site is accepted.
/-- Scope of unused Class 2 decoder 2 on route 1. -/
def scUnusedDec : Scope := ⟨1, .decode 2, peers, [step], []⟩
/-- Valid direct permit for unused Class 2 decoder 2 on route 1. -/
def validUnusedDec : Permit := ⟨"dec-ok", scUnusedDec, .derived 1024, .derived 1280⟩
/-- Route 1 with an unused Class 2 decoder carrying the supplied permit. -/
def unusedDecRoute (p : Option Permit) : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, part (some good) none),
    wires := [⟨2, quiet, part p none, true, false⟩],
    allocating := [.binding 1] }
/-- Route 1 with a used Class 1 encoder carrying an inapplicable permit. -/
def class1WithPermit : Route :=
  { id := 1, native := false, declared := some .class2PermittedMiddleware,
    transport := (1, part (some good) none),
    wires := [⟨2,
      { quiet with declaration := { quiet.declaration with permit := some measuredOnly } },
      quiet, true, false⟩],
    allocating := [.binding 1] }

#guard issues (unusedDecRoute none) .eachPart = []
#guard issues (unusedDecRoute (some validUnusedDec)) .eachPart = []
#guard issues (unusedDecRoute (some measuredOnly)) .eachPart = [⟨1, some (.decode 2), .permit⟩]
#guard issues (unusedDecRoute (some good)) .eachPart = [⟨1, some (.decode 2), .permit⟩]
#guard issues class1WithPermit .eachPart = [⟨1, some (.encode 2), .permit⟩]

-- Release-only dependencies retain their own wait and cleanup checks without inventing
-- allocation exhaustion. Reachable allocation in either phase is still checked.
private def recovery : Requirement := ⟨.source 5, .startup, .recover, true, some 1⟩
private def releaseOnly : SetupPath :=
  ⟨{ deferredReturn with policy :=
       { deferredReturn.policy with acquisition := .unsupported, exhaustion := none } }, .ending⟩

#guard let site := { noAllocCleanupSite with dispositionPaths := [releaseOnly] }
       setupSupports recovery site && !setupSupports { recovery with property := .release } site
#guard !setupSupports recovery
    { noAllocCleanupSite with dispositionPaths := [⟨termStep, .allocation⟩] } &&
  !setupSupports recovery { noAllocCleanupSite with acquisitionPaths := [⟨termStep, .both⟩] }

-- Only teardown dependencies affect destruction. Independent returns still affect the part.
private def coded (independent : Bool) : Route :=
  let e := { decWithReturn with
    teardown := .code calm
    teardownAllocates := false
    endings := if independent then [] else [⟨deferredReturn, .ending⟩]
    independentEndings := if independent then [⟨deferredReturn, .ending⟩] else [] }
  { returnRoute [⟨.decode 2, .decoded, .release, true, some 3⟩] with
    wires := [⟨2, quiet, e, false, true⟩] }

#guard (report? (coded false)).isNone && (report? (coded true)).isSome &&
  !established (coded true) ⟨.decode 2, .part, .release, true, some 3⟩ &&
  !established (coded true) ⟨.decode 2, .trigger 55, .release, true, some 3⟩

-- All citations of S must agree, including an unused direction. Omission remains permitted.
private def unusedShared (sh : Shared) : Route :=
  { unusedDecRoute none with wires := [⟨2, quiet, part none (some sh), true, false⟩] }

#guard let ghost := { scX with config := { tiny with build := "" }, paths := [] }
       let padded := { partialB with members := [scUnusedDec, ghost] }
       !padded.covers scUnusedDec && (prepare (unusedShared padded)).toOption.isNone
#guard let d := unusedShared ⟨"S", [scUnusedDec], .derived 1024, .derived 1280⟩
       (prepare d).toOption.isSome &&
         issues { d with transport := (1, part none (some soloB)) } .eachPart ==
           [⟨1, none, .sharedRecord "S"⟩]

-- R2-02 and R2-03. Keep allocation and release evidence separate in both phases.
private def acquire5 : Requirement := { recovery with property := .acquire }
private def cleanup5 : Requirement := { recovery with property := .cleanup }
private def slow71 : Policy := { calm with acquisition := .waits (some 71) (some true) }
private def disposing (p : Policy) : SetupSite := { badCleanupSite with disposition := p }

-- C3, C7. The same wait on the direct allocator or on any allocating edge fails.
#guard !setupSupports acquire5 (disposing slow71) &&
  setupSupports acquire5 { disposing slow71 with dispositionAllocates := false } &&
  setupSupports { acquire5 with property := .release } (disposing slow71)
#guard [SetupOp.allocation, .both, .ending].all fun op =>
  let dep : SetupPath := ⟨{ step with policy := slow71 }, op⟩
  let direct := disposing calm
  (setupSupports acquire5 { direct with dispositionPaths := [dep] } == (op == .ending)) &&
  (setupSupports acquire5 { direct with acquisitionPaths := [dep] } == (op == .ending))
#guard setupSupports recovery { disposing calm with dispositionPaths := [releaseOnly] }

-- C4, C9. Unknown or adverse evidence on either loss dimension defeats cleanup.
private def losses : List Policy :=
  [terminating, { calm with abnormalLoss := some true }, { calm with abnormalLoss := none },
    { calm with processLoss := none }]

#guard losses.all fun p =>
  !setupSupports cleanup5 (disposing p) &&
  setupSupports cleanup5 { disposing p with dispositionAllocates := false } &&
  [SetupOp.allocation, .both, .ending].all fun op =>
    let dep : SetupPath := ⟨{ termStep with policy := p }, op⟩
    setupSupports cleanup5 { disposing calm with dispositionPaths := [dep] } == (op == .ending)
#guard let p := { calm with exhaustion := none }
       let dep : SetupPath := ⟨{ step with policy := p }, .allocation⟩
       let s := { disposing p with dispositionPaths := [dep] }
       setupSupports cleanup5 s && !setupSupports recovery s
#guard setupSupports cleanup5 { disposing calm with acquisitionPaths := [⟨termStep, .allocation⟩] }
  && !setupSupports cleanup5 { disposing calm with acquisitionPaths := [⟨termStep, .both⟩] }

-- C5, C11. An independent return affects its trigger and part but never decoded destruction.
private def decodedClean : Requirement := ⟨.decode 2, .decoded, .cleanup, true, some 3⟩
private def destructorRoute (p : SetupPath) (independent : Bool := false) : Route :=
  let d : Entry := { decWithReturn with
    teardown := .code calm
    teardownAllocates := false
    endings := if independent then [] else [p]
    independentEndings := if independent then [p] else []
    declaration := { stated := some .class3SerializedAllocation,
                     domains := [(p.allocator, p.domain)], paths := [p.toPath] } }
  { returnRoute [decodedClean] with wires := [⟨2, quiet, d, false, true⟩] }

#guard losses.all fun p =>
  let dep : Path := { termStep with policy := p }
  let alt := destructorRoute dep true
  let direct := { quiet with
    teardown := Teardown.code p, teardownPaths := [dep], teardownAllocates := true }
  (report? (destructorRoute dep)).isNone &&
    (report? (destructorRoute ⟨dep, .allocation⟩)).isNone &&
    (report? (destructorRoute ⟨dep, .ending⟩)).isSome &&
    !destruction decodedClean direct &&
    destruction decodedClean { direct with teardownAllocates := false, teardownPaths := [] } &&
    (report? alt).isSome && !established alt { decodedClean with scope := .part } &&
    !established alt { decodedClean with scope := .trigger 41 }
#guard let safe : Path := { step with policy := { calm with exhaustion := none } }
       let exit : Path := { step with policy := { calm with cleanup := ⟨some false, some true⟩ } }
       (report? (destructorRoute safe)).isSome &&
         (report? (destructorRoute exit)).isNone &&
         (report? (destructorRoute ⟨exit, .ending⟩)).isNone

end Regression

/-! ## Systemic property wave SPW-1: exact reported permit identities -/

/-- Exact membership: a reported identity is keyed by a used Class 2 part with validated
middleware, and is either that part's direct permit under the permit's own configuration or its
shared reference under the part's configuration. -/
theorem permitIdentities_mem_iff (r : Route) (a : Actor) (pid : PermitIdentity) :
    (a, pid) ∈ permitIdentities r ↔
      ∃ site ∈ inventory r, site.used = true ∧
        actual site.entry = .class2PermittedMiddleware ∧ site.actor = a ∧
        ∃ c, site.entry.middleware = some c ∧
          ((∃ p, site.entry.declaration.permit = some p ∧ pid = .of p.name p.scope.config) ∨
            (∃ sh, site.entry.declaration.shared = some sh ∧ pid = .of sh.name c)) := by
  unfold permitIdentities
  simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨site, ⟨mem, used, level⟩, h⟩
    cases hm : site.entry.middleware with
    | none => simp [hm] at h
    | some c =>
      simp only [hm, List.mem_append, List.mem_map, Option.mem_toList, Prod.mk.injEq] at h
      refine ⟨site, mem, used, level, ?_⟩
      rcases h with ⟨p, hp, ha, hpid⟩ | ⟨sh, hs, ha, hpid⟩
      · exact ⟨ha, c, hm, Or.inl ⟨p, hp, hpid.symm⟩⟩
      · exact ⟨ha, c, hm, Or.inr ⟨sh, hs, hpid.symm⟩⟩
  · rintro ⟨site, mem, used, level, ha, c, hm, h⟩
    refine ⟨site, ⟨mem, used, level⟩, ?_⟩
    simp only [hm, List.mem_append, List.mem_map, Option.mem_toList, Prod.mk.injEq]
    rcases h with ⟨p, hp, hpid⟩ | ⟨sh, hs, hpid⟩
    · exact Or.inl ⟨p, hp, ha, hpid.symm⟩
    · exact Or.inr ⟨sh, hs, ha, hpid.symm⟩

/-- A used Class 2 part with a direct permit reports that permit under its own configuration. -/
theorem permitIdentities_direct (r : Route) (site : Site) (c : Configuration) (p : Permit)
    (mem : site ∈ inventory r) (used : site.used = true)
    (level : actual site.entry = .class2PermittedMiddleware)
    (middleware : site.entry.middleware = some c)
    (permit : site.entry.declaration.permit = some p) :
    (site.actor, PermitIdentity.of p.name p.scope.config) ∈ permitIdentities r :=
  (permitIdentities_mem_iff r _ _).mpr
    ⟨site, mem, used, level, rfl, c, middleware, Or.inl ⟨p, permit, rfl⟩⟩

/-- A used Class 2 part with a shared reference reports the shared name under the part's own
validated configuration. -/
theorem permitIdentities_shared (r : Route) (site : Site) (c : Configuration) (sh : Shared)
    (mem : site ∈ inventory r) (used : site.used = true)
    (level : actual site.entry = .class2PermittedMiddleware)
    (middleware : site.entry.middleware = some c)
    (shared : site.entry.declaration.shared = some sh) :
    (site.actor, PermitIdentity.of sh.name c) ∈ permitIdentities r :=
  (permitIdentities_mem_iff r _ _).mpr
    ⟨site, mem, used, level, rfl, c, middleware, Or.inr ⟨sh, shared, rfl⟩⟩

/-- Unused directions report no permit identity, whatever they declare. -/
theorem permitIdentities_unused (r : Route) (a : Actor) (pid : PermitIdentity)
    (unused : ∀ site ∈ inventory r, site.actor = a → site.used = false) :
    (a, pid) ∉ permitIdentities r := by
  intro h
  obtain ⟨site, mem, used, _, ha, _⟩ := (permitIdentities_mem_iff r a pid).mp h
  rw [unused site mem ha] at used
  cases used

/-- Parts outside Class 2 report no permit identity, even when they carry a permit. -/
theorem permitIdentities_other_class (r : Route) (a : Actor) (pid : PermitIdentity)
    (other : ∀ site ∈ inventory r, site.actor = a →
      actual site.entry ≠ .class2PermittedMiddleware) :
    (a, pid) ∉ permitIdentities r := by
  intro h
  obtain ⟨site, mem, _, level, ha, _⟩ := (permitIdentities_mem_iff r a pid).mp h
  exact other site mem ha level

/-- Without validated middleware no identity is reported, even for a named permit. -/
theorem permitIdentities_no_middleware (r : Route) (a : Actor) (pid : PermitIdentity)
    (absent : ∀ site ∈ inventory r, site.actor = a → site.entry.middleware = none) :
    (a, pid) ∉ permitIdentities r := by
  intro h
  obtain ⟨site, mem, _, _, ha, c, hm, _⟩ := (permitIdentities_mem_iff r a pid).mp h
  rw [absent site mem ha] at hm
  cases hm

/-- A route whose used parts are all outside Class 2 reports the empty identity list. -/
theorem permitIdentities_empty (r : Route)
    (none2 : ∀ site ∈ inventory r, site.used = true →
      actual site.entry ≠ .class2PermittedMiddleware) :
    permitIdentities r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a, pid⟩ h
  obtain ⟨site, mem, used, level, _⟩ := (permitIdentities_mem_iff r a pid).mp h
  exact none2 site mem used level

/-- Every reported identity is keyed by a part of the route inventory that is in use. -/
theorem permitIdentities_keyed (r : Route) (a : Actor) (pid : PermitIdentity)
    (h : (a, pid) ∈ permitIdentities r) :
    ∃ site ∈ inventory r, site.actor = a ∧ site.used = true ∧ site.entry.middleware.isSome := by
  obtain ⟨site, mem, used, _, ha, c, hm, _⟩ := (permitIdentities_mem_iff r a pid).mp h
  exact ⟨site, mem, ha, used, by simp [hm]⟩

end UPProtocol.Basics.Heap
