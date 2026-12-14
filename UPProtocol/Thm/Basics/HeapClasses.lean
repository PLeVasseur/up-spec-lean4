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

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-route-class-checked~2`,
basics/resources/heap-refusals-and-reports.adoc:383–473,583–585,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-startup-report-class2-permit~3`,
`req~sdk-heap-startup-report-guarantee-status~3`,
basics/resources/resource-guarantees.adoc:29–77,108–208,258–348,
`def~sdk-guarantee-scope-status~3`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`, `req~sdk-guarantee-deployed-scope~1`,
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
  unfold prepare at h
  split at h
  · contradiction
  · rename_i i is he
    cases h
    exact ⟨rfl, by simp [he]⟩

/-- Every issue of an admitted route is absurd: the computed set is empty. -/
theorem no_issue (w : Prepared r) {i : Issue} (h : i ∈ issues r .eachPart) : False := by
  rw [w.checked] at h
  cases h

/-- A part fault appears in the route's findings, attributed to its part. -/
theorem part_issue (r : Route) (ch : Attachment) (site : Site) (mem : site ∈ inventory r)
    (c : Cause) (fault : c ∈ faults r.id r.native ch site) :
    ⟨r.id, some site.actor, c⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some site.actor, c⟩ : Issue) ∈ (inventory r).flatMap fun site =>
      (faults r.id r.native ch site).map (fun c => ⟨r.id, some site.actor, c⟩) :=
    List.mem_flatMap.mpr ⟨site, mem, List.mem_map.mpr ⟨_, fault, rfl⟩⟩
  simp only [issues, List.mem_append]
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
  simp [issues] at h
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
  simp only [issues, List.mem_append]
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

/-- An unused direction never needs a permit, even when it states Class 2. -/
theorem unused_no_permit (route : Nat) (native : Bool) (choice : Attachment) (site : Site)
    (unused : site.used = false) : Cause.permit ∉ faults route native choice site := by
  simp [faults, unused, compareClass]
  grind

/-- Each contributor retains its scoped permit even if a decoder raises the maximum. -/
theorem permit_survives (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (level : actual site.entry = .class2PermittedMiddleware) :
    site ∈ (startupReport r w).sites ∧ ∃ c, site.entry.middleware = some c ∧
      coveredBy (siteScope r.id site c) site.entry.declaration := by
  have h := attached w site mem used (by simp [needsPermit, level])
  simp only [covered, Option.any_eq_true] at h
  exact ⟨mem, h⟩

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
  simp only [covered, Option.any_eq_true] at h
  obtain ⟨c, hc, hcov⟩ := h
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
    change (!(reached r.transport.2).isEmpty) = true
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
  exact ok.1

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

/-- Positive setup evidence for the only matching source establishes acquisition. -/
theorem setup_acquisition (r : Route) (s : SetupSite) (id mechanism : Nat)
    (only : r.setup = [s]) (who : s.actor = .source id)
    (fast : s.acquisition.acquisition = .immediate) :
    established r ⟨.source id, .startup, .acquire, true, some mechanism⟩ := by
  simp [established, only, who, setupSupports, enforced, supports, fast]

/-- Any waiting startup source defeats its acquisition claim. -/
theorem startup_wait (r : Route) (s : SetupSite) (id mechanism : Nat)
    (mem : s ∈ r.setup) (who : s.actor = .source id)
    (waits : s.acquisition.acquisition ≠ .immediate) :
    established r ⟨.source id, .startup, .acquire, true, some mechanism⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp [established, setupSupports, enforced, supports, serviced] at h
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
  simp only [issues, List.mem_append]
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
  · simp only [statusRow, probe] at h ⊢
    simp [h]
  · simp only [statusRow] at h ⊢
    simp [h]

/-- On an admitted route every required request reports `(true, true, true)`. -/
theorem required_admitted (w : Prepared r) (q : Requirement) (mem : q ∈ r.guarantees)
    (req : q.required) :
    statusRow r q.key ∈ (startupReport r w).scopes ∧ (statusRow r q.key).request.required ∧
      (statusRow r q.key).established ∧ (statusRow r q.key).admitted := by
  have kr : keyRequired r q.key = true := List.any_eq_true.mpr ⟨q, mem, by simp [req]⟩
  have est : keyEstablished r q.key = true := required_established w q mem req
  have ok : (issues r .eachPart).isEmpty = true := by simp [w.checked]
  refine ⟨scope_status w _ (requested_candidate r q mem) (by simp [active, kr]), ?_, ?_, ?_⟩ <;>
    simp [statusRow, probe, kr, est, ok]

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
  simp only [issues, List.mem_append]
  simp only [hx, true_or, or_true]

/-- A declared allocation for a part that is unused or does not allocate is reported by name. -/
theorem spurious_refused (r : Route) (ch : Attachment) (a : Actor) (declared : a ∈ r.allocating)
    (absent : a ∉ allocators r) : ⟨r.id, some a, .spuriousAllocation⟩ ∈ issues r ch := by
  have hx : (⟨r.id, some a, .spuriousAllocation⟩ : Issue) ∈
      (r.allocating.filter (fun a => !(allocators r).contains a)).map
        (fun a => (⟨r.id, some a, .spuriousAllocation⟩ : Issue)) :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨declared, by simpa using absent⟩, rfl⟩
  simp only [issues, List.mem_append]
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
  have hx : (⟨r.id, none, .survival c (exposures r c)⟩ : Issue) ∈
      (r.survival.filter (fun c => c.required && !survives r c)).map
        (fun c => Issue.mk r.id none (.survival c (exposures r c))) :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨mem, by simp [needed, bad]⟩, rfl⟩
  simp only [issues, List.mem_append]
  simp only [hx, true_or, or_true]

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
  simp only [survives, exposures, List.isEmpty_iff, List.append_eq_nil_iff,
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

/-- A surviving claim names only actors that resolve to an explicit inventory part or setup site,
so an unknown co-resident can never be silently absorbed into the domain. -/
theorem survival_resolved (r : Route) (c : SurvivalClaim) (ok : survives r c) (a : Actor)
    (mem : a ∈ c.domain) : resolved r a := by
  simp only [survives, exposures, List.isEmpty_iff, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at ok
  have := ok.2 a mem
  simpa using this

/-- The report keeps each survival claim with its composed result. -/
theorem report_survival (w : Prepared r) (c : SurvivalClaim) (mem : c ∈ r.survival) :
    (c, survives r c) ∈ (startupReport r w).survival :=
  List.mem_map.mpr ⟨c, mem, rfl⟩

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
  simp only [covered, Option.any_eq_true] at cov
  obtain ⟨c, hc, cov⟩ := cov
  have sj : suppliedJustified (siteScope r.id site c) site.entry.declaration := by
    simp only [attachmentsValid, hc, Option.all_some] at valid
    exact valid
  refine ⟨c, hc, fun p hp => ?_, fun sh hs => ?_⟩
  · cases hs : site.entry.declaration.shared with
    | none => simpa [coveredBy, hp, hs] using cov
    | some sh => simp only [suppliedJustified, hp, hs, Bool.and_eq_true] at sj; exact sj.1
  · cases hp : site.entry.declaration.permit with
    | none => simpa [coveredBy, hp, hs] using cov
    | some p => simp only [suppliedJustified, hp, hs, Bool.and_eq_true] at sj; exact sj.2

/-- A shared-record finding appears in the route's findings. -/
theorem shared_issue (r : Route) (ch : Attachment) (i : Issue) (mem : i ∈ sharedFaults r) :
    i ∈ issues r ch := by
  simp only [issues, List.mem_append]
  simp only [mem, or_true]

/-- Each shared name on an admitted route resolves to one reconciled record (LRC-18): every
actual referencing participant cites the identical record, and that record's members are exactly
the participants' scopes from the independent inventory. -/
theorem shared_reconciled (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (c : Configuration) (hc : site.entry.middleware = some c) (sh : Shared)
    (hs : site.entry.declaration.shared = some sh) :
    (∀ x ∈ participantsOf r sh.name, x.1 = sh) ∧
      sh.reconciles ((participantsOf r sh.name).map (·.2)) := by
  have hp : (sh, siteScope r.id site c) ∈ participantsOf r sh.name := by
    refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨site, List.mem_filter.mpr ⟨mem, used⟩, ?_⟩,
      by simp⟩
    simp [hc, hs]
  have hn : sh.name ∈ uniq ((sharedParticipants r).map (·.1.name)) :=
    (mem_uniq _ _).mpr (List.mem_map.mpr ⟨_, (List.mem_filter.mp hp).1, rfl⟩)
  have hr : sharedReconciled r sh.name = true := by
    cases h : sharedReconciled r sh.name
    · have hx : (⟨r.id, none, .sharedRecord sh.name⟩ : Issue) ∈ sharedFaults r :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hn, by simp [h]⟩, rfl⟩
      exact (no_issue w (shared_issue r .eachPart _ hx)).elim
    · rfl
  simp only [sharedReconciled, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  exact ⟨fun x hx => hr.1 x hx _ hp, hr.2 _ hp⟩

/-- The combined bounds of every shared record on an admitted route are recomputed from the
actual participating scopes, so no participant can understate the combined demand. -/
theorem shared_bounds (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (c : Configuration) (hc : site.entry.middleware = some c) (sh : Shared)
    (hs : site.entry.declaration.shared = some sh) :
    let actual := (participantsOf r sh.name).map (·.2)
    sh.live = .derived (actual.map fun m => m.config.active * m.config.unitBytes).sum ∧
    sh.peak = .derived (actual.map fun m => m.config.limit * m.config.unitBytes).sum :=
  (reconciled_bounds _ _ (shared_reconciled w site mem used c hc sh hs).2).2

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
  exact ⟨List.mem_map.mpr ⟨k, mem, rfl⟩, rfl, by simp [statusRow, probe, kr],
    by simp [statusRow, ke], by simp [statusRow, ke]⟩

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
    setup := [⟨.provider 3, calm, calm, some (isolated 777)⟩]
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

/-- The report of an admitted route, if admitted. -/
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

end Regression

end UPProtocol.Basics.Heap
