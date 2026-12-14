import UPProtocol.Spec.Basics.HeapClasses
import UPProtocol.Thm.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and scoped establishment checks.
`allocation_declared`, `undeclared_refused`, `survival_composed` and `survival_domain`.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-route-class-checked~2`,
basics/resources/heap-refusals-and-reports.adoc:383–473,583–585,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-startup-report-class2-permit~2`,
`req~sdk-heap-startup-report-guarantee-status~2`,
basics/resources/resource-guarantees.adoc:29–77,108–208,258–348,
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

/-- Refusal always selects an applicable issue from this route's computed set. -/
theorem reason_applies (i : Issue) (h : prepare r = .error i) : i ∈ issues r .eachPart := by
  unfold prepare at h
  split at h
  · contradiction
  · rename_i he
    cases h
    simp [he]

/-- An admitted route contains a used wire, and every installed declaration passed. -/
theorem inventory_checked (w : Prepared r) :
    (∃ wire ∈ r.wires, wire.sends ∨ wire.receives) ∧
    ∀ site ∈ inventory r, faults r.id r.native .eachPart site = [] := by
  have h := w.checked
  simp [issues] at h
  grind

/-- The route cannot overstate or understate its used-part maximum. -/
theorem admitted_exact (w : Prepared r) : r.declared = some (startupReport r w).level := by
  have h := w.checked
  have compare : compareClass (derived r) r.declared = [] := by
    simp [issues] at h
    grind
  change r.declared = some (derived r)
  cases hc : r.declared <;> simp [compareClass, hc] at compare ⊢
  exact compare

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

/--  requires all mixed binding permit details even when Class 3 sets the maximum. -/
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
    ⟨r.id, some site.actor, .missingClass⟩ ∈ issues r a := by
  have fault : Cause.missingClass ∈ faults r.id r.native a site := by
    simp [faults, compareClass, absent]
  simp only [issues, List.mem_append]
  left; left; left; left; left; left; left; right
  exact List.mem_flatMap.mpr ⟨site, mem, List.mem_map.mpr ⟨_, fault, rfl⟩⟩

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
  simp only [issues, List.mem_append]
  left; left; left; right
  exact List.mem_map.mpr ⟨k, mem, rfl⟩

/-- An admitted route has no conflicting key. -/
theorem prepared_no_conflict (w : Prepared r) : conflicts r = [] := by
  have h := w.checked
  simp only [issues, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  exact h.1.1.1.2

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
    (mem : m ∈ serviceMechanisms r k) : ∃ svc : Service, svc.valid ∧ m = some svc.id := by
  unfold serviceMechanisms at mem
  split at mem
  · obtain ⟨svc, -, h⟩ := List.mem_filterMap.mp mem
    split at h
    · exact ⟨svc, by assumption, (Option.some.inj h).symm⟩
    · cases h
  · cases mem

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

/-- The three flags follow `def~sdk-guarantee-scope-status~2`: admitted exactly when required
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

/-- Every used allocating part of an admitted route is named in its route-level
allocation declaration, independently of the class maximum. -/
theorem allocation_declared (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (allocates : actual site.entry ≠ .class1NoHeap) :
    site.actor ∈ r.allocating := by
  have h := w.checked
  have listed : site.actor ∈ allocators r :=
    List.mem_map.mpr ⟨site, List.mem_filter.mpr ⟨mem, by simp [used, allocates]⟩, rfl⟩
  simp only [issues, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  have := h.1.1.2 _ listed
  simpa using this

/-- The declaration never names a part that is unused or does not allocate. -/
theorem allocation_exact (w : Prepared r) (a : Actor) (mem : a ∈ r.allocating) :
    a ∈ allocators r := by
  have h := w.checked
  simp only [issues, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  have := h.1.2 _ mem
  simpa using this

/-- Agreement of the declared and derived maxima alone cannot authorize a route: an
omitted allocating part is always reported by name. -/
theorem undeclared_refused (r : Route) (ch : Attachment) (a : Actor) (listed : a ∈ allocators r)
    (missing : a ∉ r.allocating) : ⟨r.id, some a, .undeclaredAllocation⟩ ∈ issues r ch := by
  simp only [issues, List.mem_append]
  left; left; right
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨listed, by simpa using missing⟩, rfl⟩

/-- A required process survival claim holds on an admitted route as a composition. -/
theorem survival_composed (w : Prepared r) (c : SurvivalClaim) (mem : c ∈ r.survival)
    (needed : c.required) : survives r c := by
  have h := w.checked
  simp only [issues, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  have := h.2 _ mem
  simpa [needed] using this

/-- Survival covers every used part, so a local fact about one part never
suffices; every covered provider's own policy, including cleanup, is also locally
non-terminating even when it has no allocating path. -/
theorem survival_domain (r : Route) (c : SurvivalClaim) (ok : survives r c) (s : Site)
    (mem : s ∈ inventory r) (used : s.used) :
    s.actor ∈ c.domain ∧ (∀ p ∈ reached s.entry, localNonTermination p.policy) ∧
      providerLocal s := by
  simp only [survives, exposures, List.isEmpty_iff, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at ok
  have h := ok.1 s (List.mem_filter.mpr ⟨mem, by simp [used]⟩)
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

/-- A failing required survival claim is refused by name with its exposed operations. -/
theorem survival_refused (r : Route) (ch : Attachment) (c : SurvivalClaim) (mem : c ∈ r.survival)
    (needed : c.required) (bad : survives r c = false) :
    ⟨r.id, none, .survival c (exposures r c)⟩ ∈ issues r ch := by
  simp only [issues, List.mem_append]
  right
  exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨mem, by simp [needed, bad]⟩, rfl⟩

/-- The report keeps each survival claim with its composed result. -/
theorem report_survival (w : Prepared r) (c : SurvivalClaim) (mem : c ∈ r.survival) :
    (c, survives r c) ∈ (startupReport r w).survival :=
  List.mem_map.mpr ⟨c, mem, rfl⟩

end UPProtocol.Basics.Heap
