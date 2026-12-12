import UPProtocol.Spec.Basics.HeapClasses
import UPProtocol.Thm.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and scoped establishment checks.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-route-class-checked~1`,
basics/resources/heap-refusals-and-reports.adoc:383–473,583–585,
`req~sdk-heap-missing-class-refused~1`, `req~sdk-heap-startup-report-class2-permit~1`,
`req~sdk-heap-startup-report-guarantee-status~1`,
basics/resources/resource-guarantees.adoc:29–76,107–207,257–347,
`req~sdk-guarantee-destructor-nothing-else~1`, `req~sdk-guarantee-policy-mechanism-established~1`,
basics/configurations.adoc, `req~sdk-owned-frame-extension-admitted-by-setup-checks~1`.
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

/-- Whenever attachment is required, the accepted part carries a matching permit. -/
theorem attached (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (need : needsPermit .eachPart site.actor (actual site.entry)) : covered r.id site := by
  have h := (inventory_checked w).2 site mem
  simp [faults, need] at h
  grind

/-- Each contributor retains its scoped permit even if a decoder raises the maximum. -/
theorem permit_survives (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (level : actual site.entry = .class2PermittedMiddleware) :
    site ∈ (startupReport r w).sites ∧ ∃ c p, site.entry.middleware = some c ∧
      site.entry.declaration.permit = some p ∧
      matchesScope ⟨r.id, site.actor, c, reached site.entry⟩ p := by
  have h := attached w site mem (by simp [needsPermit, level])
  simp [covered, Option.any_eq_true] at h
  exact ⟨mem, by grind⟩

/-- A06-S06. A serialized provider is outside the literal binding-only attachment rule. -/
theorem attachment_gap :
    needsPermit .bindingOnly (.provider 9) .class2PermittedMiddleware = false ∧
    needsPermit .eachPart (.provider 9) .class2PermittedMiddleware = true := by decide

/-- Per-part interpretation binds every Class 2 contributor to its own scope. -/
theorem each_part_covered (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (level : actual site.entry = .class2PermittedMiddleware) : covered r.id site :=
  attached w site mem (by simp [needsPermit, level])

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
      ∃ c p, site.entry.middleware = some c ∧ site.entry.declaration.permit = some p ∧
        matchesScope ⟨r.id, site.actor, c, reached site.entry⟩ p := by
  change derived r = _ at level
  unfold derived at level
  obtain ⟨site, mem, stated⟩ := List.mem_filterMap.mp (maximum_member _ level)
  obtain ⟨listed, used⟩ := List.mem_filter.mp mem
  rw [declaration_checked w site listed] at stated
  exact ⟨site, listed, used, (permit_survives w site listed (Option.some.inj stated)).2⟩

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

/-- W637 requires all mixed binding permit details even when Class 3 sets the maximum. -/
theorem mixed_report (w : Prepared r) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (bind : binding site.actor)
    (level : actual site.entry = .class2PermittedMiddleware) :
    let report := startupReport r w
    report.bindingAllocates ∧ site ∈ report.sites ∧
    (∃ c p, site.entry.middleware = some c ∧ site.entry.declaration.permit = some p ∧
      matchesScope ⟨r.id, site.actor, c, reached site.entry⟩ p) ∧
    ∀ path ∈ reached site.entry,
      (path.policy.processLoss ≠ some false → (site.actor, path) ∈ report.exposure) ∧
      (path.policy.exhaustion.isSome → (site.actor, path) ∈ report.failures) := by
  obtain ⟨listed, permit⟩ := permit_survives w site mem level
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
  left; left; left; left; right
  exact List.mem_flatMap.mpr ⟨site, mem, List.mem_map.mpr ⟨_, fault, rfl⟩⟩

/-- Each explicitly requested guarantee is supported by the policy and mechanism check. -/
theorem required_established (w : Prepared r) (g : Requirement)
    (mem : g ∈ r.guarantees) (req : g.required) : established r g := by
  have h := w.checked
  simp [issues] at h
  grind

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

/-- Every unestablished required scope appears by actor and name in the findings. -/
theorem named_conflict (r : Route) (req : Requirement) (mem : req ∈ r.guarantees)
    (needed : req.required) (bad : established r req = false) :
    ⟨r.id, some req.actor, .conflict req⟩ ∈ issues r .eachPart := by
  unfold issues
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨req, List.mem_filter.mpr ⟨mem, by simp [needed, bad]⟩, rfl⟩)

/-- A reported scope records established even for a guarantee nobody requested. -/
theorem scope_status (w : Prepared r) (g : Requirement) (mem : g ∈ assessed r) :
    ⟨g, established r g, g.required && established r g⟩ ∈ (startupReport r w).scopes :=
  List.mem_map.mpr ⟨g, mem, rfl⟩

/-- A route-wide mismatch does not retroactively make a part's own checks fail. -/
theorem independent_part (r : Route) (level : Option HeapClass) (site : Site) :
    let changed := { r with declared := level }
    inventory changed = inventory r ∧
      faults changed.id changed.native .eachPart site = faults r.id r.native .eachPart site :=
  ⟨rfl, rfl⟩

end UPProtocol.Basics.Heap
