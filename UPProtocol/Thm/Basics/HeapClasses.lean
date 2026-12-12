import UPProtocol.Spec.Basics.HeapClasses
import UPProtocol.Thm.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and the three reporting gap controls.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:65–96,137–228,405–508,629–638,
`req~sdk-heap-route-class-checked~1`,
basics/resources/heap-refusals-and-reports.adoc:64–257,353–580,
`req~sdk-heap-missing-class-refused~1`, basics/resources/resource-guarantees.adoc:70–118,250–339,
basics/configurations.adoc:363–379, `req~sdk-owned-frame-extension-admitted-by-setup-checks~1`.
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

variable {r : Route} {a : Attachment}

/-- Refusal always selects an applicable issue from this route's computed set. -/
theorem reason_applies (i : Issue) (h : prepare r a = .error i) : i ∈ issues r a := by
  unfold prepare at h
  split at h
  · contradiction
  · rename_i he
    cases h
    simp [he]

/-- An admitted route contains a used wire, and every installed declaration passed. -/
theorem inventory_checked (w : Prepared r a) :
    (∃ wire ∈ r.wires, wire.sends ∨ wire.receives) ∧
    ∀ site ∈ inventory r, faults r.id r.native a site = [] := by
  have h := w.checked
  simp [issues] at h
  grind

/-- The route cannot overstate or understate its used-part maximum. -/
theorem admitted_exact (w : Prepared r a) : r.declared = some (startupReport r w).level := by
  have h := w.checked
  have compare : compareClass (derived r) r.declared = [] := by
    simp [issues] at h
    grind
  change r.declared = some (derived r)
  cases hc : r.declared <;> simp [compareClass, hc] at compare ⊢
  exact compare

/-- Every used declaration contributes to the admitted maximum. -/
theorem covers_part (w : Prepared r a) (site : Site) (mem : site ∈ inventory r)
    (used : site.used) (c : HeapClass) (stated : site.entry.declaration.stated = some c) :
    rank c ≤ rank (startupReport r w).level := by
  apply includes_each
  exact List.mem_filterMap.mpr ⟨site, List.mem_filter.mpr ⟨mem, used⟩, stated⟩

/-- Both unused and used declarations must agree with the independently prepared lifecycle. -/
theorem declaration_checked (w : Prepared r a) (site : Site) (mem : site ∈ inventory r) :
    site.entry.declaration.stated = some (actual site.entry) := by
  have h := (inventory_checked w).2 site mem
  have c : compareClass (actual site.entry) site.entry.declaration.stated = [] := by
    simp [faults] at h
    grind
  cases hc : site.entry.declaration.stated <;> simp [compareClass, hc] at c ⊢
  exact c

/-- Whenever attachment is required, the accepted part carries a matching permit. -/
theorem attached (w : Prepared r a) (site : Site) (mem : site ∈ inventory r)
    (need : needsPermit a site.actor (actual site.entry)) : covered r.id site := by
  have h := (inventory_checked w).2 site mem
  simp [faults, need] at h
  grind

/-- The binding's exact permit and its full scope survive even if a decoder raises the maximum. -/
theorem permit_survives (w : Prepared r a) (site : Site) (mem : site ∈ inventory r)
    (bind : binding site.actor) (level : actual site.entry = .class2PermittedMiddleware) :
    site ∈ (startupReport r w).sites ∧ ∃ c p, site.entry.middleware = some c ∧
      site.entry.declaration.permit = some p ∧
      matchesScope ⟨r.id, site.actor, c, reached site.entry⟩ p := by
  have h := attached w site mem (by simp [needsPermit, level, bind])
  simp [covered, Option.any_eq_true] at h
  exact ⟨mem, by grind⟩

/-- A01-S03. A serialized provider is outside the literal binding-only attachment rule. -/
theorem attachment_gap :
    needsPermit .bindingOnly (.provider 9) .class2PermittedMiddleware = false ∧
    needsPermit .eachPart (.provider 9) .class2PermittedMiddleware = true := by decide

/-- Per-part interpretation binds every Class 2 contributor to its own scope. -/
theorem each_part_covered (w : Prepared r .eachPart) (site : Site) (mem : site ∈ inventory r)
    (level : actual site.entry = .class2PermittedMiddleware) : covered r.id site :=
  attached w site mem (by simp [needsPermit, level])

/-- A01-S08. Folding all directions would inflate a receive-only route's class. -/
theorem unused_gap :
    highest [.class1NoHeap, .class3SerializedAllocation, .class1NoHeap] =
      .class3SerializedAllocation ∧
    highest [.class1NoHeap, .class1NoHeap] = .class1NoHeap := by decide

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

/-- A01-S09. The class-only condition loses a surviving permit on a mixed Class 3 route. -/
theorem mixed_gap (site : Site) (u : site.used) (p : site.entry.declaration.permit.isSome) :
    detailsRequired false .class3SerializedAllocation site = false ∧
    detailsRequired true .class3SerializedAllocation site = true := by
  simp [detailsRequired, u, p]

/-- The stronger report retains the full approved record, regardless of maximum class. -/
theorem mixed_report (w : Prepared r a) (site : Site) (mem : site ∈ inventory r)
    (u : site.used) (p : site.entry.declaration.permit.isSome) :
    site ∈ (startupReport r w).sites ∧ detailsRequired true (startupReport r w).level site := by
  exact ⟨mem, by simp [detailsRequired, u, p]⟩

/-- A native route excludes an allocating nonbinding direction or provider in use. -/
theorem native_inputs (w : Prepared r a) (native : r.native) (s : Site) (mem : s ∈ inventory r)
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
theorem required_established (w : Prepared r a) (g : Requirement)
    (mem : g ∈ r.guarantees) (req : g.required) : established r g := by
  have h := w.checked
  simp [issues] at h
  grind

/-- The mixed-reporting gap has a concrete binding record with a named permit. -/
theorem mixed_witness :
    let clear : Ending := ⟨some false, some false⟩
    let policy : Policy :=
      ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
        clear, clear, clear, some [1]⟩
    let path : Path := ⟨7, 1, 2, 3, policy⟩
    let scope : Scope := ⟨1, .binding 2, peers, [path]⟩
    let permit : Permit := ⟨"connections", scope, .derived 1024, .derived 1280⟩
    let decl : Declaration :=
      { stated := some .class2PermittedMiddleware, paths := [path],
        domains := [(1, 2)], permit := some permit }
    let site : Site :=
      ⟨.binding 2, true, { paths := [path], middleware := some peers, declaration := decl }⟩
    let level := highest [.class2PermittedMiddleware, .class3SerializedAllocation]
    detailsRequired false level site = false ∧ detailsRequired true level site = true := by
  decide

end UPProtocol.Basics.Heap
