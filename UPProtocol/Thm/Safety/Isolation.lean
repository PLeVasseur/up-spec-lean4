import UPProtocol.Spec.Safety.Isolation

/-!
# Dependency isolation and integrity boundaries

## Main definitions
`servicesReady` requires a path for each protected operation and both services.

## Main theorems
`release_disjoint` and `lower_writer_copy` exclude overlap and unchecked access.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc
  `req~ssr-cleanup-wait-isolation-element-unrelated-returns~1`
* safety/requirements/up-rust/up-l1/integrity/integrity-levels-and-views.adoc
  `req~ssr-integrity-route-level~1`, `req~ssr-integrity-lower-writer-refused~1`
* safety/requirements/up-rust/up-l1/integrity/copy-route-acquisition.adoc
  `req~ssr-integrity-copy-acquire-own-storage~1`
-/

namespace UPProtocol.Safety

/-- An unknown or lower writer cannot rely on a bare shared view. -/
theorem lower_writer_copy (a : Access) (sender : Nat) (ok : access a sender = true)
    (low : rank a.writer < rank (some (reader a))) :
    a.protectedCopy = true ∧ a.immutable = true ∧ a.readerRegion ≠ a.peerRegion := by
  simp [access, Nat.not_le_of_lt low] at ok
  grind

/-- Every release path is disjoint from all other paths, including unrelated returns. -/
theorem release_disjoint (g : Graph) (p q : Path) (o : Owner) (ok : servicesReady g = true)
    (hp : p ∈ g.paths) (hq : q ∈ g.paths) (rel : p.operation = .release o) (ne : p ≠ q)
    (r : Nat) (occupied : r ∈ closure g p) : r ∉ closure g q := by
  simp only [servicesReady, Bool.and_eq_true] at ok
  have checks := List.all_eq_true.mp ok.2 p hp
  simp only [isolated, rel, Bool.and_eq_true] at checks
  have sep := List.all_eq_true.mp checks.2 q hq
  simp [ne, distinctPaths, List.all_eq_true] at sep
  exact sep r occupied

/-- Empty protected sets cannot authorize either owner service. -/
theorem deferred_coverage (g : Graph) (ok : servicesReady g = true) (op : Operation) :
    ∃ p ∈ g.paths, p.operation = op := by
  simp only [servicesReady, Bool.and_eq_true] at ok
  have required := ok.1.2
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at required
  rw [← List.mem_map]
  cases op with
  | release owner => cases owner <;> grind
  | _ => grind

/-- Every reserved slot has a dispatch path for its acquisition-time owner. -/
theorem slot_service (g : Graph) (slots i : Nat) (o : Owner) (h : coversSlots g slots = true)
    (bound : i < slots) :
    ∃ p ∈ g.paths, p.operation = .release o ∧ p.index = i := by
  have all := List.all_eq_true.mp h i (List.mem_range.mpr bound)
  have one := List.all_eq_true.mp all o (by cases o <;> simp)
  simpa [List.any_eq_true] using one

/-- Setup policy and memory access use the same QM default and transport declaration. -/
theorem reader_level (a : Access) :
    reader a = transportLevel a.level ∧ transportLevel none = .qm := ⟨rfl, rfl⟩

end UPProtocol.Safety
