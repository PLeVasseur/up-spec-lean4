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

/-- A missing slot table cannot witness release service. -/
theorem zero_slots_refused (g : Graph) : coversSlots g 0 = false := by simp [coversSlots]

/-- Every reserved slot has a dispatch path for its acquisition-time owner. -/
theorem slot_service (g : Graph) (slots i : Nat) (o : Owner) (h : coversSlots g slots = true)
    (bound : i < slots) :
    ∃ p ∈ g.paths, p.operation = .release o ∧ p.index = i := by
  have all := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 i (List.mem_range.mpr bound)
  have one := List.all_eq_true.mp all o (by cases o <;> simp)
  simpa [List.any_eq_true] using one

/-- Setup policy and memory access use the same QM default and transport declaration. -/
theorem reader_level (a : Access) :
    reader a = transportLevel a.level ∧ transportLevel none = .qm := ⟨rfl, rfl⟩

/-! ### `expand` universal reachability, deduplication and closure theorems -/

/-- Zero expansion steps return the initial resource list verbatim. -/
theorem expand_zero (edges : List (Nat × Nat)) (rs : List Nat) :
    expand edges 0 rs = rs := rfl

private theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  simp

private theorem eraseDups_loop_nodup (xs acc : List Nat) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (fun x y => x == y) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    rw [List.eraseDupsBy.loop]
    exact List.pairwise_reverse.mpr (h.imp fun ne => Ne.symm ne)
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    cases hx : acc.any (fun y => x == y) with
    | false =>
      apply ih
      refine List.nodup_cons.mpr ⟨fun mem => ?_, h⟩
      have yes : acc.any (fun y => x == y) = true :=
        List.any_eq_true.mpr ⟨x, mem, by simp⟩
      simp [hx] at yes
    | true => exact ih acc h

private theorem eraseDups_nodup (xs : List Nat) : xs.eraseDups.Nodup :=
  eraseDups_loop_nodup xs [] List.nodup_nil

/-- Every initial resource remains present after any number of `expand` steps. -/
theorem expand_subset (edges : List (Nat × Nat)) (n : Nat) (rs : List Nat) (r : Nat)
    (hMem : r ∈ rs) : r ∈ expand edges n rs := by
  induction n generalizing rs with
  | zero => exact hMem
  | succ k ih =>
    unfold expand
    apply ih
    rw [mem_eraseDups_iff]
    exact List.mem_append_left _ hMem

/-- One expansion step reaches every direct outgoing neighbor `dst` of any `src ∈ rs`, and
retains it across any further steps `n`. -/
theorem expand_step_edge (edges : List (Nat × Nat)) (n : Nat) (rs : List Nat)
    (src dst : Nat) (hSrc : src ∈ rs) (hEdge : (src, dst) ∈ edges) :
    dst ∈ expand edges (n + 1) rs := by
  unfold expand
  apply expand_subset
  rw [mem_eraseDups_iff]
  apply List.mem_append_right
  rw [List.mem_filterMap]
  exact ⟨(src, dst), hEdge, by simp [hSrc]⟩

/-- Two expansion steps reach every two-hop transitive dependency `a → b → c`. -/
theorem expand_two_hop (edges : List (Nat × Nat)) (n : Nat) (rs : List Nat)
    (a b c : Nat) (hA : a ∈ rs) (hAB : (a, b) ∈ edges) (hBC : (b, c) ∈ edges) :
    c ∈ expand edges (n + 2) rs := by
  change c ∈ expand edges (n + 1)
    ((rs ++ edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none).eraseDups)
  have hB : b ∈
      (rs ++ edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none).eraseDups := by
    rw [mem_eraseDups_iff]
    apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨(a, b), hAB, by simp [hA]⟩
  exact expand_step_edge edges n _ b c hB hBC

/-- With no outgoing edges outside `rs`, `expand` adds no spurious resources (exact fixed point on
membership). -/
theorem expand_closed_mem_iff (edges : List (Nat × Nat)) (n : Nat) (rs : List Nat)
    (hClosed : ∀ e ∈ edges, e.1 ∈ rs → e.2 ∈ rs) (r : Nat) :
    r ∈ expand edges n rs ↔ r ∈ rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ k ih =>
    unfold expand
    have hStep : ∀ x, x ∈
        (rs ++ edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none).eraseDups ↔
        x ∈ rs := by
      intro x
      rw [mem_eraseDups_iff, List.mem_append, List.mem_filterMap]
      constructor
      · rintro (hx | ⟨⟨s, d⟩, hMem, hIf⟩)
        · exact hx
        · by_cases hs : s ∈ rs
          · simp [hs] at hIf
            cases hIf
            exact hClosed (s, x) hMem hs
          · simp [hs] at hIf
      · exact Or.inl
    have hClosed' : ∀ e ∈ edges,
        e.1 ∈
          (rs ++ edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none).eraseDups →
        e.2 ∈
          (rs ++ edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none).eraseDups :=
      fun e he h1 => (hStep e.2).mpr (hClosed e he ((hStep e.1).mp h1))
    rw [ih _ hClosed', hStep]

/-- Expanding along an empty edge list preserves exact membership for every step count. -/
theorem expand_nil_edges_mem (n : Nat) (rs : List Nat) (r : Nat) :
    r ∈ expand [] n rs ↔ r ∈ rs :=
  expand_closed_mem_iff [] n rs (fun _ h => by cases h) r

/-- Every positive expansion step (`n + 1`) produces a duplicate-free (`Nodup`) list. -/
theorem expand_nodup_succ (edges : List (Nat × Nat)) (n : Nat) (rs : List Nat) :
    (expand edges (n + 1) rs).Nodup := by
  induction n generalizing rs with
  | zero =>
    unfold expand expand
    exact eraseDups_nodup _
  | succ k ih =>
    exact ih _

end UPProtocol.Safety
