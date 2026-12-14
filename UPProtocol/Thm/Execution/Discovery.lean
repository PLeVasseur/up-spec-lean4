import UPProtocol.Spec.Execution.Discovery

/-!
# Complete search, provenance ranking, integrated refresh and full-scope reconciliation

## Main theorems
`unique_keys` and `key_membership` establish set semantics under provenance- and writer-ranked
selection. `bestForKey_perm` proves permutation invariance for well-formed finite sets, and
`hidden_winner_no_substitute` proves no lower-ranked substitute is emitted when the winner is
hidden. `residence_bound` proves strict half-open lifetime from response creation.
`outranks_wins_either_order` proves provenance/writer/recency precedence independent of list order.
`authorized_resolveWith` and `reconciliation_visit_branch_only` prove every emitted item —
including refreshed data — is authorized and respects admitted branch scope.
`upwardChanges_suppresses_unchanged_winner`, `upwardChanges_replaces_from_survivor`,
`reconcile_advertised_local`, and `propagate_stream_preserves_other_writers` prove
branch-winner-governed upward replication, advertised locality for unaffected keys, and
other-writer slice preservation at the parent; `reconcile_upward_winner_and_parent_preservation`
provides a concrete trace witness.
`consumed_parent_requires_positive_dispatch`, `parent_localAuth_loses_to_child_branch`,
`unassured_hop_fails_immediately`, and `no_premature_completed_result_on_incomplete_branch`
prove dispatch evidence, hop provenance reclassification, complete-visibility assurance, and
failed-branch termination (`dsn~discovery-recursive-async~5`,
`dsn~discovery-recursive-budget-propagation~2`).
`propagateDelayed_no_extension` proves no lifetime extension across any permitted delivery delay
within the declared maximum replication delay bound.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:58-140,193-268
* up-l3/udiscovery/v3/service.adoc:47-217,255-395,451-651,875-971
  (`dsn~discovery-query-evaluation-order~2`, `dsn~discovery-getservicetopics-wildcard-support~3`,
  `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
  `dsn~discovery-recursive-async~5`, `dsn~discovery-recursive-budget-propagation~2`,
  `dsn~discovery-recursive-failed-branch-status~2`,
  `dsn~discovery-recursive-failed-branch-stop~1`,
  `dsn~discovery-recursive-parent-full-visibility-assured~1`,
  `dsn~discovery-recursive-caller-visibility-at-child~1`,
  `dsn~discovery-recursive-merge-precedence~3`,
  `dsn~discovery-setservicetopic-update~4`,
  `dsn~discovery-setservicetopic-update-finite-entry-ttl~1`,
  `dsn~discovery-setservicetopic-update-subsecond-not-sent~1`,
  `dsn~discovery-setservicetopic-update-forever~2`,
  `def~discovery-upward-candidate-set~1`,
  `dsn~discovery-upward-replication-branch-winner~1`,
  `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
  `dsn~discovery-upward-replication-last-winner-removed~1`,
  `dsn~discovery-data-reconciliation-replicator-api~3`)
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

private theorem provenance_rank_inj (a b : Provenance) (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [Provenance.rank] at h ⊢

private theorem writerOutranks_irrefl (a : Entry) : a.writerOutranks a = false := by
  simp [Entry.writerOutranks]

private theorem writerOutranks_asym (a b : Entry) (h : a.writerOutranks b = true) :
    b.writerOutranks a = false := by
  unfold Entry.writerOutranks at h ⊢
  cases h1 : decide (a.provenance.rank < b.provenance.rank) <;>
  cases h2 : (a.provenance.rank == b.provenance.rank) <;>
  cases h3 : decide (a.branchPriority < b.branchPriority) <;>
  cases h4 : (a.branchPriority == b.branchPriority) <;>
  cases h5 : decide (a.writer < b.writer) <;>
    simp_all <;> omega

private theorem writerOutranks_trans (a b c : Entry)
    (hab : a.writerOutranks b = true) (hbc : b.writerOutranks c = true) :
    a.writerOutranks c = true := by
  unfold Entry.writerOutranks at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  omega

private theorem writerOutranks_trich (a b : Entry)
    (hne : (a.provenance, a.writer) ≠ (b.provenance, b.writer)) :
    a.writerOutranks b = true ∨ b.writerOutranks a = true := by
  have hdiff : a.provenance.rank ≠ b.provenance.rank ∨ a.writer ≠ b.writer := by
    by_cases hp : a.provenance = b.provenance
    · right; intro hw; exact hne (Prod.ext hp hw)
    · left; intro hr; exact hp (provenance_rank_inj _ _ hr)
  unfold Entry.writerOutranks
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem mem_distinctWriters (pws : List (Provenance × Nat)) (pw : Provenance × Nat) :
    pw ∈ distinctWriters pws ↔ pw ∈ pws := by
  induction pws with
  | nil => simp [distinctWriters]
  | cons x xs ih =>
    simp only [distinctWriters, List.mem_cons]
    by_cases h : pw = x
    · simp [h]
    · simp [h, ih]

private theorem latestForWriter_props (k : Uri) (p : Provenance) (w : Nat) (es : List Entry)
    (e : Entry) (h : latestForWriter k p w es = some e) :
    e ∈ es ∧ e.key = k ∧ e.provenance = p ∧ e.writer = w := by
  induction es generalizing e with
  | nil => simp [latestForWriter] at h
  | cons x xs ih =>
    unfold latestForWriter at h
    cases hb : latestForWriter k p w xs with
    | none =>
      simp only [hb] at h
      split at h
      · rename_i hmatch
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        exact ⟨List.mem_cons_self, hmatch.1.1, hmatch.1.2, hmatch.2⟩
      · cases h
    | some b =>
      simp only [hb] at h
      obtain ⟨hbmem, hbk, hbp, hbw⟩ := ih b hb
      split at h
      · rename_i hmatch
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        split
        · exact ⟨List.mem_cons_self, hmatch.1.1, hmatch.1.2, hmatch.2⟩
        · exact ⟨List.mem_cons_of_mem _ hbmem, hbk, hbp, hbw⟩
      · cases h
        exact ⟨List.mem_cons_of_mem _ hbmem, hbk, hbp, hbw⟩

private theorem latestForWriter_isSome_iff (k : Uri) (p : Provenance) (w : Nat) (es : List Entry) :
    (latestForWriter k p w es).isSome ↔
      ∃ e ∈ es, e.key = k ∧ e.provenance = p ∧ e.writer = w := by
  induction es with
  | nil => simp [latestForWriter]
  | cons x xs ih =>
    unfold latestForWriter
    cases hb : latestForWriter k p w xs with
    | none =>
      have hnone : ¬ ∃ e ∈ xs, e.key = k ∧ e.provenance = p ∧ e.writer = w := by
        intro hex
        have := ih.mpr hex
        simp [hb] at this
      by_cases hm : x.key = k ∧ x.provenance = p ∧ x.writer = w
      · have hcond : (x.key == k && x.provenance == p && x.writer == w) = true := by
          simp [hm.1, hm.2.1, hm.2.2]
        simp [hcond]
        exact Or.inl hm
      · have hcond : (x.key == k && x.provenance == p && x.writer == w) = false := by
          cases h1 : (x.key == k) <;> cases h2 : (x.provenance == p) <;>
            cases h3 : (x.writer == w) <;>
            simp_all
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff,
          not_exists, not_and]
        intro e he hk hp hw
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hm ⟨hk, hp, hw⟩
        · exact hnone ⟨e, hmem, hk, hp, hw⟩
    | some b =>
      have hex : ∃ e ∈ xs, e.key = k ∧ e.provenance = p ∧ e.writer = w := ih.mp (by simp [hb])
      obtain ⟨e, he, hprops⟩ := hex
      by_cases hm : (x.key == k && x.provenance == p && x.writer == w) = true
      · simp [hm]
        exact Or.inr ⟨e, he, hprops⟩
      · simp [hm]
        exact Or.inr ⟨e, he, hprops⟩

private theorem latestForWriter_ge (k : Uri) (p : Provenance) (w : Nat) (es : List Entry)
    (b : Entry) (hb : latestForWriter k p w es = some b)
    (x : Entry) (hx : x ∈ es) (hk : x.key = k) (hp : x.provenance = p) (hw : x.writer = w) :
    x.updateSeq ≤ b.updateSeq := by
  induction es generalizing b with
  | nil => simp at hx
  | cons y ys ih =>
    unfold latestForWriter at hb
    cases htail : latestForWriter k p w ys with
    | none =>
      simp only [htail] at hb
      split at hb
      · cases hb
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.le_refl _
        · have hsome := (latestForWriter_isSome_iff k p w ys).mpr ⟨x, hmem, hk, hp, hw⟩
          simp [htail] at hsome
      · cases hb
    | some prev =>
      simp only [htail] at hb
      split at hb
      · cases hb
        split
        · rename_i hcmp
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcmp
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact Nat.le_refl _
          · have hle := ih prev htail hmem
            omega
        · rename_i hcmp
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
            not_or, not_and] at hcmp
          rcases List.mem_cons.mp hx with rfl | hmem
          · omega
          · exact ih prev htail hmem
      · rename_i hno
        cases hb
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp [hk, hp, hw] at hno
        · exact ih b htail hmem

private theorem foldl_writerOutranks_mem (xs : List Entry) (acc : Option Entry) (e : Entry)
    (h : xs.foldl (fun a x =>
        match a with | none => some x | some b => some (if x.writerOutranks b then x else b))
        acc = some e) :
    acc = some e ∨ e ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with hacc | hmem
    · cases acc with
      | none =>
        cases hacc
        exact Or.inr List.mem_cons_self
      | some b =>
        simp only at hacc
        split at hacc
        · cases hacc; exact Or.inr List.mem_cons_self
        · cases hacc; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem foldl_writerOutranks_isSome (xs : List Entry) (acc : Option Entry)
    (h : acc.isSome ∨ xs ≠ []) :
    (xs.foldl (fun a x =>
        match a with | none => some x | some b => some (if x.writerOutranks b then x else b))
        acc).isSome := by
  induction xs generalizing acc with
  | nil =>
    rcases h with ha | hne
    · exact ha
    · exact absurd rfl hne
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    left
    cases acc <;> simp

private theorem foldl_writerOutranks_dominates (xs : List Entry) (acc : Option Entry) (w : Entry)
    (h : xs.foldl (fun a x =>
        match a with | none => some x | some b => some (if x.writerOutranks b then x else b))
        acc = some w) :
    (∀ a, acc = some a → a = w ∨ w.writerOutranks a = true ∨
      (a.provenance = w.provenance ∧ a.writer = w.writer ∧ a.branchPriority = w.branchPriority)) ∧
    (∀ x ∈ xs, x = w ∨ w.writerOutranks x = true ∨
      (x.provenance = w.provenance ∧ x.writer = w.writer ∧
       x.branchPriority = w.branchPriority)) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨fun a ha => ?_, fun _ hx => by simp at hx⟩
    rw [List.foldl_nil] at h
    rw [ha] at h
    cases h
    exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl_cons] at h
    cases acc with
    | none =>
      obtain ⟨hacc, hys⟩ := ih (some y) h
      refine ⟨fun _ ha => (by cases ha), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hacc x rfl
      · exact hys x hmem
    | some b =>
      let nxt := if y.writerOutranks b then y else b
      obtain ⟨hacc, hys⟩ := ih (some nxt) h
      have hnxt := hacc nxt rfl
      have hstep : ∀ z, (z = nxt ∨ nxt.writerOutranks z = true ∨
          (z.provenance = nxt.provenance ∧ z.writer = nxt.writer ∧
           z.branchPriority = nxt.branchPriority)) →
          z = w ∨ w.writerOutranks z = true ∨
            (z.provenance = w.provenance ∧ z.writer = w.writer ∧
             z.branchPriority = w.branchPriority) := by
        intro z hz
        rcases hnxt with rfl | hw | ⟨hp, hwr, hbp⟩
        · exact hz
        · rcases hz with rfl | hnz | ⟨zp, zwr, zbp⟩
          · exact Or.inr (Or.inl hw)
          · exact Or.inr (Or.inl (writerOutranks_trans w nxt z hw hnz))
          · right; left
            unfold Entry.writerOutranks at hw ⊢
            rw [zp, zwr, zbp]
            exact hw
        · rcases hz with rfl | hnz | ⟨zp, zwr, zbp⟩
          · exact Or.inr (Or.inr ⟨hp, hwr, hbp⟩)
          · right; left
            unfold Entry.writerOutranks at hnz ⊢
            rw [← hp, ← hwr, ← hbp]
            exact hnz
          · exact Or.inr (Or.inr ⟨zp.trans hp, zwr.trans hwr, zbp.trans hbp⟩)
      have hb_ok : b = nxt ∨ nxt.writerOutranks b = true ∨
          (b.provenance = nxt.provenance ∧ b.writer = nxt.writer ∧
           b.branchPriority = nxt.branchPriority) := by
        dsimp only [nxt]
        split
        · rename_i hyb; exact Or.inr (Or.inl hyb)
        · exact Or.inl rfl
      have hy_ok : y = nxt ∨ nxt.writerOutranks y = true ∨
          (y.provenance = nxt.provenance ∧ y.writer = nxt.writer ∧
           y.branchPriority = nxt.branchPriority) := by
        dsimp only [nxt]
        split
        · exact Or.inl rfl
        · rename_i hnyb
          by_cases hsame : (y.provenance, y.writer) = (b.provenance, b.writer)
          · have hp : y.provenance = b.provenance := congrArg Prod.fst hsame
            have hwr : y.writer = b.writer := congrArg Prod.snd hsame
            by_cases hbp : y.branchPriority = b.branchPriority
            · exact Or.inr (Or.inr ⟨hp, hwr, hbp⟩)
            · right; left
              unfold Entry.writerOutranks at hnyb ⊢
              simp only [hp, hwr, beq_self_eq_true, Bool.true_and,
                Bool.or_eq_true, decide_eq_true_eq] at hnyb ⊢
              omega
          · rcases writerOutranks_trich y b hsame with hyb | hby
            · exact absurd hyb hnyb
            · exact Or.inr (Or.inl hby)
      refine ⟨fun a ha => ?_, fun x hx => ?_⟩
      · cases ha
        exact hstep b hb_ok
      · rcases List.mem_cons.mp hx with hxy | hmem
        · rw [hxy]; exact hstep y hy_ok
        · exact hys x hmem

private theorem bestForKey_mem (k : Uri) (es : List Entry) (e : Entry)
    (h : bestForKey k es = some e) : e ∈ es := by
  unfold bestForKey at h
  rcases foldl_writerOutranks_mem _ none e h with hnone | hmem
  · cases hnone
  · obtain ⟨pw, _, hlat⟩ := List.mem_filterMap.mp hmem
    have hprops := latestForWriter_props k pw.1 pw.2 _ e hlat
    exact (List.mem_filter.mp hprops.1).1

private theorem bestForKey_key (k : Uri) (es : List Entry) (e : Entry)
    (h : bestForKey k es = some e) : e.key = k := by
  unfold bestForKey at h
  rcases foldl_writerOutranks_mem _ none e h with hnone | hmem
  · cases hnone
  · obtain ⟨pw, _, hlat⟩ := List.mem_filterMap.mp hmem
    exact (latestForWriter_props k pw.1 pw.2 _ e hlat).2.1

private theorem bestForKey_isSome_iff (k : Uri) (es : List Entry) :
    (bestForKey k es).isSome ↔ k ∈ es.map Entry.key := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    exact List.mem_map.mpr ⟨e, bestForKey_mem k es e he, bestForKey_key k es e he⟩
  · intro hmem
    obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
    unfold bestForKey
    apply foldl_writerOutranks_isSome
    right
    intro hnil
    have hfilt : e ∈ es.filter (fun x => x.key == k) :=
      List.mem_filter.mpr ⟨he, by simp [hk]⟩
    have hslot : (e.provenance, e.writer) ∈
        distinctWriters ((es.filter (fun x => x.key == k)).map fun x => (x.provenance, x.writer)) :=
      (mem_distinctWriters _ _).mpr (List.mem_map.mpr ⟨e, hfilt, rfl⟩)
    have hsome :
        (latestForWriter k e.provenance e.writer (es.filter (fun x => x.key == k))).isSome :=
      (latestForWriter_isSome_iff _ _ _ _).mpr ⟨e, hfilt, hk, rfl, rfl⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    have hbm : b ∈ (distinctWriters ((es.filter (fun x => x.key == k)).map
        fun x => (x.provenance, x.writer))).filterMap
        (fun pw => latestForWriter k pw.1 pw.2 (es.filter (fun x => x.key == k))) :=
      List.mem_filterMap.mpr ⟨(e.provenance, e.writer), hslot, hb⟩
    rw [hnil] at hbm
    simp at hbm

private theorem distinctKeys_nodup (ks : List Uri) : (distinctKeys ks).Nodup := by
  induction ks with
  | nil => simp [distinctKeys]
  | cons k ks ih =>
    simp only [distinctKeys, List.nodup_cons]
    constructor
    · simp
    · exact List.Pairwise.filter (fun u => u != k) ih

private theorem mem_distinctKeys (ks : List Uri) (k : Uri) :
    k ∈ distinctKeys ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [distinctKeys]
  | cons x xs ih =>
    simp only [distinctKeys, List.mem_cons]
    by_cases h : k = x
    · simp [h]
    · simp [h, ih]

private theorem filterMap_best_map_key (es : List Entry) (ks : List Uri)
    (hsub : ∀ k ∈ ks, k ∈ es.map Entry.key) :
    (ks.filterMap (fun k => bestForKey k es)).map Entry.key = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hsome : (bestForKey k es).isSome :=
      (bestForKey_isSome_iff k es).mpr (hsub k List.mem_cons_self)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hek : e.key = k := bestForKey_key k es e he
    simp [he, hek, ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]

private theorem unique_map_key (es : List Entry) :
    (unique es).map Entry.key = distinctKeys (es.map Entry.key) := by
  unfold unique
  apply filterMap_best_map_key
  intro k hk
  exact (mem_distinctKeys _ _).mp hk

/-- No URI occurs twice in the provenance-ranked projection. -/
theorem unique_keys (xs : List Entry) : ((unique xs).map Entry.key).Nodup := by
  rw [unique_map_key]
  exact distinctKeys_nodup _

/-- Merging conflicting metadata preserves exactly the union of URI keys. -/
theorem key_membership (xs : List Entry) (k : Uri) :
    k ∈ (unique xs).map Entry.key ↔ k ∈ xs.map Entry.key := by
  rw [unique_map_key, mem_distinctKeys]

/-- Strict provenance/writer/recency precedence is order-invariant: if `a` strictly outranks
`b` on the same key, `bestForKey` selects `a` in BOTH `[a, b]` and `[b, a]`. -/
theorem outranks_wins_either_order (a b : Entry) (same : a.key = b.key)
    (wins : a.outranks b = true) :
    bestForKey a.key [a, b] = some a ∧ bestForKey a.key [b, a] = some a := by
  by_cases hsame : (a.provenance, a.writer) = (b.provenance, b.writer)
  · have hp : a.provenance = b.provenance := congrArg Prod.fst hsame
    have hw : a.writer = b.writer := congrArg Prod.snd hsame
    have hcmp : a.updateSeq > b.updateSeq ∨
        (a.updateSeq = b.updateSeq ∧ a.branchPriority < b.branchPriority) := by
      unfold Entry.outranks at wins
      simp only [hp, hw, Nat.lt_irrefl, decide_false, beq_self_eq_true, ↓reduceIte, Bool.true_and,
        Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at wins
      exact wins
    simp only [bestForKey, List.filter_cons, List.filter_nil, same, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, hp, hw, distinctWriters, bne_self_eq_false,
      List.filterMap_cons, latestForWriter, Bool.and_self, List.foldl_cons]
    constructor
    · split
      · rfl
      · rename_i hneg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hneg
        omega
    · split
      · rename_i hpos
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpos
        omega
      · rfl
  · have hwab : a.writerOutranks b = true := by
      unfold Entry.outranks at wins
      unfold Entry.writerOutranks
      by_cases hp : a.provenance.rank = b.provenance.rank
      · have hpeq : a.provenance = b.provenance := provenance_rank_inj _ _ hp
        have hwn : a.writer ≠ b.writer := fun hw => hsame (Prod.ext hpeq hw)
        have hwb : (a.writer == b.writer) = false := beq_false_of_ne hwn
        simp only [hp, Nat.lt_irrefl, decide_false, beq_self_eq_true, hwb, Bool.false_eq_true,
          ↓reduceIte, Bool.true_and, Bool.false_or] at wins ⊢
        exact wins
      · simp only [beq_false_of_ne hp, Bool.false_and, Bool.or_false] at wins ⊢
        exact wins
    have hwba : b.writerOutranks a = false := writerOutranks_asym a b hwab
    have hne1 : ((b.provenance, b.writer) != (a.provenance, a.writer)) = true :=
      bne_iff_ne.mpr (Ne.symm hsame)
    have hne2 : ((a.provenance, a.writer) != (b.provenance, b.writer)) = true :=
      bne_iff_ne.mpr hsame
    have hba_ne : ¬(b.provenance = a.provenance ∧ b.writer = a.writer) := fun h =>
      hsame (Prod.ext h.1.symm h.2.symm)
    have hab_ne : ¬(a.provenance = b.provenance ∧ a.writer = b.writer) := fun h =>
      hsame (Prod.ext h.1 h.2)
    have hba_b : (b.provenance == a.provenance && b.writer == a.writer) = false := by
      cases h1 : (b.provenance == a.provenance) <;> cases h2 : (b.writer == a.writer) <;>
        simp_all
    have hab_b : (a.provenance == b.provenance && a.writer == b.writer) = false := by
      cases h1 : (a.provenance == b.provenance) <;> cases h2 : (a.writer == b.writer) <;>
        simp_all
    have hl1 : latestForWriter b.key a.provenance a.writer [a, b] = some a := by
      simp [latestForWriter, same, hba_ne]
    have hl2 : latestForWriter b.key b.provenance b.writer [a, b] = some b := by
      simp [latestForWriter, same, hab_ne]
    have hl3 : latestForWriter b.key b.provenance b.writer [b, a] = some b := by
      simp [latestForWriter, same, hab_ne]
    have hl4 : latestForWriter b.key a.provenance a.writer [b, a] = some a := by
      simp [latestForWriter, same, hba_ne]
    simp [bestForKey, same, distinctWriters, hne1, hne2, hl1, hl2, hl3, hl4, hwab, hwba]

/-- NotFound requires a completed search with no matching live entry. -/
theorem not_found_iff (q : Query) (now : Nat) (es : List Entry)
    (ok : valid q = true) (access : q.permitted = true) :
    resolve q now (select q now es) = .error .notFound ↔
      ∀ e ∈ es, fresh now e = true → matchesItem q e.item = false := by
  have empty (xs : List Entry) : unique xs = [] ↔ xs = [] := by
    constructor
    · intro h
      have hm := congrArg (List.map Entry.key) h
      rw [unique_map_key, List.map_nil] at hm
      cases xs with
      | nil => rfl
      | cons x tl =>
        have hmem : x.key ∈ (x :: tl).map Entry.key := by simp
        rw [← mem_distinctKeys, hm] at hmem
        simp at hmem
    · intro h; subst h; rfl
  have miss (xs : List Entry) : resolve q now xs = .error .notFound ↔ xs = [] := by
    simp [resolve, ok, access]
    split <;> simp_all
    split <;> simp_all
  rw [miss, select, empty]
  simp [List.filter_eq_nil_iff]

private theorem emitted (now : Nat) (xs : List Entry) (ys : List Item)
    (ok : xs.mapM (emit now) = some ys) (y : Item) (mem : y ∈ ys) :
    ∃ x ∈ xs, emit now x = some y := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons a xs ih =>
    cases h : emit now a <;> cases k : xs.mapM (emit now) <;>
      simp [List.mapM_cons, h, k] at ok
    subst ys
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, eq⟩ := ih _ k tail
      exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

/-- Every successful result from `resolve` comes from an authorized complete entry. -/
theorem origin (q : Query) (now : Nat) (xs : List Entry) (ys : List Item)
    (h : resolve q now xs = .data ys) (y : Item) (mem : y ∈ ys) :
    ∃ x ∈ xs, allowed q x.item ∧ emit now x = some y := by
  simp only [resolve] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i eq
  obtain ⟨x, hx, sent⟩ := emitted _ _ _ eq y mem
  exact ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2, sent⟩

private theorem allowed_emit (q : Query) (now : Nat) (x : Entry) (y : Item)
    (visible : allowed q x.item = true) (sent : emit now x = some y) :
    allowed q y = true := by
  cases e : x.item with
  | service => simp [emit, e] at sent; simpa [e, sent] using visible
  | topic t =>
    cases b : x.metadataUntil with
    | none => simp [emit, e, b, exportTopic] at sent; simpa [e, sent] using visible
    | some n =>
      simp [emit, e, b, exportTopic] at sent
      split at sent <;> obtain ⟨u, ⟨_, rfl⟩, rfl⟩ := sent <;> rw [e] at visible <;>
        exact visible

/-- Narrowing validity changes no authorization input. -/
theorem authorized (q : Query) (now : Nat) (xs : List Entry) (ys : List Item)
    (h : resolve q now xs = .data ys) (y : Item) (mem : y ∈ ys) : allowed q y := by
  obtain ⟨x, _, visible, sent⟩ := origin q now xs ys h y mem
  exact allowed_emit q now x y visible sent

private theorem collectEmits_mem (steps : List EmitStep) (ys : List Item)
    (h : collectEmits steps = .ok ys) (y : Item) (mem : y ∈ ys) :
    EmitStep.emitted y ∈ steps := by
  induction steps generalizing ys with
  | nil => simp [collectEmits] at h; subst h; simp at mem
  | cons st rest ih =>
    cases st with
    | timedOut => simp [collectEmits] at h
    | unavailable => simp [collectEmits] at h
    | hidden => exact List.mem_cons_of_mem _ (ih ys h mem)
    | emitted x =>
      simp only [collectEmits] at h
      cases hc : collectEmits rest with
      | error e => simp [hc, Except.map] at h
      | ok tail =>
        simp [hc, Except.map] at h
        cases h
        rcases List.mem_cons.mp mem with rfl | mt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih tail hc mt)

/-- Every item returned by `resolveWith` — whether emitted directly or obtained via
refresh — is GUARANTEED authorized (`allowed q y = true`), defeating `refreshAccess`. -/
theorem authorized_resolveWith (refresh : Entry → Option Entry) (q : Query) (now budget : Nat)
    (xs : List Entry) (ys : List Item) (h : resolveWith refresh q now xs budget = .data ys)
    (y : Item) (mem : y ∈ ys) : allowed q y = true := by
  simp only [resolveWith] at h
  repeat' (split at h <;> try contradiction)
  cases h
  rename_i _ hcol
  have hem := collectEmits_mem _ _ hcol y mem
  obtain ⟨e, hev, hestep⟩ := List.mem_map.mp hem
  have hvis : allowed q e.item = true := (List.mem_filter.mp hev).2
  unfold emitOrRefresh at hestep
  split at hestep
  · cases hestep
  · cases he : emit now e with
    | some x =>
      simp [he] at hestep
      subst hestep
      exact allowed_emit q now e x hvis he
    | none =>
      simp only [he] at hestep
      split at hestep
      · cases hestep
      · cases hr : refresh e with
        | none => simp [hr] at hestep
        | some f =>
          simp only [hr] at hestep
          split at hestep
          · cases hestep
          · split at hestep
            · cases hestep
            · rename_i hallow
              have hallow' : allowed q f.item = true := by simpa using hallow
              cases hef : emit now f with
              | none => simp [hef] at hestep
              | some z =>
                simp [hef] at hestep
                subst hestep
                exact allowed_emit q now f z hallow' hef

/-- Permission denial cannot disclose any result, even on a miss. -/
theorem denial (q : Query) (xs : List Entry) (now : Nat) (ok : valid q = true)
    (no : q.permitted = false) : resolve q now xs = .error .permissionDenied := by
  simp [resolve, ok, no]

/-- Before root completion no event can produce a partial successful response. -/
theorem no_partial_return (s : Search) (t : Nat) (e : Hop)
    (waiting : s.result = none) (more : s.complete = false) (xs : List Item) :
    (visit s t e).result ≠ some (.data xs) := by
  unfold visit
  cases e with
  | parent rows fs =>
    simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [waiting]
    · split
      · simp
      · cases s.dispatchedBudget with
        | none => simp
        | some b =>
          by_cases hb : b = 0
          · simp [hb]
          · cases fs
            · simp [hb]
            · simp only [hb, beq_iff_eq, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
              split <;> simp
  | root rows fs =>
    simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [waiting]
    · split
      · simp
      · cases s.dispatchedBudget with
        | none => simp
        | some b =>
          by_cases hb : b = 0
          · simp [hb]
          · cases fs <;> simp [hb]
  | failure timedOut =>
    simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [waiting]
    · split
      · simp
      · cases timedOut <;> simp
  | finish _ =>
    simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [waiting]
    · split <;> simp

/-- Every traversal step preserves the absolute deadline. -/
theorem deadline_fixed (s : Search) (t : Nat) (e : Hop) :
    (visit s t e).deadline = s.deadline := by
  unfold visit
  cases e <;> cases s.dispatchedBudget <;> repeat' first | rfl | split | dsimp only

/-- Recursive results cannot be used before receipt, even with two zero bounds. -/
theorem unavailable_before_receipt (now : Nat) (e : Entry) (h : now < e.received) :
    fresh now e = false := by simp [fresh, Nat.not_le.mpr h]

/-- Every provider-conformant response has nonzero TTL. -/
theorem provider_positive (a b : UInt32) (ok : produced a b = true) : b > 0 := by
  simp [produced] at ok
  exact ok.2.symm ▸ ok.1

/-- A finite subsecond remainder cannot be advertised as an infinite lease. -/
theorem subsecond_withheld (t : Topic) (now stop : Nat) (h : stop < now + 1000) :
    exportTopic now t (some stop) = none := by
  have hz : (stop - now) / 1000 = 0 := by omega
  simp [exportTopic, hz]

/-- Other live children survive any single-writer batch, including mixed removal. -/
theorem other_child (w : Writer) (atomic : Bool) (now : Nat) (ttl : Option UInt32)
    (batch : List Topic) (old : List Row) (r : Row) (mem : r ∈ old)
    (live : current now r = true) (other : r.child ≠ w.id) :
    r ∈ (replicate atomic w now ttl batch old).2 := by
  unfold replicate
  dsimp only
  split <;> try exact mem
  split <;> try exact mem
  split
  · split
    · cases atomic <;> simp [mem, live, other]
    · simp [mem, live, other]
  · simp [mem, live, other]

/-- All non-NotFound errors (and unassured NotFound) preserve the exact cache and log error. -/
theorem failure_logged (q : Sync) (now : Nat) (s : Registry) (c : UCode) (fs : Bool)
    (h : c ≠ .notFound ∨ fs = false) :
    let t := reconcile q now s (.failure c fs)
    t.rows = s.rows ∧ t.errors = c :: s.errors := by
  have hf : (decide (c = .notFound) && fs) = false := by
    rcases h with hne | hfs
    · simp [hne]
    · simp [hfs]
  simp [reconcile, hf]

/-- A child `NotFound` flushes precisely that child's matching rows ONLY when
full-scope visibility is assured (`fullScope = true`). -/
theorem miss_scope (q : Sync) (now : Nat) (s : Registry) (x : Row) :
    x ∈ (reconcile q now s (.failure .notFound true)).rows ↔ x ∈ s.rows ∧ owned q x = false := by
  simp [reconcile]

/-- Without full-scope visibility assurance (`fullScope = false`), a filtered reply
logs an error and preserves ALL existing cached rows without inferring deletion. -/
theorem filtered_preserves_cache (q : Sync) (now origin : Nat) (cap : Option Nat) (s : Registry)
    (xs : List Topic) :
    let t := reconcile q now s (.success xs false origin cap)
    t.rows = s.rows ∧ t.upward = s.upward ∧ t.errors = .permissionDenied :: s.errors := by
  simp [reconcile]

private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def q : Query := ⟨.topics, some ⟨"*", 1, 1, 1, 65535⟩, true, true, 1, 500, [], false⟩
private def child : Writer := ⟨7, ["a"], true, false⟩
private def row (t : Topic) : Row := ⟨7, t, 0, none⟩

private theorem earlier_some_lt (now a : Nat) (b : Option Nat)
    (h : (earlier (some a) b).all (fun x => decide (now < x)) = true) : now < a := by
  cases b with
  | none => simpa [earlier] using h
  | some k => simp [earlier] at h; omega

/-- Strict half-open residence bound from response creation: positive parent TTL
strictly caps residence (`received ≤ now ∧ now < created + ttl.toNat`). -/
theorem residence_bound (created received now : Nat) (ttl : UInt32) (i : Item)
    (prov : Provenance) (upd pri : Nat) (srcLim : Option Nat)
    (positive : ttl.toNat ≠ 0)
    (hit : fresh now (fromParent created received ttl i prov upd pri srcLim) = true) :
    received ≤ now ∧ now < created + ttl.toNat := by
  unfold fresh fromParent at hit
  dsimp only at hit
  have hlim : limit created ttl.toNat = some (created + ttl.toNat) := by
    simp [limit, positive]
  rw [hlim, Bool.and_eq_true] at hit
  exact ⟨of_decide_eq_true hit.1, earlier_some_lt now _ _ hit.2⟩

/-- A restricted live local authoritative copy wins over a more permissive parent regardless
of list order. Other keys survive. -/
theorem nearest_authority :
    let x := fromParent 0 0 500 (.topic { a with permission := some 2 }) .localAuth
    let y := fromParent 0 0 500 (.topic a) .parentCached
    let z := fromParent 0 0 500 (.topic b) .parentCached
    resolve q 0 (select q 0 [x, y]) = .error .permissionDenied ∧
    resolve q 0 (select q 0 [y, x]) = .error .permissionDenied ∧
    resolve q 0 (select q 0 [y, x, z]) = .data [.topic b] := by decide

/-- Authorization precedes absence on an otherwise valid query. -/
theorem denied_miss :
    valid q ∧ resolve { q with permitted := false } 0 [] = .error .permissionDenied ∧
    resolve q 0 [] = .error .notFound := by decide

/-- Outer lease can end while inner validity still advertises forever. -/
theorem replication_limit :
    let xs := (replicate true child 0 (some 2) [a] []).2
    xs.map (·.info.ttl) = [0] ∧ xs.filter (current 2000) = [] ∧
    (exportTopic 1000 a (some 2000)).map Topic.ttl = some 1 := by decide

/-- Mixed deletion admits different effects even with the same error code. -/
theorem mixed_delete :
    let allOrNone := replicate true child 0 (some 0) [a, b] [row a]
    let partialDelete := replicate false child 0 (some 0) [a, b] [row a]
    let missing : Mutation → Bool := fun m => match m.1 with
      | .error .notFound => true
      | _ => false
    missing allOrNone ∧ missing partialDelete ∧
      allOrNone.2 = [row a] ∧ partialDelete.2 = [] := by decide

/-- A full-scope successful snapshot removes omitted keys and queues their deletion,
without re-emitting unchanged winner puts. -/
theorem omitted_row :
    let s : Registry := { rows := [row a, row b] }
    let scope : Sync := ⟨7, { a.uri with resource := 65535 }⟩
    let t := reconcile scope 0 s (.success [a] true 0 none)
    t.rows = [row a] ∧ t.upward = [.remove b] := by decide

/-- Defensive zero response survives beyond any positive producer horizon. -/
theorem defensive_zero :
    produced 1 0 = false ∧ fresh 5000000000 (fromParent 0 0 0 (.topic a)) = true := by
  decide

/-- Parent failure defeats a live local hit without converting it to a definitive miss. -/
theorem incomplete_branch :
    let es := [fromParent 0 0 500 (.topic a) .localAuth]
    resolve q 1 (select q 1 es) = .data [.topic a] ∧
    (visit (start q 0 es false) 1 .failure).result = some (.error .unavailable) := by
  decide

/-- An error in an atomic registry batch leaves every original row unchanged. -/
theorem atomic_failure (w : Writer) (now : Nat) (ttl : Option UInt32) (xs : List Topic)
    (old : List Row) (err : UCode)
    (failed : (replicate true w now ttl xs old).1 = .error err) :
    (replicate true w now ttl xs old).2 = old := by
  unfold replicate at *
  dsimp only at *
  split
  · rfl
  · rename_i h
    rw [ite_eq_right h] at failed
    split
    · rfl
    · rename_i g
      rw [ite_eq_right g] at failed
      split
      · rename_i del
        rw [ite_eq_left del] at failed
        split
        · rfl
        · rename_i allFound
          rw [ite_eq_right allFound] at failed
          contradiction
      · rename_i add
        rw [ite_eq_right add] at failed
        contradiction

/-- Full-scope child snapshot replaces the slice in BOTH directions: every surviving
row in the slice came from `xs` and is current, and sibling slices are preserved untouched. -/
theorem snapshot_complete (query : Sync) (now origin : Nat) (cap : Option Nat) (s : Registry)
    (xs : List Topic) (x : Row)
    (mem : x ∈ (reconcile query now s (.success xs true origin cap)).rows)
    (inside : owned query x = true) : x.info ∈ xs ∧ current now x = true := by
  simp [reconcile] at mem
  rcases mem with ⟨⟨i, ⟨inList, _⟩, rfl⟩, hcur⟩ | ⟨_, other⟩
  · exact ⟨inList, hcur⟩
  · simp [inside] at other

/-- A positive remaining wire lifetime fits within the original absolute bound. -/
theorem reexport_bound (now stop : Nat) (t u : Topic)
    (sent : exportTopic now t (some stop) = some u) :
    0 < u.ttl.toNat ∧ now + u.ttl.toNat * 1000 ≤ stop := by
  simp [exportTopic] at sent
  split at sent <;> obtain ⟨h, rfl⟩ := sent <;> simp <;> omega

/-- Whole seconds can be lost in transit, never recovered by restarting the TTL at finish. -/
theorem subsecond_response :
    let t := { a with ttl := 1 }
    let e := fromParent 0 0 5000 (.topic t) .localAuth
    let s := start { q with ttl := 2000 } 0 [e] true
    fresh 900 e ∧ (visit s 900 (.finish (fun _ => none))).result = some (.error .unavailable) ∧
      fresh 1800 (fromParent 900 900 5000 (.topic t) .localAuth) ∧ !fresh 1800 e := by decide

/-- Two registry interpretations of the identical descriptor can disagree. -/
theorem format_not_encoded :
    let first := (a, (1 : UInt32))
    let second := (a, (2 : UInt32))
    first.1 = second.1 ∧ first.2 ≠ second.2 ∧
      a ≠ { a with resources := [] } ∧ a ≠ { a with permission := none } := by decide

/-- Congruence of any lookup function: equal descriptors get equal classifications. -/
theorem lookup_congr (lookup : Topic → UInt32) (x y : Topic × UInt32)
    (same : x.1 = y.1) (left : lookup x.1 = x.2) (right : lookup y.1 = y.2) :
    x.2 = y.2 := left.symm.trans ((congrArg lookup same).trans right)

/-- No decoding function can realize two conflicting classifications of one descriptor. -/
theorem conflicting_classifications_impossible (t : Topic) (m n : UInt32) (ne : m ≠ n) :
    ¬ ∃ lookup : Topic → UInt32, lookup t = m ∧ lookup t = n := by
  rintro ⟨lookup, hm, hn⟩
  exact ne (hm.symm.trans hn)

/-- Only the queried child's periodic deadline advances, including on failures. -/
theorem sibling_due (changed : Bool) (scope : Sync) (time : Nat) (s : Registry)
    (result : Refresh) (other : Nat) (ne : other ≠ scope.child) :
    (resync changed scope time s result).next other = s.next other := by
  unfold resync
  split
  · cases result with
    | failure c fs =>
      simp only [reconcile]
      split <;> simp [ne]
    | success _ fs _ _ => cases fs <;> simp [reconcile, ne]
  · rfl

set_option maxRecDepth 4096 in
/-- A grant spanning the device authority lets a domain transmit real rows to the root. -/
theorem two_hops :
    let localRows := (replicate true child 0 (some 5) [a] []).2
    let domain : Writer := ⟨8, ["domain", "a"], true, false⟩
    let root := localRows.foldl (fun xs r => (propagate domain 1000 xs (.put r)).2) []
    root = [⟨8, { a with ttl := 4 }, 1000, some 5000⟩] ∧
    (propagate domain 1001 root (.remove a)).2 = [] := by decide

/-- An actual successful lookup inherits the selected finite metadata horizon. -/
theorem resolved_lifetime (query : Query) (now : Nat) (xs : List Entry) (ys : List Item)
    (ok : resolve query now xs = .data ys) (out : Topic) (sent : Item.topic out ∈ ys)
    (finite : ∀ x ∈ xs, ∃ stop, x.metadataUntil = some stop) :
    ∃ x ∈ xs, ∃ stop, x.metadataUntil = some stop ∧
      0 < out.ttl.toNat ∧ now + out.ttl.toNat * 1000 ≤ stop := by
  obtain ⟨x, mem, _, sent⟩ := origin _ _ _ _ ok _ sent
  obtain ⟨stop, eq⟩ := finite x mem
  refine ⟨x, mem, stop, eq, ?_⟩
  cases h : x.item <;> simp [emit, h, eq] at sent
  exact reexport_bound _ _ _ _ sent

private theorem export_uri (now : Nat) (t : Topic) (b : Option Nat) (u : Topic)
    (h : exportTopic now t b = some u) : u.uri = t.uri := by
  cases b with
  | none => simp [exportTopic] at h; rw [← h]
  | some stop =>
    simp [exportTopic] at h
    split at h <;> (obtain ⟨_, rfl⟩ := h; rfl)

private theorem emit_key (now : Nat) (e : Entry) (y : Item) (h : emit now e = some y) :
    y.key = e.key := by
  unfold emit at h
  split at h
  · rename_i u hu; cases h; simp [Entry.key, hu, Item.key]
  · rename_i t ht
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Entry.key, ht, Item.key, export_uri _ _ _ _ hu]

/-- Reachable completion: a valid, permitted query at the root completes on its first
finish visit within the deadline. -/
theorem search_completes (q : Query) (now : Nat) (rows : List Entry) (ok : valid q = true)
    (access : q.permitted = true) :
    ((visit (start q now rows true) now (.finish (fun _ => none))).result).isSome := by
  have notLate : ¬ now + q.ttl.toNat < now := by omega
  simp only [start, ok, access]
  unfold visit
  split <;> simp_all

/-- Each emitted topic is bounded by its own source entry, even in a list mixing finite
and indefinite sources, and the source has the same key. -/
theorem resolved_source (query : Query) (now : Nat) (xs : List Entry) (ys : List Item)
    (ok : resolve query now xs = .data ys) (out : Topic) (sent : Item.topic out ∈ ys) :
    ∃ x ∈ xs, x.key = out.uri ∧ ∀ stop, x.metadataUntil = some stop →
      0 < out.ttl.toNat ∧ now + out.ttl.toNat * 1000 ≤ stop := by
  obtain ⟨x, mem, _, emitted⟩ := origin _ _ _ _ ok _ sent
  refine ⟨x, mem, by simpa [Item.key] using (emit_key _ _ _ emitted).symm, ?_⟩
  intro stop eq
  cases h : x.item <;> simp [emit, h, eq] at emitted
  exact reexport_bound _ _ _ _ emitted

/-! ## Boundary Theorems -/

private def dTopic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def dTq : Query :=
  ⟨.topics, some { dTopic with host := "*", resource := 65535 }, true, true, 1, 5000, [], false⟩
private def dT : Topic := ⟨dTopic, 32768, "T", "Ev", [], some 1, 0⟩
private def dRestr : Topic := { dT with permission := some 3 }

/--  (`exactEnd`, `originShift`, `expireRemoval`):
1. Parent response created at 0, received at 400, TTL 500 is NOT fresh at 500 (fresh at 499).
2. Transit charging from creation time is mandatory (no `chargeTransit:= false` bypass).
3. One-second replica (`expires = some 1000`) is NOT current at 1000 and removal at 1000
   returns `.error.notFound`. -/
theorem half_open_lifetimes_and_creation_origin :
    let old := fromParent 0 400 500 (.topic dT)
    let w : Writer := ⟨7, ["b"], true, false⟩
    let row0 : Row := ⟨7, dT, 0, some 1000⟩
    fresh 499 old = true ∧
    fresh 500 old = false ∧
    (visit (start dTq 400 [old] true) 500 (.finish (fun _ => none))).result =
      some (.error .notFound) ∧
    current 999 row0 = true ∧
    current 1000 row0 = false ∧
    (match (replicate true w 1000 (some 0) [dT] [row0]).1 with
     | .error .notFound => true
     | _ => false) = true := by decide

/--  (`oldWin`, `rankControl`):
a fresh root/parent response carrying permission 3 strictly outranks a surviving older
parent-cached copy carrying permission 1 regardless of arrival order, yielding
`PermissionDenied` for a level-1 caller. -/
theorem fresh_parent_outranks_cached_copy :
    let old := fromParent 0 400 500 (.topic dT) .parentCached
    let newer := fromParent 401 401 500 (.topic dRestr) .parentCached
    let s := visit (visit (start dTq 400 [old] false) 401 (.root [newer])) 402
      (.finish (fun _ => none))
    s.result = some (.error .permissionDenied) ∧
    resolve dTq 402 (select dTq 402 [markFreshHop newer, old]) = .error .permissionDenied ∧
    resolve dTq 402 (select dTq 402 [old, markFreshHop newer]) = .error .permissionDenied := by
  decide

/--  (`refreshAccess`, `refreshKind`, `refreshTime`, `timeBudget`,
`localBeforeRoot`):
1. Refresh returning a restricted replacement (`permission = 3`) is re-authorized and yields
   `PermissionDenied` (never `.data [.topic dRestr]`).
2. Refresh returning a `.service` for a `.topics` query fails `matchesItem` (`Unavailable`).
3. Refresh returning a future-receipt entry (`received = 450 > 402`) fails `fresh` (`Unavailable`).
4. Exhausted call budget (`now = deadline = 402`, `remaining = 0`) with a subsecond winner
   returns `DeadlineExceeded` (not `Unavailable`).
5. Positive control `localBeforeRoot`: non-root recursive search stays `result = none` on
   `.finish` before `.root`. -/
theorem refresh_validates_access_kind_time_and_budget :
    let short := fromParent 0 0 5000 (.topic { dT with ttl := 1 }) .parentFresh
    let freshRestr := fromFreshParent 401 401 500 (.topic dRestr)
    let wrongKind := fromFreshParent 401 401 500 (.service dTopic)
    let futureEntry := fromFreshParent 0 450 500 (.topic dT)
    let old := fromParent 0 400 500 (.topic dT) .parentCached
    resolveWith (fun _ => some freshRestr) dTq 402 (select dTq 402 [short]) 100 =
      .error .permissionDenied ∧
    resolveWith (fun _ => some wrongKind) dTq 402 (select dTq 402 [short]) 100 =
      .error .unavailable ∧
    resolveWith (fun _ => some futureEntry) dTq 402 (select dTq 402 [short]) 100 =
      .error .unavailable ∧
    (visit (start { dTq with ttl := 402 } 0 [short] true) 402 (.finish (fun _ => none))).result =
      some (.error .deadlineExceeded) ∧
    (visit (start dTq 400 [old] false) 401 (.finish (fun _ => none))).result = none := by decide

/--  (`noVisibilityInput`, `noRepFresh`):
1. Without full-scope visibility assurance (`fullScope = false`), BOTH `.success [dT]` and
   `.failure.notFound` log an error and preserve existing unexpired rows `[row0, rowU]`.
2. With `fullScope = true`, `.success [dT]` replaces the slice and `.failure.notFound` flushes
   it; and response origin `100` (not reconciliation time `400`) sets `expires = some 1100`. -/
theorem reconciliation_requires_full_scope_and_origin :
    let u := { dT with uri := { dTopic with resource := 32769 }, id := 32769 }
    let row0 : Row := ⟨7, dT, 0, some 1000⟩
    let scope : Sync := ⟨7, { dTopic with resource := 65535 }⟩
    let reg : Registry := { rows := [row0, ⟨7, u, 0, none⟩] }
    let unassuredOk := reconcile scope 123 reg (.success [dT] false 100 none)
    let unassuredNf := reconcile scope 123 reg (.failure .notFound false)
    let assuredOk := reconcile scope 123 reg (.success [dT] true 100 none)
    let assuredNf := reconcile scope 123 reg (.failure .notFound true)
    let originCheck := reconcile scope 400 {} (.success [{ dT with ttl := 1 }] true 100 none)
    unassuredOk.rows = reg.rows ∧ unassuredOk.errors = [.permissionDenied] ∧
    unassuredNf.rows = reg.rows ∧ unassuredNf.errors = [.notFound] ∧
    assuredOk.rows.map Row.info = [dT] ∧
    assuredNf.rows = [] ∧
    originCheck.rows.map Row.expires = [some 1100] := by decide

/-- (`def~discovery-upward-candidate-set~1`,
`dsn~discovery-upward-replication-branch-winner~1`): every record emitted by `upwardReplicate`
is a live own-branch record (never `.parentFresh` or `.parentCached`), and each topic key occurs
at most once. -/
theorem upward_replicate_branch_only (now : Nat) (es : List Entry) :
    ((upwardReplicate now es).map Entry.key).Nodup ∧
    ∀ e ∈ upwardReplicate now es, fresh now e = true ∧ e.provenance.inBranch = true := by
  refine ⟨unique_keys _, fun e he => ?_⟩
  unfold upwardReplicate unique at he
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp he
  have hmem := bestForKey_mem k (upwardCandidates now es) e hk
  simpa [upwardCandidates] using (List.mem_filter.mp hmem).2

/--  (`dsn~discovery-reconciliation-snapshot-branch-winners~1`): a child's
reconciliation snapshot returns only live own-branch upward winners, never echoing parent-cached
or fresh-parent records back to the parent. -/
theorem reconciliation_snapshot_excludes_parent (q : Query) (now : Nat) (es : List Entry)
    (e : Entry) (he : e ∈ reconciliationSnapshot q now es) :
    e.provenance.inBranch = true ∧ e.provenance ≠ .parentCached ∧ e.provenance ≠ .parentFresh := by
  unfold reconciliationSnapshot select unique at he
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp he
  have hmem := bestForKey_mem k _ e hk
  have hcand := (List.mem_filter.mp hmem).1
  have hpair : fresh now e = true ∧ e.provenance.inBranch = true := by
    simpa [upwardCandidates] using (List.mem_filter.mp hcand).2
  have hin : e.provenance.inBranch = true := hpair.2
  refine ⟨hin, ?_, ?_⟩
  · intro h; rw [h] at hin; simp [Provenance.inBranch] at hin
  · intro h; rw [h] at hin; simp [Provenance.inBranch] at hin

/--  (`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`): when no live own-branch record exists,
the stage-3 scoped reconciliation lookup is empty, so an admitted reconciliation read answers
`NotFound` even while parent-cached rank-4 copies survive locally. -/
theorem reconciliation_parent_only_not_found (q : Query) (now : Nat) (es : List Entry)
    (budgetLeft : Nat) (hv : valid q = true) (hp : q.permitted = true)
    (honly : ∀ e ∈ es, e.provenance.inBranch = false) :
    reconciliationResolve q now es budgetLeft = .error .notFound := by
  have hc : upwardCandidates now es = [] := by
    unfold upwardCandidates
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [honly e he]
  simp [reconciliationResolve, reconciliationSnapshot, hc, select, unique, distinctKeys, resolve,
    hv, hp]

/--  (`dsn~discovery-query-evaluation-order~2`): every record entering stage 4 of a
reconciliation read is a live own-branch upward candidate. -/
theorem reconciliation_stage4_scope (q : Query) (now : Nat) (es : List Entry) (e : Entry)
    (he : e ∈ reconciliationSnapshot q now es) :
    fresh now e = true ∧ e.provenance.inBranch = true := by
  unfold reconciliationSnapshot select unique at he
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp he
  have hmem := bestForKey_mem k _ e hk
  have hcand := (List.mem_filter.mp hmem).1
  simpa [upwardCandidates] using (List.mem_filter.mp hcand).2

/--  (`dsn~discovery-upward-replication-last-winner-removed~1`): when only parent-derived
records survive for a previously replicated topic `k`, `upwardWinner` is `none` and `k` is
scheduled for removal replication, even while ordinary `select` can still serve the parent cache
locally. -/
theorem parent_cache_triggers_upward_removal (now : Nat) (k : Uri) (es : List Entry)
    (replicated : List Uri) (hrep : k ∈ replicated)
    (honly : ∀ e ∈ es, e.key = k → e.provenance.inBranch = false) :
    upwardWinner now k es = none ∧ k ∈ upwardRemovalNeeded replicated now es := by
  have hnone : upwardWinner now k es = none := by
    cases hw : upwardWinner now k es with
    | none => rfl
    | some e =>
      have hm := bestForKey_mem k (upwardCandidates now es) e hw
      have hk := bestForKey_key k (upwardCandidates now es) e hw
      have h1 := (List.mem_filter.mp hm).1
      have hpair : fresh now e = true ∧ e.provenance.inBranch = true := by
        simpa [upwardCandidates] using (List.mem_filter.mp hm).2
      have h3 := honly e h1 hk
      simp [hpair.2] at h3
  exact ⟨hnone, List.mem_filter.mpr ⟨hrep, by simp [hnone]⟩⟩

/-- Deadline-clock boundary (`client.adoc:64-68`): a still-pending observation at
exactly `t = D` commits nothing on an incomplete recursive lookup, whereas a failed required
deadline-clock read (`wall = none`) immediately expires the pending lookup with
`DeadlineExceeded`. -/
theorem discovery_exact_deadline_and_clock_failure (s : Search) (hOpen : s.result = none)
    (hInc : s.complete = false) (hLe : s.now ≤ s.deadline) :
    (visitTimed s (some s.deadline) (.finish (fun _ => none))).result = none ∧
    (visitTimed s none (.finish (fun _ => none))).result = some (.error .deadlineExceeded) := by
  have hNotLt : ¬(s.deadline < s.now) := Nat.not_lt.mpr hLe
  have hNotGt : ¬(s.deadline > s.deadline) := Nat.lt_irrefl _
  simp [visitTimed, visit, hOpen, hInc, hNotLt, hNotGt]

/-- Parent reconciliation precedence over `recursive` (`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
`dsn~discovery-recursive-async~5`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`):
a child-recognized parent reconciliation `GetServiceTopics` read never ascends to a parent
(even with `recursive = true` and wildcard authority `*`), starts locally complete with zero
outbound parent queries on a non-root child, and when only parent-derived records exist locally
answers `NotFound` immediately on `.finish`. -/
theorem reconciliation_precedes_recursive (q : Query) (now : Nat) (rows : List Entry)
    (refresh : Entry → Option Entry) (hm : q.method = .topics)
    (hrec : q.parentReconciliation = true) (hv : valid q = true) (hp : q.permitted = true)
    (honly : ∀ e ∈ rows, e.provenance.inBranch = false) :
    let s := start q now rows false
    ascends q = false ∧ s.complete = true ∧ outbound s = none ∧
    (visit s now (.finish refresh)).result = some (.error .notFound) := by
  have his : isReconciliationRead q = true := by simp [isReconciliationRead, hm, hrec]
  have hasc : ascends q = false := by simp [ascends, his]
  have hc : upwardCandidates now rows = [] := by
    unfold upwardCandidates
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [honly e he]
  have hsnap : reconciliationSnapshot q now rows = [] := by
    simp [reconciliationSnapshot, hc, select, unique, distinctKeys]
  have hnotGt : ¬(now > now + q.ttl.toNat) := by omega
  simp [start, outbound, visit, hasc, his, hsnap, resolveWith, hv, hp, hnotGt]

/-- Ordinary recursive wildcard search (`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
`dsn~discovery-recursive-async~5`): by contrast with a recognized reconciliation read, an
ordinary authorized query with `recursive = true` and `authority_name = "*"` ascends on a
non-root child, exposes positive outbound parent budget, waits on `.finish` until the recursive
search completes, and yields `DeadlineExceeded` when the parent branch times out. -/
theorem ordinary_recursive_wildcard_ascends (q : Query) (now : Nat) (rows : List Entry)
    (refresh : Entry → Option Entry) (hord : q.parentReconciliation = false)
    (hrec : q.recursive = true) (hwild : q.pattern.any (·.host == "*") = true)
    (hv : valid q = true) (hp : q.permitted = true) :
    let s := start q now rows false
    ascends q = true ∧ s.complete = false ∧ outbound s = some q.ttl.toNat ∧
    (visit s now (.finish refresh)).result = none ∧
    (visit s (now + q.ttl.toNat + 1) (.finish refresh)).result =
      some (.error .deadlineExceeded) := by
  have his : isReconciliationRead q = false := by simp [isReconciliationRead, hord]
  have hasc : ascends q = true := by simp [ascends, his, hrec, hwild]
  have httl : q.ttl.toNat ≠ 0 := by
    unfold valid at hv
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
    intro hz
    exact hv.1 (UInt32.toNat_inj.mp (by simpa using hz))
  have hrem : remaining (start q now rows false) = q.ttl.toNat := by
    simp [remaining, start]
  have hnotGt : ¬(now > now + q.ttl.toNat) := by omega
  have hgt : now + q.ttl.toNat + 1 > now + q.ttl.toNat := by omega
  have hnotLt : ¬(now + q.ttl.toNat + 1 < now) := by omega
  simp [start, outbound, remaining, visit, hasc, hv, hp, httl, hnotGt, hgt, hnotLt]

/-! ## Track B v0.6.0 Closure Theorems (`LRC-65`, `LRC-66`, `LRC-67`, `LRC-68`, Stage 5 `~5`) -/

/-! ### LRC-65 (`04:DISC-01`): Writer Identity, Permutation Invariance, No Hidden Substitute -/

/-- Well-formedness of a finite entry list on key `k`: within a single `(provenance, writer)`
slot for key `k`, `updateSeq` uniquely identifies the record and writer priority is consistent. -/
def WellFormedKey (k : Uri) (es : List Entry) : Prop :=
  (∀ a ∈ es, ∀ b ∈ es, a.key = k → b.key = k →
    a.provenance = b.provenance → a.writer = b.writer → a.updateSeq = b.updateSeq → a = b) ∧
  (∀ a ∈ es, ∀ b ∈ es, a.key = k → b.key = k →
    a.provenance = b.provenance → a.writer = b.writer → a.branchPriority = b.branchPriority)

/-- Every record in a well-formed list `es` for key `k` is dominated by the `bestForKey` winner `w`:
same-writer records satisfy `x.updateSeq ≤ w.updateSeq`, and distinct-writer records satisfy
`w.writerOutranks x = true` (`dsn~discovery-recursive-merge-precedence~3`). -/
theorem bestForKey_wins (k : Uri) (es : List Entry) (hwf : WellFormedKey k es) (w : Entry)
    (hw : bestForKey k es = some w) (x : Entry) (hx : x ∈ es) (hk : x.key = k) :
    (x.provenance = w.provenance ∧ x.writer = w.writer ∧ x.updateSeq ≤ w.updateSeq) ∨
      w.writerOutranks x = true := by
  have hdom := (foldl_writerOutranks_dominates _ none w hw).2
  let matching := es.filter (fun e => e.key == k)
  have hxfilt : x ∈ matching := List.mem_filter.mpr ⟨hx, by simp [hk]⟩
  have hslot : (x.provenance, x.writer) ∈
      distinctWriters (matching.map fun e => (e.provenance, e.writer)) :=
    (mem_distinctWriters _ _).mpr (List.mem_map.mpr ⟨x, hxfilt, rfl⟩)
  have hsome : (latestForWriter k x.provenance x.writer matching).isSome :=
    (latestForWriter_isSome_iff _ _ _ _).mpr ⟨x, hxfilt, hk, rfl, rfl⟩
  obtain ⟨bx, hbx⟩ := Option.isSome_iff_exists.mp hsome
  have hbxProps := latestForWriter_props k x.provenance x.writer matching bx hbx
  have hbxEs : bx ∈ es := (List.mem_filter.mp hbxProps.1).1
  have hbxGe : x.updateSeq ≤ bx.updateSeq :=
    latestForWriter_ge k x.provenance x.writer matching bx hbx x hxfilt hk rfl rfl
  have hbxMem : bx ∈ (distinctWriters (matching.map fun e => (e.provenance, e.writer))).filterMap
      (fun pw => latestForWriter k pw.1 pw.2 matching) :=
    List.mem_filterMap.mpr ⟨(x.provenance, x.writer), hslot, hbx⟩
  have hsameHelper : x.provenance = w.provenance → x.writer = w.writer →
      x.provenance = w.provenance ∧ x.writer = w.writer ∧ x.updateSeq ≤ w.updateSeq := by
    intro hp hwr
    have hwMem : w ∈ (distinctWriters (matching.map fun e => (e.provenance, e.writer))).filterMap
        (fun pw => latestForWriter k pw.1 pw.2 matching) := by
      rcases foldl_writerOutranks_mem _ none w hw with hnone | hmem
      · cases hnone
      · exact hmem
    obtain ⟨pw, _, hpwLat⟩ := List.mem_filterMap.mp hwMem
    have hwProps := latestForWriter_props k pw.1 pw.2 matching w hpwLat
    have hpwEq : pw = (x.provenance, x.writer) :=
      Prod.ext (hwProps.2.2.1.symm.trans hp.symm) (hwProps.2.2.2.symm.trans hwr.symm)
    rw [hpwEq, hbx] at hpwLat
    cases hpwLat
    exact ⟨hp, hwr, hbxGe⟩
  rcases hdom bx hbxMem with rfl | hout | ⟨hp, hwr, _⟩
  · exact Or.inl ⟨hbxProps.2.2.1.symm, hbxProps.2.2.2.symm, hbxGe⟩
  · by_cases hsame : x.provenance = w.provenance ∧ x.writer = w.writer
    · exact Or.inl (hsameHelper hsame.1 hsame.2)
    · right
      have hbp : bx.branchPriority = x.branchPriority :=
        hwf.2 bx hbxEs x hx hbxProps.2.1 hk hbxProps.2.2.1 hbxProps.2.2.2
      unfold Entry.writerOutranks at hout ⊢
      rw [hbxProps.2.2.1, hbxProps.2.2.2, hbp] at hout
      exact hout
  · exact Or.inl (hsameHelper (hbxProps.2.2.1.symm.trans hp) (hbxProps.2.2.2.symm.trans hwr))

/-- Permutation invariance of `bestForKey` for any well-formed finite set of entries
(`04:DISC-01`, `dsn~discovery-recursive-merge-precedence~3`). -/
theorem bestForKey_perm (k : Uri) (es₁ es₂ : List Entry) (hperm : es₁.Perm es₂)
    (hwf : WellFormedKey k es₁) : bestForKey k es₁ = bestForKey k es₂ := by
  have hwf₂ : WellFormedKey k es₂ := by
    refine ⟨fun a ha b hb => hwf.1 a (hperm.mem_iff.mpr ha) b (hperm.mem_iff.mpr hb),
            fun a ha b hb => hwf.2 a (hperm.mem_iff.mpr ha) b (hperm.mem_iff.mpr hb)⟩
  cases h₁ : bestForKey k es₁ with
  | none =>
    cases h₂ : bestForKey k es₂ with
    | none => rfl
    | some w₂ =>
      have hm₂ : w₂ ∈ es₂ := bestForKey_mem k es₂ w₂ h₂
      have hk₂ : w₂.key = k := bestForKey_key k es₂ w₂ h₂
      have hsome : (bestForKey k es₁).isSome :=
        (bestForKey_isSome_iff k es₁).mpr (List.mem_map.mpr ⟨w₂, hperm.mem_iff.mpr hm₂, hk₂⟩)
      simp [h₁] at hsome
  | some w₁ =>
    have hm₁ : w₁ ∈ es₁ := bestForKey_mem k es₁ w₁ h₁
    have hk₁ : w₁.key = k := bestForKey_key k es₁ w₁ h₁
    have hsome₂ : (bestForKey k es₂).isSome :=
      (bestForKey_isSome_iff k es₂).mpr (List.mem_map.mpr ⟨w₁, hperm.mem_iff.mp hm₁, hk₁⟩)
    obtain ⟨w₂, h₂⟩ := Option.isSome_iff_exists.mp hsome₂
    have hm₂ : w₂ ∈ es₂ := bestForKey_mem k es₂ w₂ h₂
    have hk₂ : w₂.key = k := bestForKey_key k es₂ w₂ h₂
    have hd₁ := bestForKey_wins k es₁ hwf w₁ h₁ w₂ (hperm.mem_iff.mpr hm₂) hk₂
    have hd₂ := bestForKey_wins k es₂ hwf₂ w₂ h₂ w₁ (hperm.mem_iff.mp hm₁) hk₁
    have heq : w₁ = w₂ := by
      rcases hd₁ with ⟨hp1, hw1, hle1⟩ | hout1
      · rcases hd₂ with ⟨_, _, hle2⟩ | hout2
        · exact hwf.1 w₁ hm₁ w₂ (hperm.mem_iff.mpr hm₂) hk₁ hk₂ hp1.symm hw1.symm
            (Nat.le_antisymm hle2 hle1)
        · have hbp : w₁.branchPriority = w₂.branchPriority :=
            hwf.2 w₁ hm₁ w₂ (hperm.mem_iff.mpr hm₂) hk₁ hk₂ hp1.symm hw1.symm
          unfold Entry.writerOutranks at hout2
          simp [hp1, hw1, hbp] at hout2
      · rcases hd₂ with ⟨hp2, hw2, _⟩ | hout2
        · have hbp : w₁.branchPriority = w₂.branchPriority :=
            hwf.2 w₁ hm₁ w₂ (hperm.mem_iff.mpr hm₂) hk₁ hk₂ hp2 hw2
          unfold Entry.writerOutranks at hout1
          simp [hp2, hw2, hbp] at hout1
        · exact absurd hout2 (by rw [writerOutranks_asym w₁ w₂ hout1]; decide)
    rw [h₂, heq]

/-- No lower-ranked substitute when the winning record for key `k` is hidden
(`04:DISC-01`, `dsn~discovery-query-visibility-filtering~2`,
`dsn~discovery-recursive-merge-precedence~3`): if `bestForKey k` of the live matching entries
selects a hidden winner `w`, neither `resolve` nor `resolveWith` can emit ANY item with key `k`;
and when `k` is the only matching key, `resolve` returns `.error .permissionDenied`. -/
theorem hidden_winner_no_substitute (q : Query) (now budget : Nat) (es : List Entry) (k : Uri)
    (w : Entry) (refresh : Entry → Option Entry)
    (hwin : bestForKey k (es.filter fun e => fresh now e && matchesItem q e.item) = some w)
    (hhidden : allowed q w.item = false) :
    (∀ ys, resolve q now (select q now es) budget = .data ys → ∀ y ∈ ys, y.key ≠ k) ∧
    (∀ ys, resolveWith refresh q now (select q now es) budget = .data ys → ∀ y ∈ ys, y.key ≠ k) ∧
    (valid q = true → q.permitted = true →
      (∀ e ∈ es, fresh now e = true → matchesItem q e.item = true → e.key = k) →
      resolve q now (select q now es) budget = .error .permissionDenied) := by
  have hmemSel : ∀ e ∈ select q now es, e.key = k → e = w := by
    intro e he hke
    unfold select unique at he
    obtain ⟨k', _, hk'⟩ := List.mem_filterMap.mp he
    have hek' : e.key = k' := bestForKey_key k' _ e hk'
    have hkeq : k' = k := hek'.symm.trans hke
    rw [hkeq, hwin] at hk'
    cases hk'
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro ys hres y hy hky
    have hres1 : resolve q now (select q now es) 1 = .data ys := by
      simp only [resolve] at hres ⊢
      split at hres
      · contradiction
      · rename_i h1
        rw [ite_eq_right h1]
        split at hres
        · contradiction
        · rename_i h2
          rw [ite_eq_right h2]
          split at hres
          · contradiction
          · rename_i h3
            rw [ite_eq_right h3]
            split at hres
            · contradiction
            · rename_i h4
              rw [ite_eq_right h4]
              cases hmap : (List.filter (fun e => allowed q e.item)
                  (select q now es)).mapM (emit now) with
              | none => simp [hmap] at hres
              | some xs => simpa [hmap] using hres
    obtain ⟨x, hx, hall, hemit⟩ := origin q now (select q now es) ys hres1 y hy
    have hxk : x.key = k := (emit_key now x y hemit).symm.trans hky
    have hxw : x = w := hmemSel x hx hxk
    rw [hxw] at hall
    simp [hhidden] at hall
  · intro ys hres y hy hky
    simp only [resolveWith] at hres
    repeat' (split at hres <;> try contradiction)
    cases hres
    rename_i _ hcol
    have hem := collectEmits_mem _ _ hcol y hy
    obtain ⟨e, hev, hestep⟩ := List.mem_map.mp hem
    have heSel : e ∈ select q now es := (List.mem_filter.mp hev).1
    have hall : allowed q e.item = true := (List.mem_filter.mp hev).2
    have hek : e.key = k := by
      unfold emitOrRefresh at hestep
      split at hestep
      · cases hestep
      · cases he : emit now e with
        | some x =>
          simp [he] at hestep
          subst hestep
          exact (emit_key now e x he).symm.trans hky
        | none =>
          simp only [he] at hestep
          split at hestep
          · cases hestep
          · cases hr : refresh e with
            | none => simp [hr] at hestep
            | some f =>
              simp only [hr] at hestep
              split at hestep
              · cases hestep
              · rename_i hchk
                split at hestep
                · cases hestep
                · cases hef : emit now f with
                  | none => simp [hef] at hestep
                  | some z =>
                    simp [hef] at hestep
                    subst hestep
                    have hfk : f.key = e.key := by
                      simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hchk
                      exact Classical.not_not.mp hchk.1.1.1.1.1
                    exact hfk.symm.trans ((emit_key now f z hef).symm.trans hky)
    have hew : e = w := hmemSel e heSel hek
    rw [hew] at hall
    simp [hhidden] at hall
  · intro hv hp hallK
    have hne : (select q now es).isEmpty = false := by
      have hm : w ∈ es.filter (fun e => fresh now e && matchesItem q e.item) :=
        bestForKey_mem k _ w hwin
      have hkw : w.key = k := bestForKey_key k _ w hwin
      have hkm : k ∈ (select q now es).map Entry.key := by
        rw [select, key_membership]
        exact List.mem_map.mpr ⟨w, hm, hkw⟩
      cases hsel : select q now es with
      | nil => simp [hsel] at hkm
      | cons _ _ => rfl
    have hvis : ((select q now es).filter fun e => allowed q e.item) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have hmem : e ∈ es.filter (fun x => fresh now x && matchesItem q x.item) := by
        unfold select unique at he
        obtain ⟨k', _, hk'⟩ := List.mem_filterMap.mp he
        exact bestForKey_mem k' _ e hk'
      have hpair := List.mem_filter.mp hmem
      have hfm := Bool.and_eq_true _ _ |>.mp hpair.2
      have hke : e.key = k := hallK e hpair.1 hfm.1 hfm.2
      have hew : e = w := hmemSel e he hke
      rw [hew]
      simp [hhidden]
    simp [resolve, hv, hp, hne, hvis]

/-- Regression witness (`04:DISC-01`): two distinct equal-rank direct grantees with stable
priorities `0` (writer `1`, `updateSeq = 1`, `permission = 3`) and `1` (writer `2`,
`updateSeq = 2`, `permission = 1`). Writer `1` wins in BOTH list orders despite writer `2`
having a higher per-writer sequence, yielding `PermissionDenied` for a level-1 caller. -/
theorem distinct_grantee_priority_beats_higher_seq :
    let g1 : Entry := ⟨.topic dRestr, 0, none, none, .directGrantee, 1, 0, 1⟩
    let g2 : Entry := ⟨.topic dT, 0, none, none, .directGrantee, 2, 1, 2⟩
    bestForKey dTopic [g1, g2] = some g1 ∧
    bestForKey dTopic [g2, g1] = some g1 ∧
    resolve dTq 0 (select dTq 0 [g1, g2]) = .error .permissionDenied ∧
    resolve dTq 0 (select dTq 0 [g2, g1]) = .error .permissionDenied := by decide

/-! ### LRC-66 (`04:DISC-02`): Reconciliation Refresh Scope & Authoritative Writer Precedence -/

/-- Every item emitted by `resolveWith` on a recognized parent reconciliation read — whether
emitted directly or obtained via `refresh` — originates from an own-branch record
(`provenance.inBranch = true`), never `.parentFresh` or `.parentCached` (`04:DISC-02`,
`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
theorem reconciliation_resolveWith_branch_only (refresh : Entry → Option Entry) (q : Query)
    (now budget : Nat) (xs : List Entry) (ys : List Item)
    (hrec : isReconciliationRead q = true)
    (hres : resolveWith refresh q now xs budget = .data ys) (y : Item) (hy : y ∈ ys) :
    ∃ e, e.provenance.inBranch = true ∧ allowed q e.item = true ∧ emit now e = some y ∧
      (e ∈ xs ∨ ∃ orig ∈ xs, refresh orig = some e ∧ refreshEligible orig e = true) := by
  simp only [resolveWith] at hres
  repeat' (split at hres <;> try contradiction)
  cases hres
  rename_i _ hcol
  have hem := collectEmits_mem _ _ hcol y hy
  obtain ⟨e, hev, hestep⟩ := List.mem_map.mp hem
  have heXs : e ∈ xs := (List.mem_filter.mp hev).1
  have hvis : allowed q e.item = true := (List.mem_filter.mp hev).2
  unfold emitOrRefresh at hestep
  split at hestep
  · cases hestep
  · rename_i hscE
    have hinE : e.provenance.inBranch = true := by
      simp [inAdmittedScope, hrec] at hscE
      exact hscE
    cases he : emit now e with
    | some x =>
      simp [he] at hestep
      subst hestep
      exact ⟨e, hinE, hvis, he, Or.inl heXs⟩
    | none =>
      simp only [he] at hestep
      split at hestep
      · cases hestep
      · cases hr : refresh e with
        | none => simp [hr] at hestep
        | some f =>
          simp only [hr] at hestep
          split at hestep
          · cases hestep
          · rename_i hchk
            split at hestep
            · cases hestep
            · rename_i hallow
              cases hef : emit now f with
              | none => simp [hef] at hestep
              | some z =>
                simp [hef] at hestep
                subst hestep
                have hallow' : allowed q f.item = true := by simpa using hallow
                have hscF : inAdmittedScope q f = true := by
                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hchk
                  cases hs : inAdmittedScope q f
                  · exfalso; exact hchk.1.1.2 hs
                  · rfl
                have hinF : f.provenance.inBranch = true := by
                  simpa [inAdmittedScope, hrec] using hscF
                have helig : refreshEligible e f = true := by
                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hchk
                  cases he2 : refreshEligible e f
                  · exfalso; exact hchk.2 he2
                  · rfl
                exact ⟨f, hinF, hallow', hef, Or.inr ⟨e, heXs, hr, helig⟩⟩

/-- Every item returned by `visit` at `.finish refresh` on a child-recognized parent
reconciliation read comes from an own-branch record (`provenance.inBranch = true`), even when
the `refresh` callback attempts to inject `.parentFresh` data (`04:DISC-02`). -/
theorem reconciliation_visit_branch_only (q : Query) (now finishNow : Nat) (rows : List Entry)
    (root : Bool) (refresh : Entry → Option Entry) (ys : List Item)
    (hm : q.method = .topics) (hrec : q.parentReconciliation = true)
    (hres : (visit (start q now rows root) finishNow (.finish refresh)).result = some (.data ys))
    (y : Item) (hy : y ∈ ys) :
    ∃ e, e.provenance.inBranch = true ∧ allowed q e.item = true ∧ emit finishNow e = some y := by
  have his : isReconciliationRead q = true := by simp [isReconciliationRead, hm, hrec]
  have hasc : ascends q = false := by simp [ascends, his]
  unfold visit at hres
  simp only [start, hasc, Bool.not_false, Bool.or_true, his, ↓reduceIte] at hres
  by_cases hv : valid q = false
  · simp [hv] at hres
  · have hv' : valid q = true := by cases h : valid q <;> simp_all
    by_cases hp : q.permitted = false
    · simp [hv', hp] at hres
    · have hp' : q.permitted = true := by cases h : q.permitted <;> simp_all
      simp only [hv', hp', Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
        Option.isSome_none, Bool.false_or] at hres
      split at hres
      · simp at hres
      · split at hres
        · simp at hres
        · have hres' := Option.some.inj hres
          obtain ⟨e, hin, hall, hemit, _⟩ :=
            reconciliation_resolveWith_branch_only refresh q finishNow _ _ ys his hres' y hy
          exact ⟨e, hin, hall, hemit⟩

/-- Regression witness (`04:DISC-02`): at `now = 500`, an own-branch `.childReplicated` record
has 500 ms remaining; a reconciliation `.finish` callback supplying a same-key `.parentFresh`
record (or a lower-priority writer's record) is rejected with `Unavailable` (or
`DeadlineExceeded` when budget is exhausted), while a same-writer own-branch refresh succeeds. -/
theorem reconciliation_refresh_rejects_parentFresh :
    let recQ : Query := { dTq with parentReconciliation := true, ttl := 1000 }
    let subBranch : Entry :=
      ⟨.topic { dT with ttl := 1 }, 0, some 1000, some 1000, .childReplicated, 1, 0, 7⟩
    let parentFake : Entry :=
      ⟨.topic { dT with ttl := 60 }, 500, some 60500, some 60500, .parentFresh, 2, 0, 99⟩
    let loserBranch : Entry :=
      ⟨.topic { dT with ttl := 60 }, 500, some 60500, some 60500, .childReplicated, 2, 1, 8⟩
    let validBranch : Entry :=
      ⟨.topic { dT with ttl := 60 }, 500, some 60500, some 60500, .childReplicated, 2, 0, 7⟩
    (visit (start recQ 0 [subBranch] false) 500 (.finish (fun _ => some parentFake))).result =
      some (.error .unavailable) ∧
    (visit (start { recQ with ttl := 500 } 0 [subBranch] false) 500
      (.finish (fun _ => some parentFake))).result = some (.error .deadlineExceeded) ∧
    (visit (start recQ 0 [subBranch] false) 500 (.finish (fun _ => some loserBranch))).result =
      some (.error .unavailable) ∧
    (visit (start recQ 0 [subBranch] false) 500 (.finish (fun _ => some validBranch))).result =
      some (.data [.topic { dT with ttl := 60 }]) := by decide

/-! ### LRC-67 (`04:DISC-04`) & Stage 5 `dsn~discovery-recursive-async~5`:
Hop Reclassification, Complete Visibility, Failed Branches -/

/-- Every entry received on a parent/root hop is reclassified relative to the receiving child as
`.parentFresh` (never retaining parent `.localAuth`, `.directGrantee`, or `.childReplicated`
provenance; `04:DISC-04`, `dsn~discovery-recursive-merge-precedence~3`,
`dsn~discovery-recursive-caller-visibility-at-child~1`). -/
theorem markFreshHop_always_parentFresh (e : Entry) :
    (markFreshHop e).provenance = .parentFresh ∧ (markFreshHop e).provenance.inBranch = false := by
  simp [markFreshHop, Provenance.inBranch]

/-- An unassured or filtered parent/root reply (`fullScope = false`) terminates an incomplete
recursive lookup immediately as a failed branch (`Unavailable` while incoming time remains,
`DeadlineExceeded` if expired), leaving `complete = false` and never merging filtered rows
(`04:DISC-04`, `dsn~discovery-recursive-parent-full-visibility-assured~1`,
`dsn~discovery-recursive-failed-branch-stop~1`,
`dsn~discovery-recursive-failed-branch-status~2`). -/
theorem unassured_hop_fails_immediately (s : Search) (t : Nat) (rows : List Entry)
    (waiting : s.result = none) (more : s.complete = false) (mono : s.now ≤ t)
    (hDisp : ∃ b, s.dispatchedBudget = some b ∧ 0 < b) :
    let sp := visit s t (.parent rows false)
    let sr := visit s t (.root rows false)
    sp.complete = false ∧ sp.rows = s.rows ∧
    sp.result = some (.error (if t > s.deadline then .deadlineExceeded else .unavailable)) ∧
    sr.complete = false ∧ sr.rows = s.rows ∧
    sr.result = some (.error (if t > s.deadline then .deadlineExceeded else .unavailable)) := by
  obtain ⟨b, hb, hpos⟩ := hDisp
  have hne0 : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hnotLt : ¬(t < s.now) := Nat.not_lt.mpr mono
  by_cases hgt : t > s.deadline
  · simp [visit, waiting, more, hnotLt, hgt]
  · simp [visit, waiting, more, hnotLt, hgt, hb, hne0]

/-- Stage 5 `dsn~discovery-recursive-async~5`: on an incomplete recursive lookup
(`s.result = none`, `s.complete = false`), NO hop can prematurely emit a completed search result
(`.data`, `.error .notFound`, or stage-4 `.error .permissionDenied`). -/
theorem no_premature_completed_result_on_incomplete_branch (s : Search) (t : Nat) (e : Hop)
    (waiting : s.result = none) (more : s.complete = false) :
    (∀ xs, (visit s t e).result ≠ some (.data xs)) ∧
    (visit s t e).result ≠ some (.error .notFound) ∧
    (visit s t e).result ≠ some (.error .permissionDenied) := by
  refine ⟨no_partial_return s t e waiting more, ?_, ?_⟩ <;> (
    unfold visit
    cases e with
    | parent rows fs =>
      simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [waiting]
      · split
        · simp
        · cases s.dispatchedBudget with
          | none => simp
          | some b =>
            by_cases hb : b = 0
            · simp [hb]
            · cases fs
              · simp [hb]
              · simp only [hb, beq_iff_eq, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
                split <;> simp
    | root rows fs =>
      simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [waiting]
      · split
        · simp
        · cases s.dispatchedBudget with
          | none => simp
          | some b =>
            by_cases hb : b = 0
            · simp [hb]
            · cases fs <;> simp [hb]
    | failure timedOut =>
      simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [waiting]
      · split
        · simp
        · cases timedOut <;> simp
    | finish _ =>
      simp only [waiting, more, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [waiting]
      · split <;> simp)

/-- Stage 5 `dsn~discovery-recursive-async~5`, `dsn~discovery-recursive-failed-branch-stop~1`,
`dsn~discovery-recursive-failed-branch-status~2`: failed parent branches terminate immediately
with `DeadlineExceeded` on timeout/undispatchable budget (`timedOut = true`) or expired deadline,
and `Unavailable` for every other failed parent branch while incoming query time remains; stage-1
and stage-2 rejections return immediately from `start` without recursion. -/
theorem failed_branch_status_by_cause (s : Search) (t : Nat)
    (waiting : s.result = none) (more : s.complete = false) (mono : s.now ≤ t) :
    (visit s t (.failure true)).result = some (.error .deadlineExceeded) ∧
    (visit s t (.failure false)).result =
      some (.error (if t > s.deadline then .deadlineExceeded else .unavailable)) := by
  have hnotLt : ¬(t < s.now) := Nat.not_lt.mpr mono
  by_cases hgt : t > s.deadline
  · simp [visit, waiting, more, hnotLt, hgt]
  · simp [visit, waiting, more, hnotLt, hgt]

/-- Regression witness (`04:DISC-04` & `dsn~discovery-recursive-async~5`):
1. A root hop carrying parent-local `.localAuth` (`permission = 1`) is reclassified to
   `.parentFresh` and loses to the child's restricted `.childReplicated` (`permission = 3`),
   yielding `PermissionDenied` for a level-1 caller.
2. An unassured root hop (`fullScope = false`) terminates immediately with `Unavailable`
   without merging its rows or completing the search.
3. A parent timeout (`.failure true`) terminates immediately with `DeadlineExceeded` while
   remaining incoming budget is still positive.
4. Stage-1 (`InvalidArgument`) and stage-2 (`PermissionDenied`) rejections terminate
   immediately at `start` with zero outbound parent calls (`outbound = none`). -/
theorem parent_localAuth_loses_to_child_branch :
    let childRestr : Entry := ⟨.topic dRestr, 0, none, none, .childReplicated, 1, 0, 7⟩
    let parentLocal : Entry := ⟨.topic dT, 0, none, none, .localAuth, 9, 0, 1⟩
    let s0 := start dTq 10 [childRestr] false
    let sDone := visit (visit s0 20 (.root [parentLocal] true)) 21 (.finish (fun _ => none))
    let sUnassured := visit s0 20 (.root [parentLocal] false)
    let sTimeout := visit s0 20 (.failure true)
    let sBad := start { dTq with pattern := none } 10 [] false
    let sDenied := start { dTq with permitted := false } 10 [] false
    sDone.result = some (.error .permissionDenied) ∧
    sUnassured.result = some (.error .unavailable) ∧
    sUnassured.complete = false ∧
    sTimeout.result = some (.error .deadlineExceeded) ∧
    sBad.result = some (.error .invalidArgument) ∧ outbound sBad = none ∧
    sDenied.result = some (.error .permissionDenied) ∧ outbound sDenied = none := by decide

-- Concrete `#guard` witnesses for Stage 5 `dsn~discovery-recursive-async~5`
#guard (visit (start dTq 10 [⟨.topic dT, 0, none, none, .localAuth, 1, 0, 1⟩] false)
  20 (.parent [⟨.topic dT, 0, none, none, .localAuth, 1, 0, 1⟩] false)).result ==
  some (.error .unavailable)
#guard (visit (start dTq 10 [⟨.topic dT, 0, none, none, .localAuth, 1, 0, 1⟩] false)
  20 (.failure true)).result == some (.error .deadlineExceeded)
#guard (visit (start dTq 10 [⟨.topic dT, 0, none, none, .localAuth, 1, 0, 1⟩] false)
  20 (.failure false)).result == some (.error .unavailable)
#guard (start { dTq with permitted := false } 10 [] false).result == some (.error .permissionDenied)
#guard outbound (start { dTq with permitted := false } 10 [] false) == none

/-! ### LRC-68 (`04:DISC-05`): Sender-Side Replication Delay Bound & General No-Extension -/

/-- Debit of the declared maximum replication delay bound `dBound` before whole-second flooring
guarantees positive wire TTL and `calcNow + dBound + u.ttl * 1000 ≤ stop` (`04:DISC-05`,
`dsn~discovery-setservicetopic-update~4`,
`dsn~discovery-setservicetopic-update-finite-entry-ttl~1`). -/
theorem reexportWithDelay_bound (calcNow dBound stop : Nat) (r : Row) (u : Topic)
    (hfin : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (hres : reexportWithDelay calcNow (some dBound) r = some u) :
    0 < u.ttl.toNat ∧ calcNow + dBound + u.ttl.toNat * 1000 ≤ stop := by
  simp only [reexportWithDelay, hfin] at hres
  split at hres
  · cases hres
  · split at hres
    · cases hres
    · exact reexport_bound (calcNow + dBound) stop r.info u hres

/-- Any finite row with less than `1 s` remaining after debiting `dBound` is suppressed (`none`),
never sent as removal `ttl = 0` or unlimited validity (`04:DISC-05`,
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`). -/
theorem reexportWithDelay_subsecond_suppressed (calcNow dBound stop : Nat) (r : Row)
    (hfin : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (hsub : stop < calcNow + dBound + 1000) :
    reexportWithDelay calcNow (some dBound) r = none := by
  simp only [reexportWithDelay, hfin]
  split
  · rfl
  · split
    · rfl
    · exact subsecond_withheld r.info (calcNow + dBound) stop hsub

/-- Without a usable declared maximum replication delay bound (`delayBoundMs = none`), every
finite row is suppressed (`04:DISC-05`,
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`). -/
theorem reexportWithDelay_no_bound_suppressed (calcNow stop : Nat) (r : Row)
    (hfin : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop) :
    reexportWithDelay calcNow none r = none := by
  simp only [reexportWithDelay, hfin]
  split <;> rfl

/-- General no-extension theorem across EVERY permitted receiver invocation time
`recvNow ≤ calcNow + dBound` (`04:DISC-05`, `dsn~discovery-setservicetopic-update~4`,
`dsn~discovery-setservicetopic-update-finite-entry-ttl~1`,
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`):
1. Whenever `propagateDelayed w calcNow (some dBound) recvNow old (.put row)` succeeds
   (`.ok (), rows'`), the newly installed row `r'` at the head of `rows'` has
   `r'.child = w.id`, `r'.invoked = recvNow`, and finite expiry `r'.expires = some exp` with
   `exp ≤ stop` (ZERO lifetime extension for any actual delivery delay within `dBound`).
2. Whenever `stop < calcNow + dBound + 1000` or `delayBoundMs = none`, `propagateDelayed`
   suppresses the add/update with `(.error .deadlineExceeded, old)` leaving `old` untouched. -/
theorem propagateDelayed_no_extension (w : Writer) (calcNow dBound recvNow stop : Nat)
    (old : List Row) (row : Row)
    (hfin : earlier row.expires (limit row.invoked (row.info.ttl.toNat * 1000)) = some stop) :
    (recvNow ≤ calcNow + dBound → ∀ rows',
      propagateDelayed w calcNow (some dBound) recvNow old (.put row) = (.ok (), rows') →
      ∃ r' rest exp, rows' = r' :: rest ∧ r'.child = w.id ∧ r'.info.uri = row.info.uri ∧
        r'.invoked = recvNow ∧ r'.expires = some exp ∧ exp ≤ stop) ∧
    (stop < calcNow + dBound + 1000 →
      propagateDelayed w calcNow (some dBound) recvNow old (.put row) =
        (.error .deadlineExceeded, old)) ∧
    propagateDelayed w calcNow none recvNow old (.put row) = (.error .deadlineExceeded, old) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdelay rows' hok
    unfold propagateDelayed at hok
    cases hre : reexportWithDelay calcNow (some dBound) row with
    | none => simp [hre] at hok
    | some u =>
      simp only [hre] at hok
      obtain ⟨hpos, hbound⟩ := reexportWithDelay_bound calcNow dBound stop row u hfin hre
      have huUri : u.uri = row.info.uri := by
        simp only [reexportWithDelay, hfin] at hre
        split at hre
        · cases hre
        · split at hre
          · cases hre
          · exact export_uri (calcNow + dBound) row.info (some stop) u hre
      have hne0 : (u.ttl == 0) = false := by
        cases h : (u.ttl == 0) with
        | false => rfl
        | true =>
          have h0 : u.ttl = 0 := beq_iff_eq.mp h
          rw [h0] at hpos
          simp at hpos
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
      unfold replicate at hok
      dsimp only at hok
      split at hok
      · simp at hok
      · split at hok
        · simp at hok
        · have hsomeNe : (some u.ttl == some 0) = false := by
            simp [hne0]
          simp only [hsomeNe, Bool.false_eq_true, ↓reduceIte, Option.map_some, List.map_cons,
            List.map_nil, List.cons_append, List.nil_append, Prod.mk.injEq, true_and] at hok
          have hlim : limit recvNow (u.ttl.toNat * 1000) = some (recvNow + u.ttl.toNat * 1000) := by
            have hmul : u.ttl.toNat * 1000 ≠ 0 := by omega
            simp [limit, hmul]
          refine ⟨⟨w.id, u, recvNow,
            earlier (some (recvNow + u.ttl.toNat * 1000)) (limit recvNow (u.ttl.toNat * 1000))⟩,
            _, recvNow + u.ttl.toNat * 1000, hok.symm, rfl, huUri, rfl, ?_, by omega⟩
          simp [hlim, earlier]
  · intro hsub
    simp [propagateDelayed,
      reexportWithDelay_subsecond_suppressed calcNow dBound stop row hfin hsub]
  · simp [propagateDelayed, reexportWithDelay_no_bound_suppressed calcNow stop row hfin]

set_option maxRecDepth 4096 in
/-- Regression witness (`04:DISC-05`, `service.adoc:746` worked example):
- Entry with `1200 ms` remaining and `400 ms` delay bound -> `floor(0.8) = 0 s` -> suppressed.
- Entry with `1400 ms` remaining, `400 ms` delay bound, received at `recvNow = 350 ms` ->
  sent with `ttl = 1 s` and installed with `expires = some 1350 ≤ 1400`.
- Finite entry with undeclared delay bound (`none`) -> suppressed; genuine unlimited entry with
  undeclared delay bound (`none`) -> still replicates! -/
theorem replication_delay_bound_worked_example :
    let domain : Writer := ⟨8, ["a"], true, false⟩
    let r1200 : Row := ⟨7, a, 0, some 1200⟩
    let r1400 : Row := ⟨7, a, 0, some 1400⟩
    let rUnlim : Row := ⟨7, a, 0, none⟩
    propagateDelayed domain 0 (some 400) 200 [] (.put r1200) = (.error .deadlineExceeded, []) ∧
    propagateDelayed domain 0 (some 400) 350 [] (.put r1400) =
      (.ok (), [⟨8, { a with ttl := 1 }, 350, some 1350⟩]) ∧
    propagateDelayed domain 0 none 0 [] (.put r1400) = (.error .deadlineExceeded, []) ∧
    propagateDelayed domain 0 none 50 [] (.put rUnlim) =
      (.ok (), [⟨8, a, 50, none⟩]) := ⟨rfl, rfl, rfl, rfl⟩

/-! ### LRC-65 (`04:DISC-03`): Branch-Winner-Governed Upward Replication & Parent Preservation -/

/-- URI key affected by a single upward `Delta`. -/
def Delta.key : Delta → Uri
  | .put r => r.info.uri
  | .remove t => t.uri

private theorem distinctWriters_map_prov (f : Nat → Provenance) (ns : List Nat) :
    distinctWriters (ns.map fun n => (f n, n)) = (distinctNats ns).map (fun n => (f n, n)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, distinctWriters, distinctNats, ih]
    congr 1
    clear ih
    induction distinctNats ns with
    | nil => rfl
    | cons m ms ih2 =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : m = n
      · simp [h, ih2]
      · have hne : ((f m, m) != (f n, n)) = true :=
          bne_iff_ne.mpr (fun heq => h (congrArg Prod.snd heq))
        simp [h, hne, ih2]

private theorem latestRowForWriter_map (s : Registry) (k : Uri) (w : Nat) (rs : List Row) :
    (latestRowForWriter k w rs).map s.rowEntry =
      latestForWriter k (s.writerProvenance w) w (rs.map s.rowEntry) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [latestRowForWriter, List.map_cons, latestForWriter, ← ih]
    have hcond : ((s.rowEntry r).key == k && (s.rowEntry r).provenance == s.writerProvenance w &&
        (s.rowEntry r).writer == w) = (r.info.uri == k && r.child == w) := by
      by_cases hk : r.info.uri = k
      · by_cases hw : r.child = w
        · simp [Registry.rowEntry, Entry.key, Item.key, hk, hw]
        · simp [Registry.rowEntry, Entry.key, Item.key, hk, hw]
      · simp [Registry.rowEntry, Entry.key, Item.key, beq_false_of_ne hk]
    rw [hcond]
    cases hlat : latestRowForWriter k w rs with
    | none =>
      simp only [Option.map_none]
      split <;> rfl
    | some b =>
      simp only [Option.map_some]
      split
      · rename_i hm
        have hrc : r.child = w := (Bool.and_eq_true _ _ |>.mp hm).2 |> beq_iff_eq.mp
        have hbc : b.child = w := by
          clear ih hcond hm hrc
          induction rs generalizing b with
          | nil => simp [latestRowForWriter] at hlat
          | cons x xs ih2 =>
            unfold latestRowForWriter at hlat
            cases ht : latestRowForWriter k w xs with
            | none =>
              simp only [ht] at hlat
              split at hlat
              · rename_i hxm; cases hlat
                exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hxm).2
              · cases hlat
            | some prev =>
              simp only [ht] at hlat
              split at hlat
              · rename_i hxm; cases hlat
                split
                · exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hxm).2
                · exact ih2 prev ht
              · cases hlat; exact ih2 b ht
        simp only [Registry.rowEntry, hrc, hbc, Nat.lt_irrefl, decide_false, Bool.and_false,
          Bool.or_false]
        split <;> simp [Registry.rowEntry, *]
      · rfl

private theorem foldl_map_rowEntry (s : Registry) (rs : List Row) (acc : Option Row) :
    (rs.foldl (fun a r => match a with
      | none => some r
      | some b => some (if (s.rowEntry r).writerOutranks (s.rowEntry b) then r else b)) acc).map
        s.rowEntry =
    (rs.map s.rowEntry).foldl (fun a e => match a with
      | none => some e
      | some b => some (if e.writerOutranks b then e else b)) (acc.map s.rowEntry) := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, List.map_cons]
    cases acc with
    | none => exact ih (some r)
    | some b =>
      simp only [Option.map_some]
      split
      · exact ih (some r)
      · exact ih (some b)

/-- Exact bridge between `Registry.branchWinner` and `upwardWinner` (`04:DISC-03`,
`def~discovery-upward-candidate-set~1`, `dsn~discovery-upward-replication-branch-winner~1`):
the branch winner selected from `s.rows` maps directly to `upwardWinner` over
`s.rows.map s.rowEntry`. -/
theorem Registry.branchWinner_eq_upwardWinner (s : Registry) (now : Nat) (k : Uri) :
    (s.branchWinner now k).map s.rowEntry = upwardWinner now k (s.rows.map s.rowEntry) := by
  unfold Registry.branchWinner upwardWinner bestForKey upwardCandidates
  dsimp only
  have hfilt : (s.rows.filter fun r =>
      current now r && (s.writerProvenance r.child).inBranch && r.info.uri == k).map s.rowEntry =
      ((s.rows.map s.rowEntry).filter fun e => fresh now e && e.provenance.inBranch).filter
        (fun e => e.key == k) := by
    rw [List.filter_filter, List.filter_map]
    congr 1
    induction s.rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter_cons, Function.comp_def] at ih ⊢
      have hp : (current now r && (s.writerProvenance r.child).inBranch && r.info.uri == k) =
          ((s.rowEntry r).key == k &&
            (fresh now (s.rowEntry r) && (s.rowEntry r).provenance.inBranch)) := by
        simp only [Registry.rowEntry, fresh, current, Entry.key, Item.key]
        by_cases hle : r.invoked ≤ now
        · simp [hle, Bool.and_comm]
        · simp [hle]
      rw [hp]
      split <;> simp [ih]
  rw [← hfilt]
  generalize s.rows.filter (fun r =>
    current now r && (s.writerProvenance r.child).inBranch && r.info.uri == k) = live
  have hmapW : ((live.map s.rowEntry).map fun e => (e.provenance, e.writer)) =
      (live.map Row.child).map (fun n => (s.writerProvenance n, n)) := by
    simp [List.map_map, Function.comp_def, Registry.rowEntry]
  rw [hmapW, distinctWriters_map_prov]
  have hfm : ((distinctNats (live.map Row.child)).filterMap fun w =>
      latestRowForWriter k w live).map s.rowEntry =
      ((distinctNats (live.map Row.child)).map fun n => (s.writerProvenance n, n)).filterMap
        (fun pw => latestForWriter k pw.1 pw.2 (live.map s.rowEntry)) := by
    clear hfilt hmapW
    induction distinctNats (live.map Row.child) with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.filterMap_cons, ← latestRowForWriter_map]
      cases latestRowForWriter k w live <;> simp [ih]
  exact (foldl_map_rowEntry s _ none).trans (by rw [Option.map_none, hfm]; rfl)

private theorem branchWinner_uri (s : Registry) (now : Nat) (k : Uri) (r : Row)
    (h : s.branchWinner now k = some r) : r.info.uri = k := by
  have he : upwardWinner now k (s.rows.map s.rowEntry) = some (s.rowEntry r) := by
    rw [← Registry.branchWinner_eq_upwardWinner, h]
    rfl
  exact bestForKey_key k _ (s.rowEntry r) he

private theorem priorAdvertised_uri (s : Registry) (now : Nat) (k : Uri) (r : Row)
    (h : s.priorAdvertised now k = some r) : r.info.uri = k := by
  unfold Registry.priorAdvertised at h
  cases hadv : s.advertised.find? (·.1 == k) with
  | none =>
    simp only [hadv] at h
    exact branchWinner_uri s now k r h
  | some p =>
    cases p with
    | mk u opt =>
      cases opt with
      | none => simp [hadv] at h
      | some r0 =>
        simp only [hadv] at h
        split at h
        · rename_i hc
          cases h
          exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).2
        · cases h

/-- Loser suppression (`04:DISC-03`, `dsn~discovery-upward-replication-branch-winner~1`):
whenever `s.priorAdvertised now k = sNext.branchWinner now k`, `Registry.upwardChanges` emits NO
delta for key `k`. -/
theorem upwardChanges_suppresses_unchanged_winner (s sNext : Registry) (now : Nat)
    (affected : List Uri) (k : Uri)
    (hsame : s.priorAdvertised now k = sNext.branchWinner now k) :
    ∀ d ∈ s.upwardChanges sNext now affected, d.key ≠ k := by
  intro d hd hdk
  unfold Registry.upwardChanges at hd
  obtain ⟨k', _, hstep⟩ := List.mem_filterMap.mp hd
  have hkEq : k' = k := by
    cases hp : s.priorAdvertised now k' <;> cases hc : sNext.branchWinner now k' <;>
      simp [hp, hc] at hstep
    · rename_i newW
      subst hstep
      exact (branchWinner_uri sNext now k' newW hc).symm.trans hdk
    · rename_i oldW
      subst hstep
      exact (priorAdvertised_uri s now k' oldW hp).symm.trans hdk
    · rename_i oldW newW
      have ⟨_, hdEq⟩ := hstep
      subst hdEq
      exact (branchWinner_uri sNext now k' newW hc).symm.trans hdk
  rw [hkEq, hsame] at hstep
  cases hcur : sNext.branchWinner now k <;> simp [hcur] at hstep

/-- Survivor replacement (`04:DISC-03`): when prior advertised winner `oldW` is superseded by a
distinct surviving own-branch winner `surv` on an affected key `k`, `upwardChanges` emits
`.put surv` and NEVER emits `.remove` for `k`. -/
theorem upwardChanges_replaces_from_survivor (s sNext : Registry) (now : Nat)
    (affected : List Uri) (k : Uri) (oldW surv : Row)
    (haff : k ∈ affected) (hprior : s.priorAdvertised now k = some oldW)
    (hcurr : sNext.branchWinner now k = some surv) (hne : surv ≠ oldW) :
    Delta.put surv ∈ s.upwardChanges sNext now affected ∧
    ∀ t, t.uri = k → Delta.remove t ∉ s.upwardChanges sNext now affected := by
  have hkdist : k ∈ distinctKeys affected := (mem_distinctKeys affected k).mpr haff
  have hneB : (surv == oldW) = false := beq_false_of_ne hne
  constructor
  · unfold Registry.upwardChanges
    exact List.mem_filterMap.mpr ⟨k, hkdist, by simp [hprior, hcurr, hneB]⟩
  · intro t ht hmem
    unfold Registry.upwardChanges at hmem
    obtain ⟨k', _, hstep⟩ := List.mem_filterMap.mp hmem
    cases hp : s.priorAdvertised now k' <;> cases hc : sNext.branchWinner now k' <;>
      simp [hp, hc] at hstep
    rename_i oW
    subst hstep
    have hkeq : k' = k := (priorAdvertised_uri s now k' oW hp).symm.trans ht
    rw [hkeq, hcurr] at hc
    cases hc

/-- Last non-expiry winner removal (`04:DISC-03`,
`dsn~discovery-upward-replication-last-winner-removed~1`): when a live prior advertised winner
`oldW` has no surviving own-branch winner after reconciliation (`branchWinner = none`),
`upwardChanges` emits `.remove oldW.info`. -/
theorem upwardChanges_removes_on_last_winner (s sNext : Registry) (now : Nat)
    (affected : List Uri) (k : Uri) (oldW : Row)
    (haff : k ∈ affected) (hprior : s.priorAdvertised now k = some oldW)
    (hcurr : sNext.branchWinner now k = none) :
    Delta.remove oldW.info ∈ s.upwardChanges sNext now affected := by
  unfold Registry.upwardChanges
  exact List.mem_filterMap.mpr ⟨k, (mem_distinctKeys affected k).mpr haff, by simp [hprior, hcurr]⟩

/-- Delta-stream other-writer preservation (`04:DISC-03`): folding `propagate` over any delta
stream preserves every live row belonging to every other writer (`r.child ≠ w.id`) at the parent
(see `propagate_delta_updates_parent_slice` for `w`'s own slice). -/
theorem propagate_stream_preserves_other_writers (w : Writer) (now : Nat) (deltas : List Delta)
    (parent : List Row) (r : Row) (hmem : r ∈ parent) (hlive : current now r = true)
    (hother : r.child ≠ w.id) :
    r ∈ deltas.foldl (fun xs d => (propagate w now xs d).2) parent := by
  induction deltas generalizing parent with
  | nil => exact hmem
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih
    cases d with
    | remove t =>
      exact other_child w true now (some 0) [t] parent r hmem hlive hother
    | put row =>
      cases hre : reexportWithDelay now (some 0) row with
      | none =>
        simp only [propagate, propagateDelayed, hre]
        exact hmem
      | some t =>
        simp only [propagate, propagateDelayed, hre]
        exact other_child w true now (if t.ttl == 0 then none else some t.ttl) [t] parent r
          hmem hlive hother

set_option maxRecDepth 4096 in
/-- Regression witness (`04:DISC-03`, `D3` + `D6`):
1. `D6` (loser suppression): child 7 (priority 7) reconciles `[a]` (`upward = [.put row7]`);
   subsequent snapshot from lower-priority child 8 (priority 8) for `[a]` is SUPPRESSED
   (`upward` stays `[.put row7]`, length 1) while both slices stay cached locally.
2. `D3` (survivor replacement): flushing child 7 preserves child 8 locally and emits
   `.put row8` (NEVER `.remove a`), so propagating the delta stream to the parent leaves the
   parent holding child 8's surviving record for `a`.
3. Last non-expiry loss: subsequently flushing child 8 emits `.remove a`, which removes `a`
   from the parent slice while leaving every other writer untouched.
4. Direct grantee beats child: a direct grantee (`writerProvenance 1 = .directGrantee`,
   `permission = 3`) suppresses child 7's reconcile AND flush deltas.
5. Expiry produces zero `.remove`: flushing an already-expired row at `now = expires` emits `[]`. -/
theorem reconcile_upward_winner_and_parent_preservation :
    let domain : Writer := ⟨99, ["a"], true, false⟩
    let scope7 : Sync := ⟨7, a.uri⟩
    let scope8 : Sync := ⟨8, a.uri⟩
    let aPerm3 : Topic := { a with permission := some 3 }
    let s1 := reconcile scope7 8 {} (.success [aPerm3] true 8 none)
    let s2 := reconcile scope8 8 s1 (.success [a] true 8 none)
    let s3 := reconcile scope7 8 s2 (.failure .notFound true)
    let s4 := reconcile scope8 8 s3 (.failure .notFound true)
    let parentAfterS2 := s2.upward.foldl (fun xs d => (propagate domain 8 xs d).2) []
    let parentAfterS3 := s3.upward.foldl (fun xs d => (propagate domain 8 xs d).2) []
    let parentAfterS4 := s4.upward.foldl (fun xs d => (propagate domain 8 xs d).2) []
    let regGrantee : Registry :=
      { rows := [⟨1, aPerm3, 0, none⟩]
        writerProvenance := fun w => if w == 1 then .directGrantee else .childReplicated }
    let g1 := reconcile scope7 8 regGrantee (.success [a] true 8 none)
    let g2 := reconcile scope7 8 g1 (.failure .notFound true)
    let regExpired : Registry := { rows := [⟨7, a, 0, some 1000⟩] }
    let expFlush := reconcile scope7 1000 regExpired (.failure .notFound true)
    s1.upward.length = 1 ∧
    s2.upward = s1.upward ∧
    s3.rows = [⟨8, a, 8, none⟩] ∧
    s3.upward = s2.upward ++ [.put ⟨8, a, 8, none⟩] ∧
    parentAfterS2 = [⟨99, aPerm3, 8, none⟩] ∧
    parentAfterS3 = [⟨99, a, 8, none⟩] ∧
    parentAfterS4 = [] ∧
    g1.upward = [] ∧
    g2.upward = [] ∧
    expFlush.upward = [] := by decide

/-- General single-step parent-slice preservation (`04:DISC-03`):
1. Applying `.put newW` via `propagate w now` when `w` is authorized for `newW.info.uri.host`,
   `newW.info.valid`, and `reexportWithDelay now (some 0) newW = some u` installs `u` as the
   unique record for `(w.id, newW.info.uri)` in the parent store.
2. Applying `.remove oldW.info` via `propagate w now` when `w` is authorized and
   `oldW.info.valid` removes `(w.id, oldW.info.uri)` from the parent store (if present) and
   leaves no live row for `(w.id, oldW.info.uri)` whenever the call succeeds. -/
theorem propagate_delta_updates_parent_slice (w : Writer) (now : Nat) (old : List Row) :
    (∀ row u, reexportWithDelay now (some 0) row = some u →
      u.valid = true → (w.directChild || w.grant) = true →
      w.authorities.contains u.uri.host = true →
      ∃ r', (propagate w now old (.put row)).1 = .ok () ∧
        r' ∈ (propagate w now old (.put row)).2 ∧
        r'.child = w.id ∧ r'.info = u ∧
        ∀ x ∈ (propagate w now old (.put row)).2, x.child = w.id → x.info.uri = u.uri → x = r') ∧
    (∀ t, (propagate w now old (.remove t)).1 = .ok () →
      ∀ x ∈ (propagate w now old (.remove t)).2, x.child = w.id → x.info.uri ≠ t.uri) := by
  constructor
  · intro row u hre hval hauth hhost
    simp only [propagate, propagateDelayed, hre]
    unfold replicate
    dsimp only
    have hbad : ([u.uri].isEmpty || ![u].all Topic.valid || !decide [u.uri].Nodup) = false := by
      simp [hval]
    have hperm : (!(w.directChild || w.grant) ||
        ![u.uri].all (fun k => w.authorities.contains k.host)) = false := by
      simp [hauth, List.contains_iff_mem.mp hhost]
    have httl : ((if u.ttl == 0 then none else some u.ttl) == some 0) = false := by
      cases h0 : (u.ttl == 0) <;> simp [h0]
    simp only [hbad, hperm, httl, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    refine ⟨_, trivial, List.mem_cons_self, rfl, rfl, ?_⟩
    intro x hx hxc hxu
    rcases List.mem_cons.mp hx with rfl | hrest
    · rfl
    · have hnot := (List.mem_filter.mp hrest).2
      simp [hxc, hxu] at hnot
  · intro t hok x hx hxc hxu
    simp only [propagate, propagateDelayed] at hok hx
    unfold replicate at hok hx
    dsimp only at hok hx
    split at hok
    · simp at hok
    · rename_i h1
      rw [ite_eq_right h1] at hx
      split at hok
      · simp at hok
      · rename_i h2
        rw [ite_eq_right h2] at hx
        simp only [beq_self_eq_true, ↓reduceIte] at hok hx
        split at hok
        · simp at hok
        · rename_i h3
          rw [ite_eq_right h3] at hx
          have hnot := (List.mem_filter.mp hx).2
          simp [hxc, hxu] at hnot

-- Concrete `#guard` witnesses covering LRC-65 (`04:DISC-01` & `04:DISC-03`),
-- LRC-66 (`04:DISC-02`), LRC-67 (`04:DISC-04`), and LRC-68 (`04:DISC-05`).
#guard bestForKey dTopic
  [⟨.topic dRestr, 0, none, none, .directGrantee, 1, 0, 1⟩,
   ⟨.topic dT, 0, none, none, .directGrantee, 2, 1, 2⟩] ==
  some ⟨.topic dRestr, 0, none, none, .directGrantee, 1, 0, 1⟩
#guard bestForKey dTopic
  [⟨.topic dT, 0, none, none, .directGrantee, 2, 1, 2⟩,
   ⟨.topic dRestr, 0, none, none, .directGrantee, 1, 0, 1⟩] ==
  some ⟨.topic dRestr, 0, none, none, .directGrantee, 1, 0, 1⟩
#guard (visit (start { dTq with parentReconciliation := true, ttl := 1000 } 0
  [⟨.topic { dT with ttl := 1 }, 0, some 1000, some 1000, .childReplicated, 1, 0, 7⟩] false) 500
  (.finish (fun _ => some ⟨.topic { dT with ttl := 60 }, 500, some 60500, some 60500,
    .parentFresh, 2, 0, 99⟩))).result == some (.error .unavailable)
#guard (reconcile ⟨8, a.uri⟩ 8 (reconcile ⟨7, a.uri⟩ 8 {} (.success [a] true 8 none))
  (.success [a] true 8 none)).upward.length == 1
#guard (reexportWithDelay 0 (some 400) ⟨7, a, 0, some 1200⟩).isNone
#guard (reexportWithDelay 0 (some 400) ⟨7, a, 0, some 1400⟩).map Topic.ttl == some 1
#guard (reexportWithDelay 0 none ⟨7, a, 0, some 1400⟩).isNone

/-! ### E07 (`ODD-B-B06`): Dispatch Evidence for Recursive Discovery -/

/-- Dispatch-evidence invariant for a recursive `Search`
(`dsn~discovery-recursive-budget-propagation~2`,
`dsn~discovery-recursive-failed-branch-stop~1`, `dsn~discovery-recursive-failed-branch-status~2`):
every active or consumed parent dispatch has strictly positive whole-millisecond budget (`B ≥ 1`),
and any open incomplete recursive search carries a positive outstanding dispatch. -/
def Search.DispatchValid (s : Search) : Prop :=
  (∀ b, s.dispatchedBudget = some b → 0 < b) ∧
  (∀ b ∈ s.consumedDispatches, 0 < b) ∧
  (s.result = none → s.complete = false → ∃ b, s.dispatchedBudget = some b ∧ 0 < b)

/-- `start` establishes `Search.DispatchValid` for every query and timestamp. -/
theorem start_dispatchValid (q : Query) (now : Nat) (rows : List Entry) (root : Bool)
    (createdAt : Nat := now) :
    (start q now rows root createdAt).DispatchValid := by
  unfold start Search.DispatchValid
  dsimp only
  by_cases hv : valid q = true
  · by_cases hp : q.permitted = true
    · cases hc : (root || !ascends q)
      · by_cases hrem : createdAt + q.ttl.toNat - now = 0
        · simp [hv, hp, hrem]
        · have hpos : 0 < createdAt + q.ttl.toNat - now := Nat.pos_of_ne_zero hrem
          simp [hv, hp, hrem, hpos]
      · simp [hv, hp]
    · have hpf : q.permitted = false := Bool.eq_false_iff.mpr hp
      simp [hv, hpf]
  · have hvf : valid q = false := Bool.eq_false_iff.mpr hv
    simp [hvf]

/-- `visit` preserves `Search.DispatchValid` across every hop and clock advance. -/
theorem visit_dispatchValid (s : Search) (now : Nat) (e : Hop) (h : s.DispatchValid) :
    (visit s now e).DispatchValid := by
  rcases h with ⟨hAct, hCons, hOpen⟩
  unfold visit Search.DispatchValid
  by_cases hskip : (s.result.isSome || decide (now < s.now)) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨hAct, hCons, hOpen⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hresNone : s.result = none := by
      cases hr : s.result with
      | none => rfl
      | some _ => simp [hr] at hskip
    by_cases hgt : now > s.deadline
    · simp only [hgt, ↓reduceIte]
      exact ⟨by simp, hCons, by simp⟩
    · simp only [hgt, ↓reduceIte]
      cases hcomp : s.complete with
      | true =>
        simp only [↓reduceIte]
        cases e <;> exact ⟨hAct, hCons, by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases e with
        | parent rows fs =>
          cases hdb : s.dispatchedBudget with
          | none => exact ⟨by simp, hCons, by simp⟩
          | some b =>
            by_cases hb0 : b = 0
            · simp only [hb0, beq_self_eq_true, ↓reduceIte]
              exact ⟨by simp, hCons, by simp⟩
            · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
              have hbne : (b == 0) = false := beq_false_of_ne hb0
              cases fs with
              | false =>
                simp only [hbne, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                exact ⟨by simp, hCons, by simp⟩
              | true =>
                simp only [hbne, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                split
                · refine ⟨by simp, ?_, by simp⟩
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact hbpos
                  · exact hCons x htl
                · rename_i hrne
                  have hnpos : 0 < remaining { s with now := now } := by
                    have hne : remaining { s with now := now } ≠ 0 := by
                      intro h0
                      apply hrne
                      simpa [remaining] using h0
                    exact Nat.pos_of_ne_zero hne
                  refine ⟨?_, ?_, ?_⟩
                  · intro x hx; cases hx; exact hnpos
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | htl
                    · exact hbpos
                    · exact hCons x htl
                  · intro _ _; exact ⟨_, rfl, hnpos⟩
        | root rows fs =>
          cases hdb : s.dispatchedBudget with
          | none => exact ⟨by simp, hCons, by simp⟩
          | some b =>
            by_cases hb0 : b = 0
            · simp only [hb0, beq_self_eq_true, ↓reduceIte]
              exact ⟨by simp, hCons, by simp⟩
            · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
              have hbne : (b == 0) = false := beq_false_of_ne hb0
              cases fs with
              | false =>
                simp only [hbne, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                exact ⟨by simp, hCons, by simp⟩
              | true =>
                simp only [hbne, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                refine ⟨by simp, ?_, by simp⟩
                intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact hbpos
                · exact hCons x htl
        | failure timedOut =>
          cases timedOut <;> exact ⟨by simp, hCons, by simp⟩
        | finish _ =>
          exact ⟨hAct, hCons, fun _ _ => hOpen hresNone hcomp⟩

/-- `visitTimed` preserves `Search.DispatchValid`. -/
theorem visitTimed_dispatchValid (s : Search) (wall : Option Nat) (e : Hop)
    (h : s.DispatchValid) :
    (visitTimed s wall e).DispatchValid := by
  cases wall with
  | none =>
    simp only [visitTimed]
    split
    · exact h
    · exact ⟨by simp, h.2.1, by simp⟩
  | some now => exact visit_dispatchValid s now e h

/-- Every consumed parent/root hop requires a prior positive dispatch budget (`B ≥ 1 ms`,
`dsn~discovery-recursive-budget-propagation~2`, `dsn~discovery-recursive-failed-branch-status~2`):
neither `consumedDispatches` can grow nor can an incomplete search transition to `complete = true`
without `s.dispatchedBudget = some b` with `0 < b`. -/
theorem consumed_parent_requires_positive_dispatch (s : Search) (now : Nat) (e : Hop)
    (hConsumed : (visit s now e).consumedDispatches.length > s.consumedDispatches.length ∨
      (s.complete = false ∧ (visit s now e).complete = true)) :
    ∃ b, s.dispatchedBudget = some b ∧ 0 < b := by
  unfold visit at hConsumed
  by_cases hskip : (s.result.isSome || decide (now < s.now)) = true
  · simp [hskip] at hConsumed
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hConsumed
    by_cases hgt : now > s.deadline
    · simp [hgt] at hConsumed
    · simp only [hgt, ↓reduceIte] at hConsumed
      cases hcomp : s.complete with
      | true =>
        cases e <;> simp [hcomp] at hConsumed
      | false =>
        simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hConsumed
        cases e with
        | parent rows fs =>
          cases hdb : s.dispatchedBudget with
          | none => simp [hdb] at hConsumed
          | some b =>
            by_cases hb0 : b = 0
            · simp [hdb, hb0] at hConsumed
            · exact ⟨b, rfl, Nat.pos_of_ne_zero hb0⟩
        | root rows fs =>
          cases hdb : s.dispatchedBudget with
          | none => simp [hdb] at hConsumed
          | some b =>
            by_cases hb0 : b = 0
            · simp [hdb, hb0] at hConsumed
            · exact ⟨b, rfl, Nat.pos_of_ne_zero hb0⟩
        | failure timedOut => simp at hConsumed
        | finish _ => simp at hConsumed

/-- E07 regression witness (`ODD-B-B06`, `dsn~discovery-recursive-budget-propagation~2`,
`dsn~discovery-recursive-failed-branch-stop~1`, `dsn~discovery-recursive-failed-branch-status~2`):
1. Start at `D` (`createdAt = 0, ttl = 10, now = 10`, non-root recursive): fails immediately with
   `DeadlineExceeded`, `outbound = none`, `dispatchedBudget = none`; subsequent `.root []` stays
   `DeadlineExceeded` (never `NotFound`).
2. Exhausted intermediate ascent (`now = 0` -> `.parent` at `now = 10 = D`): consumes initial `10`,
   sees `nextBudget = 0 < 1`, terminates immediately with `DeadlineExceeded`, `outbound = none`.
3. Timely issued reply at `D` (`now = 0` -> `.root [r]` at `now = 10 = D` -> `.finish` at `10`):
   consumes `10`, completes at `D`, and returns `.data [.topic dT]`.
4. Multi-hop positive intermediate ascent (`now = 0` -> `.parent` at `4` -> `.root` at `10`):
   records `dispatchedBudget = some 6`, consumes `[6, 10]`, completes at `D`.
5. Invalid and unauthorized precedence at `D`: `InvalidArgument` and `PermissionDenied` precede
   `DeadlineExceeded`.
6. Local, root, and recognized reconciliation reads remain locally complete at `D`.
7. Earlier failed-branch statuses preserved (`.failure false` -> `Unavailable`, `.failure true` ->
   `DeadlineExceeded`, unassured `.root _ false` -> `Unavailable`). -/
theorem discovery_dispatch_evidence_regression :
    let q10 : Query := { dTq with ttl := 10 }
    let eT : Entry := ⟨.topic dT, 0, none, none, .parentFresh, 1, 0, 9⟩
    -- 1. Start at D (createdAt = 0, ttl = 10, now = 10)
    let sAtD := start q10 10 [] false 0
    let sAtDRoot := visit sAtD 10 (.root [] true)
    -- 2. Exhausted intermediate ascent at D
    let s0 := start q10 0 [] false 0
    let sInterExhausted := visit s0 10 (.parent [eT] true)
    -- 3. Timely issued reply accepted at exact D
    let sTimelyRoot := visit s0 10 (.root [eT] true)
    let sTimelyDone := visit sTimelyRoot 10 (.finish (fun _ => none))
    -- 4. Multi-hop positive intermediate ascent
    let sHop1 := visit s0 4 (.parent [] true)
    let sHop2 := visit sHop1 10 (.root [eT] true)
    -- 5. Invalid and unauthorized precedence at D
    let sBadAtD := start { q10 with pattern := none } 10 [] false 0
    let sDeniedAtD := start { q10 with permitted := false } 10 [] false 0
    -- 6. Local, root, and recognized reconciliation reads preserved at D
    let sLocalAtD := start { q10 with recursive := false } 10 [eT] false 0
    let sRootAtD := start q10 10 [eT] true 0
    let sRecAtD := start { q10 with parentReconciliation := true } 10 [] false 0
    -- 7. Earlier failed-branch statuses
    let sFailUnavail := visit s0 5 (.failure false)
    let sFailTimeout := visit s0 5 (.failure true)
    let sUnassured := visit s0 5 (.root [eT] false)
    sAtD.result = some (.error .deadlineExceeded) ∧
    outbound sAtD = none ∧ sAtD.dispatchedBudget = none ∧
    sAtDRoot.result = some (.error .deadlineExceeded) ∧
    sInterExhausted.result = some (.error .deadlineExceeded) ∧
    sInterExhausted.dispatchedBudget = none ∧
    outbound sInterExhausted = none ∧
    sInterExhausted.consumedDispatches = [10] ∧
    sTimelyRoot.complete = true ∧ sTimelyRoot.consumedDispatches = [10] ∧
    sTimelyDone.result = some (.data [.topic dT]) ∧
    sHop1.dispatchedBudget = some 6 ∧ sHop1.result = none ∧
    sHop2.complete = true ∧ sHop2.consumedDispatches = [6, 10] ∧
    sBadAtD.result = some (.error .invalidArgument) ∧
    sDeniedAtD.result = some (.error .permissionDenied) ∧
    sLocalAtD.complete = true ∧ sLocalAtD.result = none ∧
    (visit sLocalAtD 10 (.finish (fun _ => none))).result = some (.data [.topic dT]) ∧
    sRootAtD.complete = true ∧ sRootAtD.result = none ∧
    sRecAtD.complete = true ∧ sRecAtD.result = none ∧
    (visit sRecAtD 10 (.finish (fun _ => none))).result = some (.error .notFound) ∧
    sFailUnavail.result = some (.error .unavailable) ∧
    sFailTimeout.result = some (.error .deadlineExceeded) ∧
    sUnassured.result = some (.error .unavailable) := by decide

/-! ### E08 (`ODD-B-B07`): Keep Advertised Winners Aligned With Emitted Deltas -/

private theorem find?_filter_ne (adv : List (Uri × Option Row)) (u k : Uri) (hne : u ≠ k) :
    (adv.filter (·.1 != u)).find? (·.1 == k) = adv.find? (·.1 == k) := by
  induction adv with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hxu : x.1 = u
    · have hneU : (x.1 != u) = false := by simp [hxu]
      have hneK : (x.1 == k) = false := beq_false_of_ne (hxu ▸ hne)
      simp only [hneU, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hneK]
      exact ih
    · have hneU : (x.1 != u) = true := bne_iff_ne.mpr hxu
      simp only [hneU, ↓reduceIte, List.find?_cons]
      cases (x.1 == k) <;> simp [ih]

/-- Folding a delta for another key leaves key `k`'s advertised record and lifetime untouched. -/
theorem applyAdvertisedDelta_other_key (adv : List (Uri × Option Row)) (d : Delta) (k : Uri)
    (hne : d.key ≠ k) :
    (applyAdvertisedDelta adv d).find? (·.1 == k) = adv.find? (·.1 == k) := by
  cases d with
  | put row =>
    have hneB : (row.info.uri == k) = false := beq_false_of_ne hne
    simp [applyAdvertisedDelta, hneB, find?_filter_ne adv row.info.uri k hne]
  | remove info =>
    have hneB : (info.uri == k) = false := beq_false_of_ne hne
    simp [applyAdvertisedDelta, hneB, find?_filter_ne adv info.uri k hne]

/-- Folding any delta list that omits key `k` leaves key `k`'s advertised entry untouched. -/
theorem foldl_applyAdvertisedDelta_other_key (ds : List Delta) (adv : List (Uri × Option Row))
    (k : Uri) (hnone : ∀ d ∈ ds, d.key ≠ k) :
    (ds.foldl applyAdvertisedDelta adv).find? (·.1 == k) = adv.find? (·.1 == k) := by
  induction ds generalizing adv with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih (applyAdvertisedDelta adv d) (fun x hx => hnone x (List.mem_cons_of_mem _ hx))]
    exact applyAdvertisedDelta_other_key adv d k (hnone d List.mem_cons_self)

private theorem upwardChanges_key_mem (s sNext : Registry) (now : Nat) (affected : List Uri)
    (d : Delta) (hd : d ∈ s.upwardChanges sNext now affected) :
    d.key ∈ affected := by
  unfold Registry.upwardChanges at hd
  obtain ⟨k, hk, hstep⟩ := List.mem_filterMap.mp hd
  have hkMem : k ∈ affected := (mem_distinctKeys affected k).mp hk
  cases hp : s.priorAdvertised now k <;> cases hc : sNext.branchWinner now k <;>
    simp [hp, hc] at hstep
  · rename_i newW
    subst hstep
    simpa [Delta.key, branchWinner_uri sNext now k newW hc] using hkMem
  · rename_i oldW
    subst hstep
    simpa [Delta.key, priorAdvertised_uri s now k oldW hp] using hkMem
  · rename_i oldW newW
    have ⟨_, hdEq⟩ := hstep
    subst hdEq
    simpa [Delta.key, branchWinner_uri sNext now k newW hc] using hkMem

private theorem filter_branch_other_key (q : Sync) (s : Registry) (t : Nat) (k : Uri)
    (hout : q.pattern.accepts k = false) (rs : List Row) :
    (rs.filter (fun x => !owned q x)).filter
      (fun r => current t r && (s.writerProvenance r.child).inBranch && r.info.uri == k) =
    rs.filter
      (fun r => current t r && (s.writerProvenance r.child).inBranch && r.info.uri == k) := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hxk : x.info.uri = k
    · have hnotOwn : (!owned q x) = true := by simp [owned, hxk, hout]
      simp only [hnotOwn, ↓reduceIte, List.filter_cons]
      split <;> simp [ih]
    · have hne : (x.info.uri == k) = false := beq_false_of_ne hxk
      cases (!owned q x) <;> simp [hne, ih]

private theorem filter_updated_other_key (q : Sync) (s : Registry) (t : Nat) (k : Uri)
    (hout : q.pattern.accepts k = false) (upd : List Row)
    (hupd : ∀ r ∈ upd, q.pattern.accepts r.info.uri = true) :
    upd.filter
      (fun r => current t r && (s.writerProvenance r.child).inBranch && r.info.uri == k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  have hne : r.info.uri ≠ k := by
    intro heq
    have hacc := hupd r hr
    rw [heq, hout] at hacc
    cases hacc
  simp [beq_false_of_ne hne]

/-- Advertised locality for unaffected keys (`ODD-B-B07`,
`dsn~discovery-upward-replication-branch-winner~1`,
`dsn~discovery-data-reconciliation-replicator-api~3`, `dsn~discovery-data-reconciliation-data~4`,
`dsn~discovery-data-reconciliation-not-found~4`):
reconciling any child slice `q` whose pattern excludes key `k` leaves key `k`'s stored advertised
entry (and lifetime), its branch winner at every time `t`, and its `priorAdvertised` view at every
time `t` strictly identical — never synthesizing an unseen winner or altering initial no-history
semantics. -/
theorem reconcile_advertised_local (q : Sync) (now : Nat) (s : Registry) (r : Refresh) (k : Uri)
    (hout : q.pattern.accepts k = false) :
    (reconcile q now s r).advertised.find? (·.1 == k) = s.advertised.find? (·.1 == k) ∧
    (∀ t, (reconcile q now s r).branchWinner t k = s.branchWinner t k) ∧
    (∀ t, (reconcile q now s r).priorAdvertised t k = s.priorAdvertised t k) := by
  have holdNe : ∀ x ∈ s.rows.filter (owned q), x.info.uri ≠ k := by
    intro x hx heq
    have ho := (List.mem_filter.mp hx).2
    simp [owned, heq, hout] at ho
  cases r with
  | failure code fullScope =>
    unfold reconcile
    dsimp only
    by_cases hflush : (decide (code = .notFound) && fullScope) = true
    · simp only [hflush, ↓reduceIte]
      have hDeltasNe : ∀ d ∈ s.upwardChanges { s with rows := s.rows.filter (!owned q ·) }
          now ((s.rows.filter (owned q)).map (·.info.uri)), d.key ≠ k := by
        intro d hd hdk
        have hmem := upwardChanges_key_mem _ _ _ _ d hd
        rw [hdk, List.mem_map] at hmem
        obtain ⟨x, hx, hxk⟩ := hmem
        exact holdNe x hx hxk
      have hadv := foldl_applyAdvertisedDelta_other_key _ s.advertised k hDeltasNe
      have hbw : ∀ t, ({ s with
          rows := s.rows.filter (!owned q ·)
          errors := code :: s.errors
          upward := s.upward ++ s.upwardChanges { s with rows := s.rows.filter (!owned q ·) }
            now ((s.rows.filter (owned q)).map (·.info.uri))
          advertised := (s.upwardChanges { s with rows := s.rows.filter (!owned q ·) }
            now ((s.rows.filter (owned q)).map (·.info.uri))).foldl
            applyAdvertisedDelta s.advertised } : Registry).branchWinner t k =
          s.branchWinner t k := by
        intro t
        unfold Registry.branchWinner
        dsimp only
        rw [filter_branch_other_key q s t k hout s.rows]
        rfl
      refine ⟨hadv, hbw, fun t => ?_⟩
      unfold Registry.priorAdvertised
      dsimp only
      rw [hadv]
      cases s.advertised.find? (·.1 == k) with
      | none => exact hbw t
      | some p => cases p with | mk _ opt => cases opt <;> rfl
    · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ => rfl, fun _ => rfl⟩
  | success items fullScope origin capMs =>
    unfold reconcile
    dsimp only
    cases fullScope with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨trivial, fun _ => rfl, fun _ => rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let validRows := items.filter fun i => i.valid && q.pattern.accepts i.uri
      let updated := (validRows.map fun i =>
        let cap := capMs.bind (fun d => limit origin d)
        Row.mk q.child i origin (earlier cap (limit origin (i.ttl.toNat * 1000)))).filter
          (current now)
      have hupdAcc : ∀ row ∈ updated, q.pattern.accepts row.info.uri = true := by
        intro row hrow
        have hmap := (List.mem_filter.mp hrow).1
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmap
        exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hi).2).2
      have hupdNe : ∀ row ∈ updated, row.info.uri ≠ k := by
        intro row hrow heq
        have ha := hupdAcc row hrow
        rw [heq, hout] at ha
        cases ha
      have hDeltasNe :
          ∀ d ∈ s.upwardChanges { s with rows := updated ++ s.rows.filter (!owned q ·) }
          now ((s.rows.filter (owned q)).map (·.info.uri) ++ updated.map (·.info.uri)),
          d.key ≠ k := by
        intro d hd hdk
        have hmem := upwardChanges_key_mem _ _ _ _ d hd
        rw [hdk, List.mem_append] at hmem
        rcases hmem with hl | hr
        · obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hl
          exact holdNe x hx hxk
        · obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hr
          exact hupdNe x hx hxk
      have hadv := foldl_applyAdvertisedDelta_other_key _ s.advertised k hDeltasNe
      have hbw : ∀ t, ({ s with
          rows := updated ++ s.rows.filter (!owned q ·)
          upward := s.upward ++
            s.upwardChanges { s with rows := updated ++ s.rows.filter (!owned q ·) }
              now ((s.rows.filter (owned q)).map (·.info.uri) ++ updated.map (·.info.uri))
          advertised := (s.upwardChanges { s with rows := updated ++ s.rows.filter (!owned q ·) }
              now ((s.rows.filter (owned q)).map (·.info.uri) ++ updated.map (·.info.uri))).foldl
            applyAdvertisedDelta s.advertised } : Registry).branchWinner t k =
          s.branchWinner t k := by
        intro t
        unfold Registry.branchWinner
        dsimp only
        rw [List.filter_append, filter_updated_other_key q s t k hout updated hupdAcc,
          List.nil_append, filter_branch_other_key q s t k hout s.rows]
        rfl
      refine ⟨hadv, hbw, fun t => ?_⟩
      unfold Registry.priorAdvertised
      dsimp only
      rw [hadv]
      cases s.advertised.find? (·.1 == k) with
      | none => exact hbw t
      | some p => cases p with | mk _ opt => cases opt <;> rfl

set_option maxRecDepth 4096 in
/-- E08 regression witness (`ODD-B-B07`):
`A` (child 1, expires at 1000) and `B` (child 2, survives to 60000) share key `a.uri`; unrelated
child 3 owns `b.uri`.
1. Child 3 FIRST under full-scope `NotFound` at `now = 1000`: does NOT advertise `B` internally;
   flushing child 1 emits exactly ONE `.put rowB`, zero `.remove`, and repetition emits nothing.
2. Child 3 FIRST under full-scope `.success [b]` at `now = 1000`: advertises `b` without touching
   `a.uri`'s expired advertised `A`; flushing child 1 emits ONE `.put rowB`, zero `.remove`, and
   repetition emits nothing.
3. Child 3 LAST under both `NotFound` and `.success [b]`: flushing child 1 emits ONE `.put rowB`,
   zero `.remove`, unrelated child 3 leaves `a.uri` advertised as `rowB`, and repetition emits
   nothing.
4. Initial no-history (`advertised = []`) is preserved without synthesizing an unseen winner on
   unrelated child 3, and expiry alone emits zero `.remove`. -/
theorem reconcile_advertised_delta_alignment_regression :
    let aExp : Topic := { a with ttl := 1 }
    let bSurv : Topic := { a with ttl := 60 }
    let rowA : Row := ⟨1, aExp, 0, some 1000⟩
    let rowB : Row := ⟨2, bSurv, 0, some 60000⟩
    let scope1 : Sync := ⟨1, a.uri⟩
    let scope2 : Sync := ⟨2, a.uri⟩
    let scope3 : Sync := ⟨3, b.uri⟩
    let s1 := reconcile scope1 0 {} (.success [aExp] true 0 none)
    let s2 := reconcile scope2 0 s1 (.success [bSurv] true 0 none)
    -- 1. Unrelated child 3 FIRST (NotFound)
    let f1 := reconcile scope3 1000 s2 (.failure .notFound true)
    let f2 := reconcile scope1 1000 f1 (.failure .notFound true)
    let f3 := reconcile scope1 1000 f2 (.failure .notFound true)
    let f4 := reconcile scope2 1000 f3 (.success [bSurv] true 0 none)
    -- 2. Unrelated child 3 FIRST (success [b])
    let g1 := reconcile scope3 1000 s2 (.success [b] true 1000 none)
    let g2 := reconcile scope1 1000 g1 (.failure .notFound true)
    let g3 := reconcile scope1 1000 g2 (.failure .notFound true)
    -- 3. Unrelated child 3 LAST (NotFound and success [b])
    let l1 := reconcile scope1 1000 s2 (.failure .notFound true)
    let l2nf := reconcile scope3 1000 l1 (.failure .notFound true)
    let l2ok := reconcile scope3 1000 l1 (.success [b] true 1000 none)
    let l3nf := reconcile scope1 1000 l2nf (.failure .notFound true)
    let l3ok := reconcile scope1 1000 l2ok (.failure .notFound true)
    -- 4. Initial no-history untouched by unrelated child 3
    let noHist : Registry := { rows := [rowA, rowB] }
    let nh1 := reconcile scope3 1000 noHist (.failure .notFound true)
    let nh2 := reconcile scope3 1000 noHist (.success [b] true 1000 none)
    s2.upward = [.put rowA] ∧
    f1.upward = [.put rowA] ∧
    f1.advertised.find? (·.1 == a.uri) = some (a.uri, some rowA) ∧
    f2.upward = [.put rowA, .put rowB] ∧
    f3.upward = [.put rowA, .put rowB] ∧
    f4.upward = [.put rowA, .put rowB] ∧
    g1.advertised.find? (·.1 == a.uri) = some (a.uri, some rowA) ∧
    g2.upward = [.put rowA, .put ⟨3, b, 1000, none⟩, .put rowB] ∧
    g3.upward = g2.upward ∧
    l1.upward = [.put rowA, .put rowB] ∧
    l2nf.upward = [.put rowA, .put rowB] ∧
    l3nf.upward = [.put rowA, .put rowB] ∧
    l2ok.upward = [.put rowA, .put rowB, .put ⟨3, b, 1000, none⟩] ∧
    l3ok.upward = l2ok.upward ∧
    nh1.advertised.find? (·.1 == a.uri) = none ∧
    nh2.advertised.find? (·.1 == a.uri) = none := by decide

end UPProtocol.Execution.Discovery
