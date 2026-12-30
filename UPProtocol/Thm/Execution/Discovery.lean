import UPProtocol.Spec.Execution.Discovery

/-!
# Discovery invariants and executable traces

## Main theorems
`bestForKey_perm` gives stable winner selection. The search proofs track authorizations,
source versions, lifetime, recursive budgets and branch scope. Registry proofs cover
overlapping pushes, exact slice replacement, successful propagation and delivery history.

## up-spec References
* up-l3/udiscovery/v3/client.adoc
  * 59-61 `dsn~discovery-client-apis-rpc-client~1`
  * 89-91 `dsn~discovery-findservices-mandatory-ue-id~1`
  * 98-100 `dsn~discovery-findservices-instance-uri-matching~2`
  * 109-111 `dsn~discovery-findservices-error-empty-uri~1`
  * 118-120 `dsn~discovery-findservices-error-invalid-argument~2`
  * 127-129 `dsn~discovery-findservices-error-permission-denied~4`
  * 136-138 `dsn~discovery-client-findservices-error-notfound~3`
  * 280-282 `dsn~discovery-getservicetopics-wildcard-support~3`
  * 289-291 `dsn~discovery-getservicetopics-error-invalid-argument~2`
  * 298-300 `dsn~discovery-getservicetopics-error-permission-denied~4`
  * 307-309 `dsn~discovery-client-getservicetopics-error-notfound~3`
* up-l3/udiscovery/v3/service.adoc
  * 56-58 `dsn~discovery-query-evaluation-order~2`
  * 65-67 `dsn~discovery-query-visibility-filtering~2`
  * 92-94 `dsn~discovery-findservices-error-invalid~3`
  * 101-103 `dsn~discovery-findservices-error-permission~3`
  * 110-112 `dsn~discovery-findservices-error-notfound~3`
  * 124-126 `dsn~discovery-getservicetopics-error-invalid~3`
  * 133-135 `dsn~discovery-getservicetopics-error-permission~3`
  * 142-144 `dsn~discovery-getservicetopics-error-notfound~3`
  * 170-172 `dsn~discovery-recursive-authority-wildcard~2`
  * 179-181 `dsn~discovery-recursive-authority-wildcard-service~1`
  * 188-190 `dsn~discovery-recursive-local-first~3`
  * 197-199 `dsn~discovery-recursive-central~4`
  * 206-208 `dsn~discovery-recursive-async~5`
  * 215-217 `dsn~discovery-recursive-failed-branch-status~2`
  * 224-226 `dsn~discovery-recursive-failed-branch-stop~1`
  * 233-235 `dsn~discovery-recursive-async-ttl-timeout~1`
  * 242-244 `dsn~discovery-recursive-budget-propagation~2`
  * 253-255 `dsn~discovery-recursive-parent-child-identity~1`
  * 280-282 `dsn~discovery-recursive-parent-full-visibility-assured~1`
  * 289-291 `dsn~discovery-recursive-parent-permission-denied-failed-branch~1`
  * 298-300 `dsn~discovery-recursive-caller-visibility-at-child~1`
  * 307-309 `dsn~discovery-findservices-service-visibility-policy~2`
  * 316-318 `dsn~discovery-findservices-policy-unavailable-stop~1`
  * 325-327 `dsn~discovery-findservices-policy-unavailable-status~1`
  * 371-373 `dsn~discovery-recursive-internal~3`
  * 380-382 `dsn~discovery-cached-entry-no-zero-ttl-reexport~1`
  * 389-391 `dsn~discovery-recursive-merge-precedence~3`
  * 455-457 `dsn~discovery-setservicetopic-update~4`
  * 464-466 `dsn~discovery-setservicetopic-update-finite-entry-ttl~1`
  * 473-475 `dsn~discovery-setservicetopic-update-subsecond-not-sent~1`
  * 482-484 `dsn~discovery-setservicetopic-update-forever~2`
  * 491-493 `dsn~discovery-setservicetopic-remove~2`
  * 513-517 `def~discovery-concrete-topic-key~1`
  * 524-526 `dsn~discovery-inter-node-authority-qualification~2`
  * 533-538 `def~discovery-upward-candidate-set~1`
  * 545-547 `dsn~discovery-upward-replication-branch-winner~1`
  * 554-556 `dsn~discovery-reconciliation-snapshot-branch-winners~1`
  * 563-565 `dsn~discovery-upward-replication-last-winner-removed~1`
  * 572-574 `dsn~discovery-setservicetopic-receiver-update-own-slice~1`
  * 581-583 `dsn~discovery-setservicetopic-receiver-retention~1`
  * 590-592 `dsn~discovery-setservicetopic-receiver-remove~2`
  * 617-619 `dsn~discovery-setservicetopic-error-precedence~2`
  * 626-628 `dsn~discovery-setservicetopic-error-no-mutation~2`
  * 635-637 `dsn~discovery-setservicetopic-error-empty~1`
  * 653-655 `dsn~discovery-setservicetopic-error-duplicate-topic~1`
  * 671-673 `dsn~discovery-setservicetopic-error-invalid~4`
  * 680-682 `dsn~discovery-setservicetopic-descriptor-consistency~1`
  * 689-691 `dsn~discovery-setservicetopic-error-permission~3`
  * 698-700 `dsn~discovery-setservicetopic-error-notfound~4`
  * 814-816 `dsn~discovery-data-reconciliation-child~2`
  * 850-852 `dsn~discovery-data-reconciliation-replicator-api~3`
  * 859-861 `dsn~discovery-data-reconciliation-central-writes~1`
  * 879-881 `dsn~discovery-data-reconciliation-full-scope~1`
  * 888-890 `dsn~discovery-data-reconciliation-push-ordering~2`
  * 897-899 `dsn~discovery-data-reconciliation-abort-refetch~1`
  * 908-910 `dsn~discovery-data-reconciliation-data~4`
  * 917-919 `dsn~discovery-data-reconciliation-not-found~4`
  * 926-928 `dsn~discovery-data-reconciliation-failure-logged~1`
  * 935-937 `dsn~discovery-data-reconciliation-failure-keeps-cache~2`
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
(`dsn~discovery-recursive-merge-precedence~3`). -/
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

private theorem earlier_some_lt (now a : Nat) (b : Option Nat)
    (h : (earlier (some a) b).all (fun x => decide (now < x)) = true) : now < a := by
  cases b with
  | none => simpa [earlier] using h
  | some k => simp [earlier] at h; omega

/-- Strict half-open residence bound from response creation: positive parent TTL
strictly caps residence (`received ≤ now ∧ now < created + ttl.toNat`). -/
theorem residence_bound (created received now : Nat) (ttl : UInt32) (i : Item)
    (prov : Provenance) (upd pri : Nat) (srcLim : Option Nat) (writer : Nat)
    (positive : ttl.toNat ≠ 0)
    (hit : fresh now (fromParent created received ttl i prov upd pri srcLim writer) = true) :
    received ≤ now ∧ now < created + ttl.toNat := by
  unfold fresh fromParent at hit
  dsimp only at hit
  have hlim : limit created ttl.toNat = some (created + ttl.toNat) := by
    simp [limit, positive]
  rw [hlim, Bool.and_eq_true] at hit
  replace hit := hit.1
  rw [Bool.and_eq_true] at hit
  exact ⟨of_decide_eq_true hit.1, earlier_some_lt now _ _ hit.2⟩

/-- A positive remaining wire lifetime fits within the original absolute bound. -/
theorem reexport_bound (now stop : Nat) (t u : Topic)
    (sent : exportTopic now t (some stop) = some u) :
    0 < u.ttl.toNat ∧ now + u.ttl.toNat * 1000 ≤ stop := by
  simp [exportTopic] at sent
  split at sent <;> obtain ⟨h, rfl⟩ := sent <;> simp <;> omega

/-- Debit of the declared maximum replication delay bound `dBound` before whole-second flooring
guarantees positive wire TTL and `calcNow + dBound + u.ttl * 1000 ≤ stop` (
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
never sent as removal `ttl = 0` or unlimited validity (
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
finite row is suppressed (
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`). -/
theorem reexportWithDelay_no_bound_suppressed (calcNow stop : Nat) (r : Row)
    (hfin : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop) :
    reexportWithDelay calcNow none r = none := by
  simp only [reexportWithDelay, hfin]
  split <;> rfl

section QueryProofs
variable {q : Query} {now budget : Nat} {es : List Entry} {path : List Level}
  {hook : Entry → Option Renewal} {xs : List Item} {e f : Entry} {y : Item}

private theorem winner {pool : List Entry} (h : e ∈ unique pool) :
    bestForKey e.key pool = some e := by
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
  rw [bestForKey_key _ _ _ hk, hk]

private theorem chosen (h : e ∈ select q now es path) :
    admitted q q.site now e = true := by
  have hm := bestForKey_mem _ _ _ (winner h)
  simp only [candidates] at hm
  split at hm
  · rcases List.mem_append.mp hm with h₁ | h₂
    · exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp h₁).2).2
    · exact (List.mem_filter.mp h₂).2
  · contradiction

private theorem inventory_consistent (h : (select q now es path).isEmpty = false) :
    consistent (inventory q q.site now es) = true := by
  apply Decidable.byContradiction
  intro bad
  simp [select, candidates, bad, unique, distinctKeys] at h

private theorem admitted_props {site : Site} (h : admitted q site now e = true) :
    fresh now e = true ∧ matchesItem q e.item = true ∧
      (isReconciliationRead q = true → e.provenance.inBranch = true) ∧
      e.branchPriority = site.priority e.writer := by
  simp only [admitted, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, fun hr => ?_, h.2⟩
  simpa [hr] using h.1.2

private theorem replaced {pool : List Entry} {r : Renewal}
    (h : replacement q now budget pool e r = some f) :
    f.key = e.key ∧ admitted q q.site now f = true ∧ refreshEligible e f = true ∧
      renewalEntry q now budget r = some f := by
  unfold replacement at h
  cases he : renewalEntry q now budget r <;> simp [he, Option.filter] at h
  obtain ⟨⟨⟨⟨⟨_, hk⟩, ha⟩, hw⟩, _⟩, rfl⟩ := h
  exact ⟨hk, ha, hw, rfl⟩

/-- Accepted refreshes satisfy the same stable slot and unique version assumptions as
`bestForKey_perm`. A priority change cannot make an older same-slot version eligible. -/
theorem replacement_wellFormed {pool : List Entry} {r : Renewal}
    (h : replacement q now budget pool e r = some f) :
    WellFormedKey e.key [e, f] ∧
      (f.provenance = e.provenance → f.writer = e.writer →
        f.branchPriority = e.branchPriority ∧
          (e = f ∨ (e.updateSeq < f.updateSeq ∧ e.origin ≤ f.origin))) := by
  have hw := (replaced h).2.2.1
  have same : f.provenance = e.provenance → f.writer = e.writer →
      f.branchPriority = e.branchPriority ∧
        (e = f ∨ (e.updateSeq < f.updateSeq ∧ e.origin ≤ f.origin)) := by
    intro hp hi
    simpa [refreshEligible, hp, hi] using hw
  refine ⟨⟨?_, ?_⟩, same⟩
  · intro a ha b hb _ _ hp hi hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try rfl
    · exact (same hp.symm hi.symm).2.resolve_right (fun hlt => (Nat.ne_of_lt hlt.1) hn)
    · exact ((same hp hi).2.resolve_right (fun hlt => (Nat.ne_of_lt hlt.1) hn.symm)).symm
  · intro a ha b hb _ _ hp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try rfl
    · exact (same hp.symm hi.symm).1.symm
    · exact (same hp hi).1

private theorem source_cases {pool : List Entry}
    (h : source hook q now budget pool e = f) :
    e = f ∨ ∃ r, hook e = some r ∧ replacement q now budget pool e r = some f := by
  unfold source at h
  split at h
  · exact .inl h
  · cases hr : hook e with
    | none => exact .inl (by simpa [hr] using h)
    | some r =>
      cases he : replacement q now budget pool e r with
      | none => exact .inl (by simpa [hr, he] using h)
      | some g =>
        have eq : g = f := by simpa [hr, he] using h
        exact .inr ⟨r, rfl, eq ▸ he⟩

private theorem success (h : resolveWith hook q now es budget path = .data xs) :
    (∀ x ∈ select q now es path, assessable q x.item = true) ∧
    xs = (sources hook q now budget es path).filterMap (emit now) := by
  unfold resolveWith at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ha =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ⟨by simpa using ha, (Result.data.inj h).symm⟩

/-- Each output has a selected original winner and either that same source or an actual
validated hook result. Visibility is checked before and after any substitution. -/
theorem origin (h : resolveWith hook q now es budget path = .data xs) (hy : y ∈ xs) :
    ∃ a ∈ select q now es path, allowed q a.item = true ∧
      ∃ b, admitted q q.site now b = true ∧ allowed q b.item = true ∧ b.key = a.key ∧
        emit now b = some y ∧ (a = b ∨ ∃ r, hook a = some r ∧
          replacement q now budget (candidates q now es path) a r = some b) := by
  rw [(success h).2] at hy
  obtain ⟨b, hb, hout⟩ := List.mem_filterMap.mp hy
  obtain ⟨hm, hvis⟩ := List.mem_filter.mp hb
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  obtain ⟨hs, hallow⟩ := List.mem_filter.mp ha
  have hs' := source_cases he
  refine ⟨a, hs, hallow, b, ?_, hvis, ?_, hout, hs'⟩
  · rcases hs' with rfl | ⟨_, _, hr⟩
    · exact chosen hs
    · exact (replaced hr).2.1
  · rcases hs' with rfl | ⟨_, _, hr⟩
    · rfl
    · exact (replaced hr).1

private theorem emit_preserves (h : emit now e = some y) :
    y.key = e.key ∧ (∀ query, allowed query y = allowed query e.item) := by
  unfold emit at h
  unfold Entry.key
  cases hi : e.item <;> rw [hi] at h
  · cases h
    exact ⟨rfl, fun _ => rfl⟩
  · cases he : e.metadataUntil <;>
      simp only [exportTopic, he] at h <;> split at h <;> (try split at h) <;> cases h <;>
      exact ⟨rfl, fun _ => rfl⟩

/-- Successful completion establishes assessability of every winner and authorization of
every output, even when a different winning instance would otherwise be disclosed. -/
theorem authorized_resolveWith (h : resolveWith hook q now es budget path = .data xs) :
    (∀ x ∈ select q now es path, assessable q x.item = true) ∧
    ∀ item ∈ xs, allowed q item = true := by
  refine ⟨(success h).1, ?_⟩
  intro item hi
  obtain ⟨_, _, _, b, _, hvis, _, he, _⟩ := origin h hi
  exact ((emit_preserves he).2 q).trans hvis

/-- The same whole-call assessment is mandatory without renewals. -/
theorem authorized (h : resolve q now es budget path = .data xs) :
    (∀ x ∈ select q now es path, assessable q x.item = true) ∧
    ∀ item ∈ xs, allowed q item = true :=
  authorized_resolveWith h

/-- No output under a hidden winner's key, including by a renewal of another winner. -/
theorem hidden_winner_no_substitute (hw : e ∈ select q now es path)
    (hidden : allowed q e.item = false) (h : resolveWith hook q now es budget path = .data xs)
    (hy : y ∈ xs) : y.key ≠ e.key := by
  obtain ⟨a, ha, va, _, _, _, hk, he, _⟩ := origin h hy
  intro eq
  have key := (hk.symm.trans (emit_preserves he).1.symm).trans eq
  have win := winner ha
  rw [key, winner hw] at win
  cases Option.some.inj win
  simp [hidden] at va

/-- On the actual completion path, a finite advertised lifetime fits within both the source
horizon and the creation-based upper bound. -/
theorem resolved_source {s : Search} {t : Topic}
    (pending : s.result = none) (done : s.complete = true)
    (h : (visit s now (.finish hook)).result = some (.data xs)) (hy : .topic t ∈ xs) :
    ∃ b u, b ∈ sources hook s.query now (s.deadline - now) s.rows s.path ∧
      b.item = .topic u ∧ fresh now b = true ∧
      (u.ttl ≠ 0 → ∃ stop, b.metadataUntil = some stop ∧ 0 < t.ttl.toNat ∧
        now + t.ttl.toNat * 1000 ≤ stop ∧ stop ≤ b.origin + u.ttl.toNat * 1000) := by
  simp only [visit, pending, done, Option.isSome_none, Bool.false_or] at h
  split at h
  · simp [pending] at h
  split at h
  · cases h
  replace h := Option.some.inj h
  unfold remaining at h
  rw [(success h).2] at hy
  obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp hy
  have hv : admitted s.query s.query.site now b = true := by
    obtain ⟨hm, _⟩ := List.mem_filter.mp hb
    obtain ⟨a, ha, hs⟩ := List.mem_map.mp hm
    rcases source_cases hs with rfl | ⟨_, _, hr⟩
    · exact chosen (List.mem_filter.mp ha).1
    · exact (replaced hr).2.1
  have hf := (admitted_props hv).1
  unfold emit at he
  cases hi : b.item <;> rw [hi] at he
  · cases he
  · rename_i u
    refine ⟨b, u, hb, hi, hf, fun pos => ?_⟩
    have bound := hf
    simp only [fresh, Bool.and_eq_true] at bound
    have cap := bound.2.1.2
    simp [Entry.bounded, hi, pos] at cap
    cases stopEq : b.metadataUntil with
    | none => simp [stopEq] at cap
    | some stop =>
      have le : stop ≤ b.origin + u.ttl.toNat * 1000 := by simpa [stopEq] using cap
      rw [stopEq, Option.map_eq_some_iff] at he
      obtain ⟨v, out, eq⟩ := he
      cases eq
      exact ⟨stop, rfl, (reexport_bound _ _ _ _ out).1, (reexport_bound _ _ _ _ out).2, le⟩

private theorem service_match (find : q.method = .find) (hw : e ∈ select q now es path) :
    ∃ u, e.item = .service u ∧ u.reply = true ∧ q.pattern.any (·.accepts u) = true := by
  have ht := (admitted_props (chosen hw)).2.1
  cases hp : q.pattern <;> cases hi : e.item <;>
    simp [matchesItem, hp, hi, find] at ht ⊢
  exact ht

private theorem find_exact (find : q.method = .find)
    (h : resolveWith hook q now es budget path = .data xs) :
    xs = (visible q now es path).map Entry.item := by
  rw [(success h).2]
  unfold sources
  generalize hvis : visible q now es path = vs
  have good : ∀ e ∈ vs, allowed q e.item = true ∧ ∃ u, e.item = .service u := by
    rw [← hvis]
    intro a ha
    obtain ⟨hw, hallow⟩ := List.mem_filter.mp ha
    obtain ⟨u, hu, _⟩ := service_match find hw
    exact ⟨hallow, u, hu⟩
  clear hvis
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨va, u, hu⟩ := good a (by simp)
    have src : source hook q now budget (candidates q now es path) a = a := by
      simp [source, emit, hu]
    have out : emit now a = some a.item := by simp [emit, hu]
    simp only [List.map_cons, src, List.filter_cons, va, ↓reduceIte, List.filterMap_cons,
      out, ih (fun x hx => good x (by simp [hx]))]

private theorem finished {s : Search} (pending : s.result = none) (done : s.complete = true)
    (h : (visit s now (.finish hook)).result = some (.data xs)) :
    resolveWith hook s.query now s.rows (s.deadline - now) s.path = .data xs := by
  simp only [visit, pending, done, Option.isSome_none, Bool.false_or] at h
  split at h
  · simp [pending] at h
  split at h
  · cases h
  exact Option.some.inj h

/-- At completion, FindServices returns exactly the visible winners once each. Every output
is a concrete resource-zero URI accepted by the unmodified original pattern. -/
theorem findServices_exact {s : Search} (pending : s.result = none) (done : s.complete = true)
    (find : s.query.method = .find)
    (h : (visit s now (.finish hook)).result = some (.data xs)) :
    xs = (visible s.query now s.rows s.path).map Entry.item ∧
    (xs.map Item.key).Nodup ∧
    ∀ x ∈ xs, ∃ u, x = .service u ∧ u.reply = true ∧
      s.query.pattern.any (·.accepts u) = true := by
  have eq := find_exact find (finished pending done h)
  refine ⟨eq, ?_, ?_⟩
  · rw [eq, List.map_map]
    exact (unique_keys _).sublist ((List.filter_sublist ..).map Entry.key)
  · rw [eq]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact service_match find (List.mem_filter.mp ha).1

/-- Every visible matching service key in the input occurs in the completed output. -/
theorem service_key_complete (find : q.method = .find)
    (h : resolveWith hook q now es budget path = .data xs) (k : Uri) :
    k ∈ xs.map Item.key ↔ k ∈ (candidates q now es path).map Entry.key ∧
      allowed q (.service k) = true := by
  rw [find_exact find h, List.map_map, ← key_membership]
  constructor
  · intro hk
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp hk
    obtain ⟨hw, va⟩ := List.mem_filter.mp ha
    obtain ⟨u, hu, _⟩ := service_match find hw
    refine ⟨List.mem_map.mpr ⟨a, hw, eq⟩, ?_⟩
    simpa [← eq, hu, Item.key] using va
  · rintro ⟨hk, va⟩
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp hk
    obtain ⟨u, hu, _⟩ := service_match find (show a ∈ select q now es path from ha)
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by
      simpa [← eq, Entry.key, hu, Item.key] using va⟩, eq⟩

/-- An unassessable winner precludes even all-hidden denial on a valid completed scope. -/
theorem policy_failure (ok : valid q = true) (perm : q.permitted = true)
    (scope : pathValid q now (now + budget) q.site path = true)
    (hw : e ∈ select q now es path) (hu : assessable q e.item = false) :
    resolveWith hook q now es budget path = .error .unavailable := by
  have hn : (select q now es path).isEmpty = false := by
    simp only [List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hw
  have ha : (select q now es path).all (fun x => assessable q x.item) = false := by
    simp only [List.all_eq_false]
    exact ⟨e, hw, by simp [hu]⟩
  simp [resolveWith, ok, perm, scope, hn, ha, inventory_consistent hn]

/-- At a timely finish the whole call fails on a missing policy, even at equality.
A failed clock read or late observation takes the timeout path before stage 4. -/
theorem policy_failure_timed (s : Search) (pending : s.result = none)
    (done : s.complete = true) (forward : s.now ≤ now)
    (ok : valid s.query = true) (perm : s.query.permitted = true)
    (scope : now ≤ s.deadline → pathValid s.query now s.deadline s.query.site s.path = true)
    (hw : e ∈ select s.query now s.rows s.path) (hu : assessable s.query e.item = false) :
    (visitTimed s (some now) (.finish hook)).result =
      some (.error (if s.deadline < now then .deadlineExceeded else .unavailable)) ∧
    (visitTimed s none (.finish hook)).result = some (.error .deadlineExceeded) := by
  by_cases late : s.deadline < now
  · simp [visitTimed, visit, pending, Nat.not_lt.mpr forward, late, Search.stop]
  have le := Nat.le_of_not_lt late
  have validPath : pathValid s.query now (now + (s.deadline - now)) s.query.site s.path = true :=
    by rw [Nat.add_sub_of_le le]; exact scope le
  simp [visitTimed, visit, pending, done, Nat.not_lt.mpr forward, late, remaining,
    policy_failure (hook := hook) ok perm validPath hw hu]

/-- A recognized read cannot consume rank-four data. The actual winner and the exact
optional renewal that produced the wire item are retained as witnesses. -/
theorem reconciliation_visit_branch_only {s : Search} (pending : s.result = none)
    (done : s.complete = true) (recog : isReconciliationRead s.query = true)
    (h : (visit s now (.finish hook)).result = some (.data xs)) (hy : y ∈ xs) :
    ∃ a ∈ select s.query now s.rows s.path, a.provenance.inBranch = true ∧
      ∃ b, b.provenance.inBranch = true ∧ allowed s.query b.item = true ∧
        emit now b = some y ∧ (a = b ∨ ∃ r, hook a = some r ∧
          replacement s.query now (s.deadline - now) (candidates s.query now s.rows s.path)
            a r = some b) := by
  obtain ⟨a, ha, _, b, hb, hv, _, he, hr⟩ := origin (finished pending done h) hy
  exact ⟨a, ha, (admitted_props (chosen ha)).2.2.1 recog, b, (admitted_props hb).2.2.1 recog,
    hv, he, hr⟩

/-- A local reconciliation with no live matching branch row misses even if there are expired
matches and fresh parent-cache entries. -/
theorem reconciliation_parent_only_not_found (recog : isReconciliationRead q = true)
    (ok : valid q = true) (perm : q.permitted = true)
    (empty : ∀ x ∈ es, localKey x = true → x.provenance.inBranch = true →
      fresh now (inContext q q.site x) = true →
      matchesItem q (inContext q q.site x).item = false) :
    resolveWith hook q now es budget [] = .error .notFound := by
  have hem : inventory q q.site now es = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm, hpred⟩ := List.mem_filter.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hs, key⟩ := List.mem_filter.mp ha
    simp only [Bool.and_eq_true] at hpred
    obtain ⟨hf, hm, hbr, _⟩ := admitted_props hpred.2
    have hp : (inContext q q.site a).provenance = a.provenance := by
      simp [inContext, qualifies, recog, Entry.qualify]
    rw [empty a hs key (hp ▸ hbr recog) hf] at hm
    contradiction
  simp [resolveWith, ok, perm, pathValid, grantsValid, ascends, recog, select, candidates,
    returning, consistent, hem,
    unique, distinctKeys]

/-- Upward payloads contain only fresh branch topics, each valid and authority-qualified. -/
theorem upward_replicate_branch_only (site : Site) (t : Nat) (rows : List Entry) :
    ((upwardReplicate site t rows).map Entry.key).Nodup ∧
    ∀ x ∈ upwardReplicate site t rows, fresh t x = true ∧ x.provenance.inBranch = true ∧
      ∃ info, x.item = .topic info ∧ info.valid = true ∧ info.uri.host ≠ "" := by
  refine ⟨unique_keys _, ?_⟩
  intro x hx
  have hm := bestForKey_mem _ _ _ (winner hx)
  have ha := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
  simp only [Bool.and_eq_true] at ha
  refine ⟨ha.1.1.1, ha.1.1.2, ?_⟩
  have ht := ha.2
  cases hi : x.item <;> simp [hi] at ht ⊢
  exact ht

end QueryProofs

/-- Operational grant invariant, measured at creation rather than at reply time. -/
def Dispatch.Valid (d : Dispatch) (deadline : Nat) : Prop :=
  0 < d.granted ∧ d.granted ≤ 0xffffffff ∧ d.granted ≤ deadline - d.created ∧
    d.created + d.granted ≤ deadline ∧ d.granted ≤ min (deadline - d.created) 0xffffffff

/-- Both the outstanding dispatch and every consumed grant have a valid creation witness. -/
def Search.DispatchValid (s : Search) : Prop :=
  (∀ d, s.dispatchedBudget = some d → d.Valid s.deadline) ∧
    ∀ d ∈ s.consumedDispatches, d.Valid s.deadline

/-- Every outbound call is under the child identity and fits the wire and the original clock. -/
theorem issue_valid {q : Query} {site : Site} {now deadline : Nat} {d : Dispatch}
    (h : issue q site now deadline = some d) :
    d.Valid deadline ∧ d.created = now ∧ d.child = site.host ∧ site.parent = some d.parent := by
  unfold issue at h
  split at h
  · rename_i pos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pos
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by simp [Dispatch.Valid]; omega, rfl, rfl, hp⟩
  · cases h

private theorem earlier_grant {d : Dispatch} {early deadline : Nat}
    (h : d.Valid early) (le : early ≤ deadline) : d.Valid deadline := by
  unfold Dispatch.Valid at *
  omega

/-- Start rejection is independent of any subsequent parent branch status. -/
theorem start_denial (q : Query) (now : Nat) (rows : List Entry) :
    (valid q = false → (start q now rows).result = some (.error .invalidArgument) ∧
      outbound (start q now rows) = none) ∧
    (valid q = true → q.permitted = false →
      (start q now rows).result = some (.error .permissionDenied) ∧
      outbound (start q now rows) = none) := by
  constructor <;> intros <;> simp_all [outbound, start]

/-- Zero remainder cannot produce a dispatch. -/
theorem start_dispatchValid (q : Query) (now : Nat) (rows : List Entry) (createdAt : Nat) :
    (start q now rows createdAt).DispatchValid := by
  refine ⟨?_, by simp [Search.consumedDispatches, start]⟩
  intro d hd
  simp only [start] at hd ⊢
  have grant {b : Bool} {a : Option Dispatch} (hx : (if b then a else none) = some d) :
      a = some d := by cases b <;> simp_all
  exact (issue_valid (grant hd)).1

private theorem receive_valid (s : Search) (l : Level) (root : Bool) (h : s.DispatchValid) :
    (receive s l root).DispatchValid := by
  unfold receive
  split
  · exact ⟨by simp [Search.stop], h.2⟩
  split
  · exact ⟨by simp [Search.stop], h.2⟩
  next he =>
    have hd := h.1 l.auth.request (by simpa using he)
    split
    · exact ⟨by simp [Search.stop], h.2⟩
    split
    · exact ⟨by simp [Search.stop], h.2⟩
    have consumed : ∀ d ∈ s.consumedDispatches ++ [l.auth.request], d.Valid s.deadline := by
      intro d hm
      rcases List.mem_append.mp hm with hs | hl
      · exact h.2 d hs
      · simpa [List.mem_singleton.mp hl] using hd
    dsimp only
    (repeat' split) <;>
      refine ⟨?_, by
        simp only [Search.stop, Search.consumedDispatches, List.map_map, Function.comp_def,
          Level.stamp, List.map_append]
        exact consumed⟩
    all_goals first
      | exact fun _ hx => earlier_grant (issue_valid hx).1 hd.2.2.2.1
      | simp [Search.stop]

/-- A step never resets the original deadline. -/
theorem deadline_fixed (s : Search) (t : Nat) (e : Hop) :
    (visit s t e).deadline = s.deadline := by
  unfold visit
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> cases e <;> try rfl
  all_goals unfold receive; dsimp only; (repeat' split) <;> rfl
/-- Every transition preserves dispatch bounds, including subsequent parent calls. -/
theorem visit_dispatchValid (s : Search) (now : Nat) (e : Hop) (h : s.DispatchValid) :
    (visit s now e).DispatchValid := by
  unfold visit
  dsimp only
  split
  · exact h
  split
  · exact ⟨by simp [Search.stop], h.2⟩
  split
  · cases e <;> exact h
  · cases e with
    | parent l => exact receive_valid { s with now } l false h
    | root l => exact receive_valid { s with now } l true h
    | failure _ => exact ⟨by simp [Search.stop], h.2⟩
    | finish _ => exact h

/-- The same bounds hold on failed clock reads. -/
theorem visitTimed_dispatchValid (s : Search) (wall : Option Nat) (e : Hop)
    (h : s.DispatchValid) : (visitTimed s wall e).DispatchValid := by
  cases wall with
  | some t => exact visit_dispatchValid s t e h
  | none =>
    simp only [visitTimed]
    split
    · exact h
    · exact ⟨by simp, h.2⟩

private theorem consumed_receive (s : Search) (l : Level) (root : Bool) (d : Dispatch)
    (old : d ∉ s.consumedDispatches) (hd : d ∈ (receive s l root).consumedDispatches) :
    s.dispatchedBudget = some d := by
  simp only [Search.consumedDispatches, receive, Search.stop] at hd
  unfold Search.consumedDispatches at old
  split at hd
  · exact False.elim (old hd)
  split at hd
  · exact False.elim (old hd)
  next he =>
    split at hd
    · exact False.elim (old hd)
    split at hd
    · exact False.elim (old hd)
    (repeat' split at hd) <;> simp only [Level.stamp, List.map_map,
      Function.comp_def, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton, old, false_or] at hd <;> simpa [hd] using he

/-- A newly consumed grant is exactly the outstanding positive, bounded grant. -/
theorem consumed_parent_requires_positive_dispatch (s : Search) (now : Nat) (e : Hop)
    (d : Dispatch) (h : s.DispatchValid) (old : d ∉ s.consumedDispatches)
    (hd : d ∈ (visit s now e).consumedDispatches) :
    s.dispatchedBudget = some d ∧ d.Valid s.deadline := by
  suffices hprev : s.dispatchedBudget = some d from ⟨hprev, h.1 d hprev⟩
  unfold visit at hd
  dsimp only at hd
  split at hd
  · exact False.elim (old hd)
  split at hd
  · exact False.elim (old hd)
  split at hd <;> cases e <;> try exact False.elim (old hd)
  all_goals exact consumed_receive { s with now } _ _ d old hd

/-- Both root and non-root rejections end the branch immediately, even for zero rows. -/
theorem unassured_hop_fails_immediately (s : Search) (l : Level) (root : Bool)
    (live : s.dispatchedBudget.isNone = false) (bad : l.auth.fullScope = false)
    (inTime : s.now ≤ l.auth.request.created + l.auth.request.granted) :
    (receive s l root).result = some (.error .unavailable) := by
  simp [receive, live, bad, Search.stop, Nat.not_lt.mpr inTime]

/-- Even a direct observation cannot expose a dispatch past either deadline. -/
theorem outbound_clocks (s : Search) (d : Dispatch) (h : outbound s = some d) :
    s.dispatchedBudget = some d ∧ s.now < s.deadline ∧ s.now ≤ d.created + d.granted := by
  unfold outbound at h
  split at h
  · contradiction
  next openCall =>
    simp [Search.parentExpired, h, remaining] at openCall
    exact ⟨h, by omega, by omega⟩

/-- An overdue parent wins over every pending hop, including waits and other failures. -/
theorem parent_timeout (s : Search) (t : Nat) (e : Hop) (d : Dispatch)
    (pending : s.result = none) (inc : s.complete = false) (forward : s.now ≤ t)
    (grant : s.dispatchedBudget = some d) (late : d.created + d.granted < t) :
    visitTimed s (some t) e = ({ s with now := t } : Search).stop .deadlineExceeded ∧
    outbound (visitTimed s (some t) e) = none := by
  simp [visitTimed, visit, pending, inc, Nat.not_lt.mpr forward, Search.parentExpired,
    grant, late, outbound, Search.stop]

/-- Failed branches never return a completed local search. -/
theorem failed_branch_status_by_cause (s : Search) (t : Nat) (timedOut : Bool)
    (pending : s.result = none) (inc : s.complete = false) (forward : s.now ≤ t) :
    (visit s t (.failure timedOut)).result =
      some (.error (if t > s.deadline ∨ s.parentExpired t ∨ timedOut then
        .deadlineExceeded else .unavailable)) := by
  by_cases ht : s.deadline < t <;> cases hp : s.parentExpired t <;>
    simp [visit, pending, inc, Nat.not_lt.mpr forward, Search.stop, ht, hp]
/-- Incomplete searches may fail or remain open, never return data or completed-scope errors. -/
theorem no_partial_return (s : Search) (t : Nat) (e : Hop)
    (pending : s.result = none) (inc : s.complete = false) :
    (visit s t e).result ∈ [none, some (.error .unavailable), some (.error .deadlineExceeded)] := by
  simp only [visit, inc, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [pending]
  split
  · simp [Search.stop]
  cases e with
  | finish _ => simp [pending]
  | failure b => cases b <;> simp [Search.stop]
  | _ => unfold receive; dsimp only; (repeat' split) <;> simp [Search.stop, pending]
/-- Every intermediate winner appears as its encoded wire value on a successful return.
Failure to represent even one winner prevents the entire reply. -/
theorem intermediate_precedence (q : Query) (now : Nat) (child : Site) (l : Level)
    (ls : List Level) (key : Uri) (e : Entry) (parent wire : List Entry) (c r : Nat)
    (clock : l.reply.getD (now, now) = (c, r))
    (up : returning q c l.site ls = some parent)
    (h : bestForKey key (inventory q l.site c l.rows ++ parent.filter (fresh c)) = some e)
    (ok : returning q now child (l :: ls) = some wire) :
    ∃ v ∈ wire, encodeHop child c r l.auth.request.granted e = some v := by
  have hm : e ∈ unique (inventory q l.site c l.rows ++ parent.filter (fresh c)) := by
    refine List.mem_filterMap.mpr ⟨key, ?_, h⟩
    exact (mem_distinctKeys _ _).mpr ((bestForKey_isSome_iff _ _).mp (by rw [h]; rfl))
  simp only [returning, clock, up] at ok
  split at ok
  · split at ok
    next hg =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (List.all_eq_true.mp hg e hm)
      cases ok
      exact ⟨v, List.mem_filterMap.mpr ⟨e, hm, hv⟩, hv⟩
    · contradiction
  · contradiction

section RegistryProofs
variable {s : Registry} {w : Writer} {q : Sync} {now origin : Nat} {xs : List Topic}
  {cap : Option Nat}

private theorem commit_rows (s : Registry) (t : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) :
    (s.commit t rows keys writes).rows = rows := by
  simp only [Registry.commit]
  split <;> rfl

/-- The whole new cache is the fetched live slice followed by the unchanged other rows.
Neither the forward nor the reverse inclusion assumes membership in the post-state. -/
theorem snapshot_complete (valid : q.pattern.valid = true) (ordered : superseded q s = false)
    (time : origin ≤ now) (shape : snapshotValid q xs = true) :
    let after := reconcile q now s (.success q xs true origin cap)
    let fetched := snapshotRows q now origin cap xs
    after.rows = fetched ++ s.rows.filter (fun r => !owned q r) ∧
    after.rows.filter (owned q) = fetched ∧
    after.rows.filter (fun r => !owned q r) = s.rows.filter (fun r => !owned q r) := by
  have hon : ∀ r ∈ snapshotRows q now origin cap xs, owned q r = true := by
    intro r hr
    obtain ⟨t, hm, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    have ht := (List.all_eq_true.mp (show xs.all (fun t =>
      t.valid && t.uri.host != "" && q.pattern.accepts t.uri) = true from
        (by simp only [snapshotValid, Bool.and_eq_true] at shape; exact shape.2))) t hm
    simp only [Bool.and_eq_true] at ht
    simp [owned, exportKey, bne_iff_ne.mp ht.1.2, ht.2]
  have good : (snapshotRows q now origin cap xs).filter (owned q) =
      snapshotRows q now origin cap xs := List.filter_eq_self.mpr hon
  have bad : (snapshotRows q now origin cap xs).filter (fun r => !owned q r) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨hm, hx⟩ := List.mem_filter.mp hr
    simp [hon r hm] at hx
  simp [reconcile, valid, ordered, Nat.not_lt.mpr time, shape, replaceScope, commit_rows,
    List.filter_append, good, bad, List.filter_filter]

/-- An assured, unsuperseded miss flushes exactly the requested slice and is logged. -/
theorem miss_scope (valid : q.pattern.valid = true) (ordered : superseded q s = false) :
    let after := reconcile q now s (.failure q .notFound true)
    after.rows = s.rows.filter (fun r => !owned q r) ∧
      after.errors = .notFound :: s.errors := by
  simp [reconcile, show (UCode.notFound != UCode.notFound) = false from rfl,
    valid, ordered, replaceScope, commit_rows]

/-- A filtered success or unassured miss never deletes cached state. -/
theorem filtered_preserves_cache (q : Sync) (s : Registry) (now origin : Nat)
    (xs : List Topic) (cap : Option Nat) :
    (reconcile q now s (.success q xs false origin cap)).rows = s.rows ∧
    (reconcile q now s (.failure q .notFound false)).rows = s.rows := by
  simp only [reconcile]
  split <;> simp [retryScope]

/-- Failures log their actual status on correlated valid queries. -/
theorem failure_logged (valid : q.pattern.valid = true) (s : Registry) (t : Nat)
    (c : UCode) (full : Bool) :
    (reconcile q t s (.failure q c full)).errors = c :: s.errors := by
  simp [reconcile, valid]
  (repeat' split) <;> rfl

/-- Revision overlap is sufficient for a stale read, independently of receipt timestamps.
The head may represent a tombstone. -/
theorem intervening_write (q : Sync) (s : Registry) (k : Uri)
    (hit : q.pattern.accepts k = true) (start : q.revision ≤ s.revisions.length) :
    superseded q { s with revisions := (q.child, k) :: s.revisions } = true := by
  have pos : s.revisions.length + 1 - q.revision =
      (s.revisions.length - q.revision) + 1 := by omega
  simp [superseded, pos, hit]

/-- Both dispositions abort on an overlapping mutation and schedule a fresh scoped read. -/
theorem abort_refetch (stale : superseded q s = true) (now origin : Nat)
    (xs : List Topic) (cap : Option Nat) :
    let ok := reconcile q now s (.success q xs true origin cap)
    let miss := reconcile q now s (.failure q .notFound true)
    ok.rows = s.rows ∧ miss.rows = s.rows ∧
      (q.child, q.pattern) ∈ ok.refetch ∧ (q.child, q.pattern) ∈ miss.refetch ∧
      ok.upward = s.upward ∧ miss.upward = s.upward := by
  simp [reconcile, show (UCode.notFound != UCode.notFound) = false from rfl, stale]
  split <;> simp [retryScope]

/-- Local row commits cannot advance the non-root advertisement history. -/
theorem commit_advertised (s : Registry) (now : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (parent : s.site.parent.isSome) :
    (s.commit now rows keys writes).advertised = s.advertised ∧
    (s.commit now rows keys writes).sent = s.sent := by
  cases hp : s.site.parent <;> simp [Registry.commit, hp] at parent ⊢

/-- All root commits, including reconciliation and authorized pushes, are local. -/
theorem root_commit (s : Registry) (now : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (root : s.site.parent = none) :
    let out := s.commit now rows keys writes
    out.rows = rows ∧ out.upward = [] ∧ (∀ k, out.advertised k = []) ∧
      (∀ k, out.sent k = none) := by
  simp [Registry.commit, root]

/-- Exact connection to the shared topic-only winner selector. -/
theorem Registry.branchWinner_eq_upwardWinner (s : Registry) (t : Nat) (k : Uri) :
    s.branchWinner t k =
      (upwardWinner s.site t k (s.rows.map s.rowEntry)).bind Entry.asRow := rfl

/-- Advertised and unchanged winners do not trigger redundant work. -/
theorem upwardChanges_suppresses_unchanged_winner (s after : Registry) (now : Nat)
    (k : Uri) (r : Row) (old : s.priorAdvertised now k = some r)
    (same : after.branchWinner now k = some r) : s.upwardChanges after now [k] = [] := by
  simp [Registry.upwardChanges, distinctKeys, Registry.change, old, same]

/-- A surviving replacement, or a first unadvertised winner, creates exactly one put. -/
theorem upwardChanges_replaces_from_survivor (s after : Registry) (now : Nat) (k : Uri)
    (r : Row) (parent : s.site.parent.isSome)
    (changed : s.priorAdvertised now k ≠ some r) (live : after.branchWinner now k = some r) :
    s.upwardChanges after now [k] = [.put r] := by
  cases hp : s.site.parent <;>
    simp [Registry.upwardChanges, hp, distinctKeys, Registry.change, live, changed] at parent ⊢
  rfl

/-- A live non-expiry loss with a possible parent copy requires explicit removal. -/
theorem upwardChanges_removes_on_last_winner (s after : Registry) (now : Nat) (k : Uri)
    (parent : s.site.parent.isSome) (loss : upwardRemovalNeeded s after now k = true) :
    s.upwardChanges after now [k] = [.remove (exportKey s.site.host k)] := by
  have miss : after.branchWinner now k = none := by
    simp [upwardRemovalNeeded] at loss
    exact loss.2
  cases hp : s.site.parent <;>
    simp [Registry.upwardChanges, hp, distinctKeys, Registry.change, miss, loss] at parent ⊢
  rfl

/-- Any failed validation or authorization rejects the whole batch with no state changes. -/
theorem validation_failure (s : Registry) (w : Writer) (now : Nat) (atomic : Bool)
    (ttl : Option UInt32) (batch : List Write) (c : UCode)
    (h : validateBatch s w (ttl == some 0) batch = some c) :
    replicate atomic w now ttl batch s = (.error c, s) := by
  simp [replicate, h]

/-- All rows of other writer slices survive unchanged, including in non-rollback mixed deletes. -/
theorem other_child (s : Registry) (w : Writer) (now : Nat) (atomic : Bool)
    (ttl : Option UInt32) (batch : List Write) (r : Row)
    (hm : r ∈ s.rows) (other : w.owns r = false) :
    r ∈ (replicate atomic w now ttl batch s).2.rows := by
  unfold replicate
  dsimp only
  split
  · exact hm
  · (repeat' split) <;> simp [commit_rows, other, hm]

/-- The delay bound is enforced by the executable path itself, with no receipt-bound premise. -/
theorem delayedPayload_no_extension (t recv stop : Nat) (bound : Option Nat)
    (r : Row) (u : Topic)
    (finite : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (sent : delayedPayload t bound recv r = some u) :
    t ≤ recv ∧ 0 < u.ttl.toNat ∧ recv + u.ttl.toNat * 1000 ≤ stop := by
  simp only [delayedPayload, finite, Option.isSome_some, Bool.true_and] at sent
  split at sent
  · cases sent
  next htime =>
    split at sent
    · cases sent
    next hbound =>
      cases bound with
      | none => simp at hbound
      | some d =>
        have hd : recv ≤ t + d := by simpa using hbound
        have hl := reexportWithDelay_bound t d stop r u finite sent
        exact ⟨by omega, hl.1, by omega⟩

end RegistryProofs

section DeliveryProofs

private def exceptKey (p : Registry) (w : Writer) (k : Uri) : List Row :=
  p.rows.filter fun r => !(w.owns r && exportKey p.site.host r.info.uri == k)

private theorem wire_update {p p' : Registry} {w : Writer} {t : Nat} {x : Write}
    {ttl : Option UInt32} (child : w.directChild = true)
    (h : replicate true w t ttl [x] p = (.ok (), p')) :
    x.key.host ≠ "" ∧
    p'.rows = (if ttl == some 0 then []
      else ((x.canonical p.site.host).info.toList.map (install w t ttl))) ++
        exceptKey p w x.key := by
  have beq_eq_decide_eq (u v : Uri) : (u == v) = decide (u = v) := by
    by_cases eq : u = v <;> simp [eq]
  cases hv : validateBatch p w (ttl == some 0) [x] with
  | some c => simp [replicate, hv] at h
  | none =>
    have host : x.key.host ≠ "" := by
      intro bad
      simp [validateBatch, Write.valid, child, bad] at hv
    have key : (x.canonical p.site.host).key = x.key := by
      simp [Write.canonical, exportKey, host]
    refine ⟨host, ?_⟩
    simp only [replicate, hv] at h
    by_cases del : (ttl == some 0) = true
    · simp only [del, Bool.true_and, ↓reduceIte, List.map_cons, List.map_nil,
        key] at h
      split at h
      · cases h
      next hm =>
        have existsKey : p.rows.any (fun r =>
            w.owns r && exportKey p.site.host r.info.uri == x.key && current t r) = true := by
          simpa [and_assoc] using hm
        cases h
        simp only [commit_rows, List.filter_cons, existsKey, ↓reduceIte, List.filter_nil]
        simp [del, exceptKey, beq_eq_decide_eq]
    · simp only [del, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      simp [commit_rows, del, key, exceptKey, beq_eq_decide_eq, List.filterMap_cons]
      cases (x.canonical p.site.host).info <;> rfl

private theorem payload_key {t recv : Nat} {bound : Option Nat} {r : Row} {u : Topic}
    (h : delayedPayload t bound recv r = some u) : u.uri = r.info.uri := by
  unfold delayedPayload at h
  split at h
  · cases h
  split at h
  · cases h
  unfold reexportWithDelay at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  simp only [exportTopic] at h
  split at h <;> (try split at h) <;> cases h <;> rfl

private theorem successful_put {p p' : Registry} {w : Writer} {t recv : Nat}
    {bound : Option Nat} {r : Row}
    (h : propagateDelayed w t bound recv p (.put r) = (.ok (), p')) :
    ∃ u, delayedPayload t bound recv r = some u ∧ u.uri = r.info.uri ∧
      p'.rows = install w recv (if u.ttl == 0 then none else some u.ttl) u ::
        exceptKey p w r.info.uri := by
  unfold propagateDelayed at h
  split at h
  · cases h
  next hchild =>
    cases ht : delayedPayload t bound recv r with
    | none => simp [ht] at h
    | some u =>
      simp only [ht] at h
      have he := wire_update (by simpa using hchild) h
      have key := payload_key ht
      have host : u.uri.host ≠ "" := he.1
      refine ⟨u, rfl, key, ?_⟩
      have nonzero : ((if u.ttl == 0 then none else some u.ttl) == some 0) = false := by
        split <;> simp_all
      simpa [nonzero, Write.put, Write.canonical, exportKey, host, ← key] using he.2

/-- Every successful finite send installs a positive lease at actual receipt, ending no
later than the source. A delivery outside the delay promise cannot satisfy the premise. -/
theorem propagateDelayed_no_extension {p p' : Registry} {w : Writer} {t recv stop : Nat}
    {bound : Option Nat} {r : Row}
    (finite : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (h : propagateDelayed w t bound recv p (.put r) = (.ok (), p')) :
    ∃ installed tail endMs, p'.rows = installed :: tail ∧ installed.child = w.id ∧
      installed.info.uri = r.info.uri ∧
      installed.invoked = recv ∧ installed.expires = some endMs ∧ recv < endMs ∧
      endMs ≤ stop := by
  obtain ⟨u, ht, key, rows⟩ := successful_put h
  obtain ⟨_, pos, le⟩ := delayedPayload_no_extension t recv stop bound r u finite ht
  have ne : u.ttl ≠ 0 := by intro zero; simp [zero] at pos
  have nonzero : u.ttl.toNat * 1000 ≠ 0 := by omega
  simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte] at rows
  refine ⟨_, _, recv + u.ttl.toNat * 1000, rows, rfl, key, rfl, ?_, by omega, le⟩
  simp [install, limit, nonzero, earlier]

private theorem untouched (p : Registry) (w : Writer) (u k : Uri) (qualified : u.host ≠ "")
    (diff : u ≠ k) :
    (exceptKey p w k).filter (fun r => w.owns r && r.info.uri == u) = slice w u p := by
  unfold exceptKey slice
  rw [List.filter_filter]
  congr 1
  funext r
  by_cases he : r.info.uri = u
  · simp [he, exportKey, qualified, diff]
  · simp [he]

/-- A successful transmission changes no unrelated qualified key of the parent slice. -/
theorem propagate_other_key {p p' : Registry} {w : Writer} {t recv : Nat}
    {bound : Option Nat} {d : Delta} {k : Uri} (qualified : k.host ≠ "") (other : k ≠ d.key)
    (h : propagateDelayed w t bound recv p d = (.ok (), p')) :
    slice w k p' = slice w k p := by
  cases d with
  | put r =>
    obtain ⟨u, _, key, rows⟩ := successful_put h
    have diff : k ≠ r.info.uri := other
    unfold slice
    rw [rows, List.filter_cons]
    simp only [install, key, beq_eq_false_iff_ne.mpr diff.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact untouched p w k _ qualified diff
  | remove u =>
    simp only [propagateDelayed] at h
    split at h
    · cases h
    next hc =>
      have rows : p'.rows = exceptKey p w u := (wire_update (by simpa using hc) h).2
      unfold slice
      rw [rows]
      exact untouched p w k u qualified other

/-- Exact correspondence includes the parent's invocation time and the narrowed expiry,
so it implies agreement after filtering either side at any subsequent time. -/
def Link.Aligned (l : Link) : Prop :=
  ∀ k : Uri, k.host ≠ "" → l.sender.advertised k = slice l.writer k l.parent

private theorem propagate_remove_error_parent {p p' : Registry} {w : Writer} {t recv : Nat}
    {bound : Option Nat} {u : Uri} {c : UCode}
    (h : propagateDelayed w t bound recv p (.remove u) = (.error c, p')) : p' = p := by
  unfold propagateDelayed at h
  cases hw : w.directChild with
  | false =>
    simp only [hw, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at h
    exact h.2.symm
  | true =>
    simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hf : (replicate true w recv (some 0) [⟨u, none⟩] p).1 = .error c := congrArg Prod.fst h
    have hs : (replicate true w recv (some 0) [⟨u, none⟩] p).2 = p' := congrArg Prod.snd h
    rw [← hs]
    unfold replicate at hf ⊢
    dsimp only at hf ⊢
    split at hf <;> simp_all only [Bool.true_or, ↓reduceIte]
    split at hf <;> simp_all

/-- Suppression and failures preserve history. Effective sends (including idempotent `.remove`
convergence on `.notFound`) update only the transmitted key. -/
theorem transmit_aligned (l : Link) (h : l.Aligned) (t recv : Nat) (bound : Option Nat)
    (u : Uri) : (l.transmit t bound recv u).Aligned := by
  unfold Link.transmit
  dsimp only
  split
  · exact h
  cases hc : l.sender.change l.sender t (exportKey l.sender.site.host u) with
  | none => exact h
  | some d =>
    cases hpr : propagateDelayed l.writer t bound recv l.parent d with
    | mk res p =>
      simp only [hpr]
      cases res with
      | ok _ =>
        intro k qual
        by_cases same : k = d.key
        · simp [applyAdvertisedDelta, same]
        · simp only [applyAdvertisedDelta, beq_eq_false_iff_ne.mpr same, Bool.false_eq_true,
            ↓reduceIte]
          exact (h k qual).trans (propagate_other_key qual same hpr).symm
      | error code =>
        cases d with
        | put r => exact h
        | remove rk =>
          cases code with
          | notFound =>
            intro k qual
            by_cases same : k = rk
            · simp [applyAdvertisedDelta, Delta.key, same]
            · simp only [applyAdvertisedDelta, Delta.key, beq_eq_false_iff_ne.mpr same,
                Bool.false_eq_true, ↓reduceIte]
              rw [propagate_remove_error_parent hpr]
              exact h k qual
          | _ => exact h

/-- The invariant survives any finite sequence of calculation times, bounds and receipt times,
including repeated keys, rejected writes, subsecond suppression, and later removals. -/
theorem timed_parent_slice (l : Link) (h : l.Aligned)
    (stream : List (Nat × Option Nat × Nat × Uri)) :
    (stream.foldl (fun a e => a.transmit e.1 e.2.1 e.2.2.1 e.2.2.2) l).Aligned := by
  induction stream generalizing l with
  | nil => exact h
  | cons e es ih => exact ih _ (transmit_aligned l h _ _ _ _)

end DeliveryProofs

namespace Controls

private def ha : Host := ⟨"a", by decide⟩
private def hb : Host := ⟨"b", by decide⟩
private def hc : Host := ⟨"c", by decide⟩
private def leaf : Site := { host := ha, parent := some hb }
private def domain : Site := { host := hb, parent := some hc }
private def central : Site := { host := hc, parent := none }
private def parent : Site := { host := hb, parent := none }
private def localSite : Site := { host := ha, parent := none }
private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def otherHost : Topic := { a with uri := { a.uri with host := "b" } }
private def denied : Topic := { a with permission := some 0 }
private def svc : Uri := { a.uri with resource := 0 }
private def remote : Uri := { svc with host := "b" }
private def method : Uri := { svc with resource := 1 }
private def localSvc : Uri := { svc with host := "" }
private def wildcard : Uri := ⟨"*", 1, 65535, 255, 65535⟩
private def findQ : Query :=
  { site := leaf, policy := fun _ => .visible, method := .find, pattern := some wildcard
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def topics : Query := { findQ with method := .topics }
private def cap := { topics with maxLevel := 3 }
#guard allowed cap (.topic { a with permission := some 3 }) && allowed cap (.topic a)
#guard allowed { cap with level := 3 } (.topic { a with permission := none })
#guard !allowed { cap with level := 4 } (.topic { a with permission := none })
#guard !allowed cap (.topic denied) && allowed { cap with level := 0 } (.topic denied)
#guard !allowed cap (.topic { a with permission := some 4 })

private def own (x : Topic) (writer := 1) (seq := 0) : Entry :=
  fromParent 0 0 0 (.topic x) .localAuth seq writer none writer
private def service (u : Uri) : Entry := fromParent 0 0 0 (.service u) .localAuth
private def recQ : Query := { topics with parentReconciliation := true }
private def hit := service svc
private def inventoryA := [hit, own a, own b, service method, hit]
private def d (child server : Host) (m : Method) (t ttl : Nat) : Dispatch :=
  ⟨child, server, m, some wildcard, t, ttl⟩
private def answer (site : Site) (rows : List Entry) (grant : Dispatch) (full : Bool) : Level :=
  ⟨site, rows, ⟨grant, full⟩, none⟩
private def finish (s : Search) (t := 0) : Option Result := (visit s t (.finish)).result
private def lookup (uri : Uri) (rows : List Entry) : Option Result :=
  finish (start { findQ with recursive := false, pattern := some uri } 0 rows)
private def queryParent (q : Query) (rows : List Entry) (full : Bool) : Search :=
  visit (start q 0 [hit]) 1 (.root (answer parent rows (d ha hb .find 0 500) full))
private def mixed (v : Visibility) (now : Nat := 1) : Option Result :=
  let query := { findQ with policy := fun u => if u == remote then v else .visible }
  finish (queryParent query [service remote] true) now

-- One deployed service, two topics, a method and a duplicate instance.
#guard lookup svc inventoryA == some (.data [.service svc])
#guard lookup wildcard inventoryA == some (.data [.service svc])
#guard lookup method inventoryA == some (.error .notFound)
#guard lookup wildcard [service method, own a, own b] == some (.error .notFound)
#guard lookup localSvc [service localSvc] == some (.data [.service localSvc])
#guard lookup svc [service localSvc, hit] == some (.data [.service svc])
#guard lookup wildcard [service wildcard] == some (.error .notFound)
#guard lookup { svc with service := 0 } [service { svc with service := 0 }] ==
  some (.data [.service { svc with service := 0 }])

-- Two different levels and every policy disposition, including whole-call failure.
#guard mixed .visible == some (.data [.service svc, .service remote])
#guard mixed .restricted == some (.data [.service svc])
#guard mixed .unavailable == some (.error .unavailable)
#guard mixed .unavailable 501 == some (.error .deadlineExceeded)
#guard finish (queryParent { findQ with policy := fun _ => .restricted }
  [service remote] true) 1 == some (.error .permissionDenied)
#guard finish (queryParent { findQ with policy := fun u =>
  if u == remote then .unavailable else .restricted } [service remote] true) 1 ==
    some (.error .unavailable)

-- Equality, first-late, lost reply, clock failure, and local checked validation.
private def wildcardType : Query :=
  { findQ with pattern := some { svc with service := 65535 }, recursive := false }
private def blocked : Query := { findQ with permitted := false }
private def call := invoke blocked 2 0 svc [1]
private def handler : UCode :=
  match (start blocked 0 [hit]).result with
  | some (.error c) => c
  | _ => .unknown
private def denialAt (t : Nat) (peer := true) : Rpc.Action :=
  match call with
  | .error _ => .poll
  | .ok slot =>
    match slot.request with
    | none => .poll
    | some request =>
      match Rpc.answer .unsupported request .record (.failure { code := handler } false) with
      | none => .poll
      | some response =>
        let packet : Rpc.ResponseCopy := ⟨1, response, .absent, some 1, some t⟩
        .response ⟨packet, ⟨request, slot.tenure, t, packet, ⟨true, true, peer, true⟩,
          .unchecked⟩⟩

#guard stub wildcardType == none && (start wildcardType 0 []).result ==
  some (.error .invalidArgument)
#guard stub { findQ with pattern := some svc } == some .invalidArgument
#guard stub { topics with pattern := some a.uri } == none
#guard stub { wildcardType with pattern := none } == some .invalidArgument
#guard stub { topics with pattern := some { a.uri with instanceId := 0 } } ==
  some .invalidArgument
#guard stub blocked == none && handler == .permissionDenied && committed call == none
#guard committed (observe call 500 (denialAt 500)) ==
  some (Rpc.Delivery.ofUCode .permissionDenied)
#guard committed (observe call 500 (denialAt 500 false)) == none
#guard committed (observe call 500 .poll) == none
#guard committed (observe call 501 (denialAt 501)) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)
#guard committed (observe (observe call 500 .poll) 501 .poll) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)
#guard committed (observe call 10 .clockFailed) == some (Rpc.Delivery.ofUCode .deadlineExceeded)
#guard committed (observe (observe call 500 (denialAt 500)) 510 .clockFailed) ==
  some (Rpc.Delivery.ofUCode .permissionDenied)

-- Both reply constructors, explicit assurance, child identity and three-level merge.
#guard (queryParent findQ [] false).result == some (.error .unavailable)
#guard (queryParent findQ [service remote] false).result == some (.error .unavailable)
#guard (visit (start findQ 0 [hit]) 1
  (.parent (answer domain [] (d ha hb .find 0 500) false))).result == some (.error .unavailable)
#guard (visit (start findQ 0 [hit]) 1
  (.parent (answer domain [hit] (d ha hb .find 0 500) false))).result ==
    some (.error .unavailable)
#guard (visit (start findQ 0 [hit]) 1 (.root (answer parent [] (d hc hb .find 0 500) true))).result
  == some (.error .unavailable)
#guard finish (queryParent findQ [service localSvc] true) 1 ==
  some (.data [.service svc, .service remote])
private def middle (rows : List Entry) : Search :=
  visit (start topics 0 rows) 10 (.parent (answer domain [own denied 5] (d ha hb .topics 0 500)
    true))
private def three (rows : List Entry) : Search :=
  visit (middle rows) 20 (.root (answer central [own a 0] (d hb hc .topics 10 490) true))
#guard finish (three []) 21 == some (.error .permissionDenied)
#guard finish (three [own a 7]) 21 == some (.data [.topic a])
#guard finish (three [own b]) 21 == some (.data [.topic b])
#guard (three []).consumedDispatches == [d ha hb .topics 0 500, d hb hc .topics 10 490]
#guard outbound (middle []) == some (d hb hc .topics 10 490)
#guard outbound (start { topics with ttl := 0xffffffff } 0 [] 1) ==
  some (d ha hb .topics 0 0xffffffff)
#guard outbound (start topics 499 [] 0) == some (d ha hb .topics 499 1)
#guard (start topics 500 [] 0).result == some (.error .deadlineExceeded)
#guard (visit (start topics 499 [] 0) 500
  (.parent (answer domain [] (d ha hb .topics 499 1) true))).result ==
    some (.error .deadlineExceeded)
#guard finish (visit (start topics 499 [own a] 0) 500
  (.root (answer parent [] (d ha hb .topics 499 1) true))) 500 == some (.data [.topic a])
#guard (visitTimed (start topics 0 []) (some 500) (.finish)).result == none
#guard (visitTimed (start topics 0 []) none (.finish)).result == some (.error .deadlineExceeded)
#guard (visit (start topics 0 [own a]) 1 (.failure false)).result == some (.error .unavailable)
#guard (visit (start topics 0 [own a]) 1 (.failure true)).result == some (.error .deadlineExceeded)

-- Finite origin, independent residence, local vs upstream renewal and scope.
private def short : Entry :=
  fromParent 0 0 0 (.topic { a with ttl := 1 }) .childReplicated 2 7 none 7
private def renewed : Entry :=
  fromParent 501 501 0 (.topic { a with ttl := 5 }) .childReplicated 3 7 none 7
private def cached : Entry := fromParent 0 0 5000 (.topic { a with ttl := 1 })
private def parentCopy : Entry := fromFreshParent 501 501 1000 (.topic { a with ttl := 5 })
private def wideQ : Query := { topics with recursive := false, ttl := 2000 }
private def localRenew (entry : Entry) : Option Result :=
  (visit (start wideQ 0 [short, own b]) 501 (.finish fun _ => some (.branch entry))).result
private def recRead : Query := { recQ with ttl := 2000 }
private def viaParent (request : Dispatch) (full : Bool) : Option Result :=
  let first := start { topics with ttl := 2000 } 0 [cached]
  let done := visit first 1 (.root (answer parent [] (d ha hb .topics 0 2000) true))
  (visit done 501 (.finish fun _ => some (.upstream ⟨request, full⟩ parentCopy))).result
private def refreshGrant := d ha hb .topics 501 1499
private def long : Entry := fromParent 0 0 0 (.topic { a with ttl := 60 }) .localAuth

#guard finish (start wideQ 0 [long]) 1 == some (.data [.topic { a with ttl := 59 }])
#guard finish (start wideQ 60000 [long]) 60000 == some (.error .notFound)
#guard finish (start wideQ 0 [{ long with metadataUntil := none }]) 1 == some (.error .notFound)
#guard finish (start wideQ 0 [{ long with metadataUntil := some 60001 }]) 1 ==
  some (.error .notFound)
#guard exportTopic 1 { a with ttl := 60 } none == none
#guard !fresh 500 (fromParent 0 400 500 (.topic { a with ttl := 60 }))
#guard !fresh 399 (fromParent 0 400 500 (.topic a))
#guard finish (start wideQ 400 [fromParent 0 400 500 (.topic { a with ttl := 60 })]) 400 ==
  some (.data [.topic { a with ttl := 59 }])
#guard finish (start wideQ 400 [fromParent 0 400 500 (.topic a)]) 400 == some (.data [.topic a])
#guard !fresh 1200 (fromParent 0 10 5000 (.topic { a with ttl := 60 }) .parentCached 0 0
  (some 1200))
#guard finish (start wideQ 0 [short, own b]) 501 == some (.error .unavailable)
#guard finish (start { wideQ with ttl := 501 } 0 [short]) 501 == some (.error .deadlineExceeded)
#guard localRenew renewed == some (.data [.topic { a with ttl := 5 }, .topic b])
#guard localRenew { renewed with branchPriority := 0, updateSeq := 1 } == some (.error .unavailable)
#guard !refreshEligible short { renewed with branchPriority := 0, updateSeq := 1 }
#guard localRenew { renewed with updateSeq := 1 } == some (.error .unavailable)
#guard localRenew { renewed with updateSeq := 2 } == some (.error .unavailable)
#guard localRenew { renewed with metadataUntil := none } == some (.error .unavailable)
#guard localRenew { renewed with item := .topic { denied with ttl := 5 } } ==
  some (.data [.topic b])
#guard localRenew { renewed with received := 502 } == some (.error .unavailable)
#guard localRenew { renewed with item := .topic b } == some (.error .unavailable)
#guard localRenew { renewed with item := .service svc } == some (.error .unavailable)
#guard localRenew { renewed with writer := 8, branchPriority := 8 } == some (.error .unavailable)
#guard localRenew { renewed with writer := 6, branchPriority := 6, updateSeq := 1 } ==
  some (.data [.topic { a with ttl := 5 }, .topic b])
#guard viaParent refreshGrant false == some (.error .unavailable)
#guard viaParent { refreshGrant with child := hc } true == some (.error .unavailable)
#guard viaParent refreshGrant true == some (.data [.topic { a with ttl := 5 }])
#guard resolveWith (fun _ => some (.upstream ⟨refreshGrant, true⟩ parentCopy)) wideQ 501
  [cached] 1499 == .error .unavailable
#guard resolveWith (fun _ => some (.upstream ⟨refreshGrant, true⟩ parentCopy)) recRead 501
  [short] 1499 == .error .unavailable
#guard resolveWith (fun _ => some (.branch parentCopy)) wideQ 501 [cached] 1499 ==
  .error .unavailable
#guard resolveWith (fun _ => some (.branch renewed)) recRead 501 [short] 1499 ==
  .data [.topic { a with ttl := 5 }]
#guard resolveWith (fun _ => none) wideQ 501 [{ hit with untilMs := some 500 }] 1499 ==
  .error .notFound
#guard resolve recRead 501 [cached, own b] 1499 == .data [.topic b]
#guard resolve recRead 501 [cached] 1499 == .error .notFound
#guard finish (start recRead 0 [cached, { short with untilMs := some 500 }]) 501 ==
  some (.error .notFound)
#guard finish (start { recRead with recursive := false } 0 [cached]) 1 == some (.error .notFound)
#guard finish (start wideQ 0 [cached]) 1 == some (.error .unavailable)
#guard finish (start recQ 0 [own denied 3 2, own a 3 1]) == some (.error .permissionDenied)
#guard finish (start recQ 0 [own a 3 1, own denied 3 2]) == some (.error .permissionDenied)
#guard finish (start recQ 0 [own a 3 1, own denied 3 1]) == some (.error .unavailable)
#guard finish (start recQ 0 [own denied 3, own a 8 20]) == some (.error .permissionDenied)
#guard finish (start recQ 0 [own a 8 20, own denied 3]) == some (.error .permissionDenied)
private def bare : Topic := { a with uri := { a.uri with host := "" } }
private def grantA : Entry := { own bare with provenance := .directGrantee }
#guard finish (start { recQ with pattern := some a.uri } 0 [grantA]) == some (.data [.topic a])
#guard finish (start { recQ with pattern := some otherHost.uri } 0 [grantA]) ==
  some (.error .notFound)
#guard finish (start { findQ with interNode := true, recursive := false } 0 [service localSvc]) ==
  some (.data [.service svc])
#guard (upwardReplicate leaf 0 [hit, grantA, cached, own otherHost]).map Entry.item ==
  [.topic a, .topic otherHost]
#guard (upwardReplicate leaf 0 [hit, own { a with id := 0 }, cached]).isEmpty
#guard (upwardWinner leaf 0 bare.uri [grantA]).map Entry.key == some a.uri
#guard (upwardWinner parent 0 bare.uri [grantA]).map Entry.key == some otherHost.uri
#guard (upwardWinner parent 0 a.uri [own a]).map Entry.key == some a.uri

-- Cover all combinations of independent wildcard fields with an actual completed query.
private def patternAt (i : Nat) : Uri :=
  ⟨if i.testBit 0 then "*" else "a", if i.testBit 1 then 65535 else 1,
    if i.testBit 2 then 65535 else 1, if i.testBit 3 then 255 else 1,
    if i.testBit 4 then 65535 else 32768⟩
#guard (List.range 32).all fun i =>
  finish (start { wideQ with pattern := some (patternAt i) } 0 [own a]) == some (.data [.topic a])
#guard !matchesItem { wideQ with pattern := some { wildcard with instanceId := 2 } } (.topic a)
#guard !matchesItem { wideQ with pattern := some { wildcard with service := 2 } } (.topic a)

-- Own-slice deletion, grant qualification, ordered replacement and root writes.
private def emptyNode : Registry := { site := leaf }
private def root : Registry := { site := parent }
private def child : Writer := ⟨7, ["a", "b"], true, false⟩
private def child2 : Writer := { child with id := 8 }
private def grantee : Writer := ⟨9, ["a"], false, true⟩
private def untrusted : Writer := { child with directChild := false }
private def push (s : Registry) (w : Writer) (t : Nat) (x : Topic) :=
  (replicate true w t none [.put x] s).2
private def remove (s : Registry) (w : Writer) (t : Nat) (k : Uri) :=
  (replicate true w t (some 0) [⟨k, none⟩] s).2
private def status (m : Mutation) : UCode :=
  match m.1 with
  | .ok _ => .ok
  | .error c => c
private def staleInfo : Write := ⟨a.uri, some { a with id := 2, ttl := 999 }⟩
private def twoChildren := push (push emptyNode child 0 a) child2 0 a
private def mixedDelete (atomic : Bool) : Mutation :=
  replicate atomic child 1 (some 0) [staleInfo, ⟨b.uri, none⟩] twoChildren
private def localGrant := push emptyNode grantee 0 bare
private def badBatch (w : Writer) (xs : List Write) (del : Bool := false) : Bool :=
  let r := replicate false w 1 (if del then some 0 else none) xs twoChildren
  status r == .invalidArgument && r.2.rows == twoChildren.rows && r.2.upward == twoChildren.upward
    && r.2.revisions == twoChildren.revisions

#guard badBatch child [] && badBatch child [] true
#guard badBatch child [.put a, .put bare] && badBatch child [⟨bare.uri, none⟩] true
#guard badBatch { child with authorities := [""] } [.put bare]
#guard badBatch child [.put a, .put a] && badBatch child [.put a, staleInfo] true
#guard badBatch child [.put a, .put denied] && badBatch child [staleInfo]
#guard badBatch child [⟨a.uri, none⟩] && badBatch child [.put b, staleInfo]
#guard badBatch child [⟨wildcard, none⟩] true && badBatch child [⟨svc, none⟩] true
#guard badBatch grantee [.put bare, .put a]
#guard status (replicate true child 1 (some 0) [staleInfo] twoChildren) == .ok
#guard status (replicate true child 1 (some 0) [staleInfo] emptyNode) == .notFound
#guard status (replicate true child 1 (some 0) [⟨a.uri, none⟩] twoChildren) == .ok
#guard status (replicate true untrusted 1 (some 0) [⟨b.uri, none⟩] twoChildren) == .permissionDenied
#guard status (mixedDelete true) == .notFound && (mixedDelete true).2.rows == twoChildren.rows
#guard status (mixedDelete false) == .notFound && (mixedDelete false).2.rows.map Row.child == [8]
#guard status (replicate true child 2 (some 0) [staleInfo] (mixedDelete false).2) == .notFound
#guard (remove twoChildren child 1 a.uri).rows.map Row.child == [8]
#guard localGrant.rows.map Row.info == [a] &&
  localGrant.rows.map Row.provenance == [.directGrantee]
#guard (remove localGrant grantee 1 bare.uri).rows.isEmpty
#guard (remove localGrant grantee 1 a.uri).rows.isEmpty
#guard ((push localGrant child 1 denied).branchWinner 1 a.uri).map Row.info == some a
#guard status (replicate true child 1000 (some 0) [staleInfo]
  (push emptyNode child 0 { a with ttl := 1 })) == .notFound

private def token := beginSync emptyNode 7 hb a.uri
private def oldOk : Refresh := .success token [a] true 1
private def oldMiss : Refresh := .failure token .notFound true
private def newer := push emptyNode child 2 denied
private def deleted := remove newer child 3 a.uri
private def conflict (s : Registry) (reply : Refresh) : Bool :=
  let result := resync true token 4 s reply
  result.rows == s.rows && result.refetch == [(7, a.uri)] && result.upward == s.upward
private def retry := reconcile token 4 newer oldMiss
private def retryToken := beginSync retry 7 hb a.uri
private def independent := push (push emptyNode child2 2 denied) child 2 b
private def firstSync := reconcile token 4 emptyNode oldOk
private def rootPush := push root child 0 a
private def rootSync := reconcile token 4 root oldOk
private def updated := push firstSync child 5 denied

#guard conflict newer oldOk && conflict newer oldMiss
#guard conflict deleted oldOk && conflict deleted oldMiss
#guard conflict (push firstSync child 2 denied) oldOk
#guard conflict (push firstSync child 2 denied) oldMiss
#guard retry.errors == [.notFound] && retryToken.revision == 1
#guard (resync false retryToken 5 { retry with next := fun _ => 999 }
  (.failure retryToken .notFound true)).rows.isEmpty
#guard (resync false retryToken 5 { retry with next := fun _ => 999 }
  (.failure retryToken .notFound true)).refetch.isEmpty
#guard (reconcile retryToken 5 retry oldMiss).rows == newer.rows
#guard (reconcile token 4 independent oldOk).rows.map Row.info == [a, b, denied]
#guard (reconcile token 4 independent oldMiss).rows == independent.rows
#guard (reconcile token 4 localGrant oldMiss).rows == localGrant.rows
#guard (reconcile token 4 independent (.success token [bare] true 2)).errors == [.invalidArgument]
#guard (reconcile token 4 independent (.success token [a, a] true 2)).rows == independent.rows
#guard (reconcile token 4 newer (.failure token .notFound false)).rows == newer.rows
#guard (reconcile token 4 newer (.success token [a] false 1)).errors == [.permissionDenied]
#guard (reconcile token 4 newer (.failure token .unavailable false)).errors == [.unavailable]
#guard (reconcile token 1001 emptyNode (.success token [{ a with ttl := 1 }] true 1)).rows == []
#guard (reconcile token 500 emptyNode (.success token [a] true 1 (some 500))).rows.map Row.expires
  == [some 501]
#guard (resync false token 1 { emptyNode with next := fun _ => 2 } oldOk).rows.isEmpty
#guard (resync true token 1 { emptyNode with next := fun _ => 2 } oldOk).next 8 == 2
#guard rootPush.rows.map Row.info == [a] && rootPush.upward.isEmpty &&
  (rootPush.advertised a.uri).isEmpty
#guard rootSync.rows.map Row.info == [a] && rootSync.upward.isEmpty &&
  (rootSync.advertised a.uri).isEmpty
#guard status (replicate true untrusted 0 none [.put a] root) == .permissionDenied
#guard firstSync.upward == firstSync.rows.map Delta.put &&
  (firstSync.advertised a.uri).isEmpty
#guard updated.upward == updated.rows.map Delta.put && updated.rows.map Row.info == [denied]
#guard newer.upward == newer.rows.map Delta.put
#guard (reconcile retryToken 3 newer (.success retryToken [denied] true 2)).upward == newer.upward
#guard deleted.upward.isEmpty && (deleted.advertised a.uri).isEmpty

-- Actual confirmed history, subsecond suppression, subsequent non-expiry loss and reset.
private def link (s : Registry) : Link := ⟨s, root, child⟩
private def first := push emptyNode child2 0 a
private def sent := (link first).transmit 0 (some 0) 0 a.uri
private def shortToken := beginSync sent.sender child.id hb a.uri
private def shortWin :=
  reconcile shortToken 501 sent.sender (.success shortToken [denied] true 1 (some 1000))
private def withheld := ({ sent with sender := shortWin } : Link).transmit 501 (some 0) 501 a.uri
private def lastLoss := remove withheld.sender child2 1002 a.uri
private def removed := ({ withheld with sender := lastLoss } : Link).transmit 1002 (some 0)
  1002 a.uri
private def failed := ({ link first with writer := untrusted } : Link).transmit 0 (some 0) 0 a.uri
private def losing := push sent.sender { child2 with id := 10 } 1 denied
private def replacementWin := remove losing child2 2 a.uri
private def seeded : Registry :=
  { first with advertised := sent.sender.advertised, sent := sent.sender.sent, upward := [] }
private def expiring := push emptyNode child2 0 { a with ttl := 1 }
private def expires := (link expiring).transmit 0 (some 0) 0 a.uri

#guard (first.advertised a.uri).isEmpty && sent.sender.upward.isEmpty &&
  sent.sender.advertised a.uri == sent.parent.rows && sent.parent.rows.map Row.info == [a]
#guard (shortWin.branchWinner 501 a.uri).map Row.info == some denied
#guard !shortWin.upward.isEmpty && shortWin.advertised a.uri == sent.parent.rows
#guard withheld.sender.advertised a.uri == sent.parent.rows &&
  withheld.parent.rows == sent.parent.rows
#guard withheld.sender.upward == shortWin.upward &&
  withheld.sender.sent a.uri == sent.sender.sent a.uri
#guard lastLoss.upward == [.remove a.uri]
#guard removed.parent.rows.isEmpty && (removed.sender.advertised a.uri).isEmpty &&
  removed.sender.upward.isEmpty && (removed.sender.sent a.uri).isNone
#guard failed.sender.upward == first.upward && (failed.sender.advertised a.uri).isEmpty
#guard losing.upward.isEmpty && replacementWin.upward == replacementWin.rows.map Delta.put
#guard (seeded.reset 1).upward == [.remove a.uri] && (first.reset 1).upward.isEmpty
#guard (expires.sender.reset 1000).upward.isEmpty
#guard !upwardRemovalNeeded expires.sender (expires.sender.reset 1000) 1000 a.uri
#guard (push sent.sender child2 1 denied).upward ==
  [.put (install child2 1 none denied)]
#guard (remove sent.sender child2 1 a.uri).upward == [.remove a.uri]
#guard let gone := remove sent.sender child2 1 a.uri
       let query := beginSync gone 8 hb a.uri
       (resync true query 2 gone (.failure query .notFound true)).upward == [.remove a.uri]

private def finite := install child2 0 (some 2) a
private def delay (bound : Option Nat) (recv : Nat) :=
  propagateDelayed child 0 bound recv root (.put finite)
#guard status (delay (some 0) 1) == .deadlineExceeded && (delay (some 0) 1).2.rows.isEmpty
#guard status (propagate child 0 root (.put finite) (recv := 1)) == .deadlineExceeded
#guard status (delay none 0) == .deadlineExceeded
#guard status (delay (some 1001) 1001) == .deadlineExceeded
#guard (delay (some 1000) 1000).2.rows.map Row.expires == [some 2000]
#guard (delay (some 400) 300).2.rows.map Row.expires == [some 1300]
#guard (delay (some 0) 0).2.rows.map Row.expires == [some 2000]
#guard status (propagateDelayed child 0 none 500 root (.put (install child2 0 none a))) == .ok
#guard status (propagateDelayed child 0 none 500 rootPush (.remove a.uri)) == .ok
#guard let r := (link (push emptyNode child2 0 { a with ttl := 2 })).transmit 0 (some 400) 300 a.uri
       (r.sender.advertised a.uri).map Row.expires == [some 1300] &&
         r.sender.advertised a.uri == r.parent.rows

private def skew := start { topics with ttl := 0xffffffff } 0 [] 1
private def skewLevel := answer domain [] (d ha hb .topics 0 0xffffffff) true
#guard outbound (visit skew 1 (.parent skewLevel)) == some (d hb hc .topics 1 0xfffffffe)
#guard (visit skew 0x100000000 (.parent skewLevel)).result == some (.error .deadlineExceeded)
#guard finish (visit (visit skew 1 (.parent skewLevel)) 2
  (.root (answer central [own a] (d hb hc .topics 1 0xfffffffe) true))) 2 ==
  some (.data [.topic a])
#guard (push emptyNode { grantee with authorities := [""] } 0 bare).rows.map Row.info == [a]

-- Local aliases cannot evade an existing restriction, even when invoked with an empty host.
#guard finish (start { wideQ with hidden := [a.uri], pattern := some bare.uri } 0 [own bare]) ==
  some (.error .permissionDenied)
#guard finish (start
  { findQ with recursive := false, pattern := some localSvc
               policy := fun k => if k == svc then .restricted else .visible }
  0 [service localSvc]) == some (.error .permissionDenied)
#guard (beginSync emptyNode 7 hb bare.uri).pattern == otherHost.uri
#guard upwardRemovalNeeded seeded (seeded.reset 1) 1 bare.uri
#guard (seeded.upwardChanges (seeded.reset 1) 1 [bare.uri]) == [.remove a.uri]
#guard (seeded.upwardChanges (seeded.reset 1) 1 [bare.uri, a.uri]) == [.remove a.uri]
#guard (({ sent with sender := sent.sender.reset 1 } : Link).transmit 1 (some 0) 1 bare.uri).parent
  |>.rows.isEmpty

end Controls

/-- Congruence of any lookup function: equal descriptors get equal classifications. -/
theorem lookup_congr (lookup : Topic → UInt32) (x y : Topic × UInt32)
    (same : x.1 = y.1) (left : lookup x.1 = x.2) (right : lookup y.1 = y.2) :
    x.2 = y.2 := left.symm.trans ((congrArg lookup same).trans right)

/-- No decoding function can realize two conflicting classifications of one descriptor. -/
theorem conflicting_classifications_impossible (t : Topic) (m n : UInt32) (ne : m ≠ n) :
    ¬ ∃ lookup : Topic → UInt32, lookup t = m ∧ lookup t = n := by
  rintro ⟨lookup, hm, hn⟩
  exact ne (hm.symm.trans hn)

/-- Deadline-clock boundary (`client.adoc:64-68`): a still-pending observation at
exactly `t = D` also checks the outstanding RPC deadline, whereas a failed required
deadline-clock read (`wall = none`) immediately expires the pending lookup with
`DeadlineExceeded`. -/
theorem discovery_exact_deadline_and_clock_failure (s : Search) (hOpen : s.result = none)
    (hInc : s.complete = false) (hLe : s.now ≤ s.deadline) :
    (visitTimed s (some s.deadline) (.finish (fun _ => none))).result =
      (if s.parentExpired s.deadline then some (.error .deadlineExceeded) else none) ∧
    (visitTimed s none (.finish (fun _ => none))).result = some (.error .deadlineExceeded) := by
  have hNotLt : ¬(s.deadline < s.now) := Nat.not_lt.mpr hLe
  have hNotGt : ¬(s.deadline > s.deadline) := Nat.lt_irrefl _
  cases hp : s.parentExpired s.deadline <;>
    simp [visitTimed, visit, hOpen, hInc, hNotLt, hNotGt, hp, Search.stop]

/-- Descriptor equality alone cannot convey a registry-specific payload classification. -/
theorem format_not_encoded :
    let a := Controls.a
    let first := (a, (1 : UInt32))
    let second := (a, (2 : UInt32))
    first.1 = second.1 ∧ first.2 ≠ second.2 ∧
      a ≠ { a with resources := [] } ∧ a ≠ { a with permission := none } := by decide

/-- On a completed admitted path only an empty winner set can produce a miss. -/
theorem not_found_iff (q : Query) (now budget : Nat) (rows : List Entry) (path : List Level)
    (hook : Entry → Option Renewal) (ok : valid q = true) (perm : q.permitted = true)
    (scope : pathValid q now (now + budget) q.site path = true) :
    resolveWith hook q now rows budget path = .error .notFound ↔
      consistent (inventory q q.site now rows) = true ∧ select q now rows path = [] := by
  cases hc : consistent (inventory q q.site now rows)
  · simp [resolveWith, ok, perm, scope, hc]
    split <;> simp
  simp only [resolveWith, ok, perm, scope, hc, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, true_and]
  cases hs : select q now rows path <;> simp only [List.isEmpty_nil, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte]
  · (repeat' split) <;> simp

/-- A parent reconciliation read is local-only even when ordinary traversal would be required. -/
theorem reconciliation_precedes_recursive (q : Query) (now : Nat) (rows : List Entry)
    (recog : isReconciliationRead q = true) :
    ascends q = false ∧ (start q now rows).complete = true ∧
    outbound (start q now rows) = none ∧ (start q now rows).dispatchedBudget = none := by
  simp [start, outbound, issue, ascends, recog]

/-- Ordinary recursion actually invokes the parent with the child identity and waits. -/
theorem ordinary_recursive_wildcard_ascends (q : Query) (now : Nat) (rows : List Entry)
    (parent : Host) (hp : q.site.parent = some parent) (yes : ascends q = true)
    (ok : valid q = true) (perm : q.permitted = true) :
    let s := start q now rows
    s.complete = false ∧ (visit s now (.finish)).result = none ∧
      outbound s = some ⟨q.site.host, parent, q.method, q.pattern, now, q.ttl.toNat⟩ := by
  have pos : q.ttl.toNat ≠ 0 := by
    have h := ok
    simp only [valid, checked, Bool.and_eq_true, bne_iff_ne] at h
    exact fun z => h.1.1 (UInt32.toNat_inj.mp (by simpa using z))
  have lt : now < now + q.ttl.toNat := by omega
  have width : min q.ttl.toNat 0xffffffff = q.ttl.toNat :=
    Nat.min_eq_left (by have := q.ttl.toNat_lt; omega)
  simp [start, outbound, visit, remaining, issue, yes, hp, ok, perm, pos, lt, width,
    Search.parentExpired,
    Nat.not_le.mpr lt, Nat.not_lt.mpr (Nat.le_add_right now q.ttl.toNat)]

/-- Recognized stage 4 contains only admitted, live branch matches. -/
theorem reconciliation_stage4_scope (q : Query) (now : Nat) (rows : List Entry) (e : Entry)
    (hr : isReconciliationRead q = true) (h : e ∈ select q now rows []) :
    e.provenance.inBranch = true ∧ fresh now e = true ∧ matchesItem q e.item = true := by
  obtain ⟨hf, hm, hb, _⟩ := admitted_props (chosen h)
  exact ⟨hb hr, hf, hm⟩

/-- Rank-four entries never reach a parent's reconciliation snapshot. -/
theorem reconciliation_snapshot_excludes_parent (q : Query) (now : Nat) (rows : List Entry)
    (e : Entry) (h : e ∈ reconciliationSnapshot q now rows) :
    e.provenance.inBranch = true :=
  (reconciliation_stage4_scope { q with method := .topics, parentReconciliation := true }
    now rows e rfl h).1

/-- Holding only a parent cache entry cannot block a removal caused by explicit loss of
the last live advertised branch winner. Mere expiry does not meet these premises. -/
theorem parent_cache_triggers_upward_removal (s after : Registry) (t : Nat) (k : Uri)
    (parent : s.site.parent.isSome) (live : (s.branchWinner t k).isSome)
    (sent : (s.priorAdvertised t k).isSome) (gone : after.branchWinner t k = none) :
    s.upwardChanges after t [k] = [.remove (exportKey s.site.host k)] := by
  apply upwardChanges_removes_on_last_winner _ _ _ _ parent
  have known : s.mayHold t k = true := by
    simp only [Registry.priorAdvertised] at sent
    split at sent
    · simp [Registry.mayHold, sent]
    · contradiction
  simp [upwardRemovalNeeded, live, known, gone]

/-- No successful snapshot, flush, or failed read implicitly acknowledges queued work. -/
theorem reconcile_advertised_local (s : Registry) (q : Sync) (t : Nat) (r : Refresh)
    (parent : s.site.parent.isSome) :
    (reconcile q t s r).advertised = s.advertised ∧ (reconcile q t s r).sent = s.sent := by
  cases r <;> simp only [reconcile] <;> (repeat' split) <;>
    first | exact ⟨rfl, rfl⟩ | exact commit_advertised s _ _ _ _ parent

/-- A push can change the winning row and pending work, never the confirmed parent state. -/
theorem replicate_advertised_local (s : Registry) (w : Writer) (atomic : Bool) (t : Nat)
    (ttl : Option UInt32) (xs : List Write) (parent : s.site.parent.isSome) :
    let out := (replicate atomic w t ttl xs s).2
    out.advertised = s.advertised ∧ out.sent = s.sent := by
  simp only [replicate]
  (repeat' split) <;> first | exact ⟨rfl, rfl⟩ | exact commit_advertised s _ _ _ _ parent

/-- A failed propagation (other than idempotent `.remove` convergence on `.notFound`),
including withholding a subsecond delta, leaves both peers intact. -/
theorem failed_transmission (l : Link) (t recv : Nat) (bound : Option Nat) (k : Uri)
    (d : Delta) (c : UCode) (p : Registry)
    (work : l.sender.change l.sender t (exportKey l.sender.site.host k) = some d)
    (fail : propagateDelayed l.writer t bound recv l.parent d = (.error c, p))
    (hNotConv : ∀ k', d = .remove k' → c ≠ .notFound) :
    l.transmit t bound recv k = l := by
  cases d with
  | put _ => simp [Link.transmit, work, fail]
  | remove rk =>
    have hne : c ≠ .notFound := hNotConv rk rfl
    cases c <;> first | exact absurd rfl hne | simp [Link.transmit, work, fail]

/-- Interleaving pushes between transmissions preserves exact parent-slice correspondence. -/
theorem push_preserves_alignment (l : Link) (h : l.Aligned) (w : Writer) (t : Nat)
    (ttl : Option UInt32) (batch : List Write) (parent : l.sender.site.parent.isSome) :
    ({ l with sender := (replicate true w t ttl batch l.sender).2 } : Link).Aligned := by
  intro k hk
  exact (congrFun (replicate_advertised_local l.sender w true t ttl batch parent).1 k).trans
    (h k hk)

/-- The corresponding interleaving result for assured reads and stale aborts. -/
theorem read_preserves_alignment (l : Link) (h : l.Aligned) (q : Sync) (t : Nat)
    (r : Refresh) (parent : l.sender.site.parent.isSome) :
    ({ l with sender := reconcile q t l.sender r } : Link).Aligned := by
  intro k hk
  exact (congrFun (reconcile_advertised_local l.sender q t r parent).1 k).trans (h k hk)

/-- Bidirectional characterization in terms of the raw input topics and their individual
absolute expiry instants. In particular, dropping a live input violates the reverse direction. -/
theorem snapshot_membership {q : Sync} {s : Registry} {now origin : Nat}
    {xs : List Topic} {cap : Option Nat} (valid : q.pattern.valid = true)
    (ordered : superseded q s = false) (time : origin ≤ now)
    (shape : snapshotValid q xs = true) (r : Row) :
    let after := reconcile q now s (.success q xs true origin cap)
    r ∈ after.rows.filter (owned q) ↔
      (∃ t ∈ xs, r = ⟨q.child, t, origin,
        earlier (cap.map (origin + ·)) (limit origin (t.ttl.toNat * 1000)), .childReplicated⟩) ∧
        current now r = true := by
  dsimp only
  rw [(snapshot_complete (cap := cap) valid ordered time shape).2.1]
  simp only [snapshotRows, List.mem_filter, List.mem_map, eq_comm (a := r)]

/-- Every atomic error, including a valid missing-key deletion, restores the entire input. -/
theorem atomic_failure (s : Registry) (w : Writer) (n : Nat)
    (ttl : Option UInt32) (batch : List Write) (code : UCode)
    (h : (replicate true w n ttl batch s).1 = .error code) :
    (replicate true w n ttl batch s).2 = s := by
  unfold replicate at *
  dsimp only at *
  split at h <;> simp_all only [Bool.true_or, ↓reduceIte]
  split at h <;> simp_all

/-- A non-destructive failure retains all rows and logs its actual status. -/
theorem failure_preserves_cache (x : Sync) (s : Registry) (n : Nat) (c : UCode) (full : Bool)
    (v : x.pattern.valid = true) (h : c ≠ .notFound ∨ full = false) :
    (reconcile x n s (.failure x c full)).rows = s.rows ∧
    (reconcile x n s (.failure x c full)).errors = c :: s.errors := by
  rcases h with h|h
  · have test : (c != .notFound) = true := by
      cases c <;> first | rfl | contradiction
    simp [reconcile, v, test]
  · simp [reconcile, v, h]

/-- An unassured success retains both rows and queued work and logs the denial. -/
theorem filtered_success_preserves_queue (x : Sync) (s : Registry) (n origin : Nat)
    (xs : List Topic) (cap : Option Nat) (v : x.pattern.valid = true) :
    let after := reconcile x n s (.success x xs false origin cap)
    after.rows = s.rows ∧ after.upward = s.upward ∧
      after.errors = .permissionDenied :: s.errors := by
  simp [reconcile, v]

/-- If all winning policies are known but hide every winner, denial is mandatory. -/
theorem all_hidden_denial (query : Query) (n budget : Nat) (es : List Entry)
    (path : List Level) (hook : Entry → Option Renewal)
    (validQ : valid query = true) (perm : query.permitted = true)
    (scope : pathValid query n (n + budget) query.site path = true)
    (nonempty : (select query n es path).isEmpty = false)
    (known : (select query n es path).all (fun e => assessable query e.item) = true)
    (hidden : ∀ e ∈ select query n es path, allowed query e.item = false) :
    resolveWith hook query n es budget path = .error .permissionDenied := by
  have noneVisible : visible query n es path = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [hidden e he]
  simp [resolveWith, validQ, perm, scope, inventory_consistent nonempty, nonempty, known,
    sources, noneVisible]

/-- Polling one child never changes another child’s schedule. -/
theorem sibling_due (x : Sync) (s : Registry) (n other : Nat) (r : Refresh)
    (changed : Bool) (ne : other ≠ x.child) :
    (resync changed x n s r).next other = s.next other := by
  unfold resync
  split
  · cases r <;> simp only [reconcile] <;> (repeat' split) <;>
      simp [retryScope, replaceScope, Registry.commit, ne] <;> split <;> simp [ne]
  · rfl

section Canonical

private theorem row_inverse (s : Registry) (r : Row) :
    ((s.rowEntry r).qualify s.site.host).asRow.map s.rowEntry =
      some ((s.rowEntry r).qualify s.site.host) := by
  have absorb (x y : Option Nat) : earlier (earlier x y) y = earlier x y := by
    cases x <;> cases y <;> simp [earlier, Nat.min_assoc]
  simp only [Registry.rowEntry, Entry.qualify, Entry.asRow, fromParent, Option.map, absorb]

/-- Converting the winner back into a row loses neither its qualified key nor its lifetime. -/
theorem branchWinner_projection (s : Registry) (now : Nat) (k : Uri) :
    (s.branchWinner now k).map s.rowEntry =
      upwardWinner s.site now k (s.rows.map s.rowEntry) := by
  unfold Registry.branchWinner upwardWinner
  cases h : bestForKey (exportKey s.site.host k)
      (upwardCandidates s.site now (s.rows.map s.rowEntry)) with
  | none => rfl
  | some e =>
    have hm := bestForKey_mem _ _ _ h
    have hr := (List.mem_filter.mp (List.mem_filter.mp hm).1).1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
    exact row_inverse s r

private theorem branch_key (s : Registry) (n : Nat) (k : Uri) (r : Row)
    (h : s.branchWinner n k = some r) : r.info.uri = exportKey s.site.host k := by
  have p := branchWinner_projection s n k
  rw [h, Option.map_some] at p
  exact bestForKey_key _ _ _ p.symm

private theorem change_key {s a : Registry} {n : Nat} {k : Uri} {d : Delta}
    (site : a.site.host = s.site.host) (h : s.change a n k = some d) :
    d.key = exportKey s.site.host k := by
  unfold Registry.change at h
  cases he : a.branchWinner n k with
  | none =>
    rw [he] at h
    dsimp only at h
    split at h <;> cases h
    rfl
  | some r =>
    rw [he] at h
    dsimp only at h
    split at h <;> cases h
    exact (branch_key a n k r he).trans (by rw [site])

private theorem change_alias (s a : Registry) (n : Nat) (u v : Uri)
    (site : a.site.host = s.site.host)
    (eq : exportKey s.site.host u = exportKey s.site.host v) :
    s.change a n u = s.change a n v := by
  simp only [Registry.change, Registry.priorAdvertised, upwardRemovalNeeded, Registry.mayHold,
    Registry.branchWinner, upwardWinner, site, eq]
  rfl

/-- Pointwise semantics for every affected key, even with duplicate keys and local aliases. -/
theorem batch_key (s a : Registry) (n : Nat) (keys : List Uri) (k : Uri) (d : Delta)
    (site : a.site.host = s.site.host) (parent : s.site.parent.isSome)
    (affected : k ∈ keys) :
    d ∈ s.upwardChanges a n keys ∧ d.key = exportKey s.site.host k ↔
      s.change a n k = some d := by
  have hp : s.site.parent.isNone = false := by cases h : s.site.parent <;> simp_all
  simp only [Registry.upwardChanges, hp, Bool.false_eq_true, ↓reduceIte,
    List.mem_eraseDups, List.mem_filterMap, mem_distinctKeys]
  constructor
  · rintro ⟨⟨u, _, h⟩, he⟩
    rw [← change_alias s a n u k site ((change_key site h).symm.trans he)]
    exact h
  · exact fun h => ⟨⟨k, affected, h⟩, change_key site h⟩

/-- No other delta can target this canonical key in the same batch. -/
theorem batch_exclusive (s a : Registry) (n : Nat) (keys : List Uri)
    (site : a.site.host = s.site.host) (x y : Delta)
    (hx : x ∈ s.upwardChanges a n keys) (hy : y ∈ s.upwardChanges a n keys)
    (same : x.key = y.key) : x = y := by
  simp only [Registry.upwardChanges] at hx hy
  split at hx <;> try contradiction
  next hp =>
    rw [ite_eq_right hp] at hy
    simp only [List.mem_eraseDups, List.mem_filterMap] at hx hy
    obtain ⟨u, _, hu⟩ := hx
    obtain ⟨v, _, hv⟩ := hy
    have eq := (change_key site hu).symm.trans (same.trans (change_key site hv))
    exact Option.some.inj (hu.symm.trans ((change_alias s a n u v site eq).trans hv))

/-- Confirmed live winners are suppressed even in a mixed batch. -/
theorem batch_unchanged (s a : Registry) (n : Nat) (keys : List Uri) (k : Uri) (r : Row)
    (site : a.site.host = s.site.host)
    (old : s.priorAdvertised n k = some r) (live : a.branchWinner n k = some r) :
    ∀ d ∈ s.upwardChanges a n keys, d.key ≠ exportKey s.site.host k := by
  intro d hd eq
  unfold Registry.upwardChanges at hd
  split at hd <;> try contradiction
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hd)
  rw [change_alias s a n u k site ((change_key site hu).symm.trans eq)] at hu
  simp [Registry.change, old, live] at hu

/-- A surviving winner gives the unique put, ruling out both removals and rival versions. -/
theorem batch_survivor (s a : Registry) (n : Nat) (keys : List Uri) (k : Uri) (r : Row)
    (site : a.site.host = s.site.host) (parent : s.site.parent.isSome) (hit : k ∈ keys)
    (old : s.priorAdvertised n k ≠ some r) (live : a.branchWinner n k = some r) :
    .put r ∈ s.upwardChanges a n keys ∧
      ∀ d ∈ s.upwardChanges a n keys, d.key = exportKey s.site.host k → d = .put r := by
  have h := (batch_key s a n keys k (.put r) site parent hit).mpr
    (by simp [Registry.change, old, live])
  exact ⟨h.1, fun d hd eq => batch_exclusive s a n keys site d _ hd h.1 (eq.trans h.2.symm)⟩

/-- The same batch law for a non-expiry loss, including an expired narrowed push lease. -/
theorem batch_loss (s a : Registry) (n : Nat) (keys : List Uri) (k : Uri)
    (site : a.site.host = s.site.host) (parent : s.site.parent.isSome) (hit : k ∈ keys)
    (loss : upwardRemovalNeeded s a n k = true) :
    .remove (exportKey s.site.host k) ∈ s.upwardChanges a n keys ∧
      ∀ d ∈ s.upwardChanges a n keys, d.key = exportKey s.site.host k →
        d = .remove (exportKey s.site.host k) := by
  have gone : a.branchWinner n k = none := by
    simp [upwardRemovalNeeded] at loss
    exact loss.2
  have h := (batch_key s a n keys k (.remove (exportKey s.site.host k)) site parent hit).mpr
    (by simp [Registry.change, loss, gone])
  exact ⟨h.1, fun d hd eq => batch_exclusive s a n keys site d _ hd h.1 eq⟩

end Canonical

section ParentEffects

private theorem except_empty (p : Registry) (w : Writer) (k : Uri) (host : k.host ≠ "") :
    (exceptKey p w k).filter (fun r => w.owns r && r.info.uri == k) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r h bad
  obtain ⟨own, key⟩ := (Bool.and_eq_true _ _).mp bad
  have hx := (List.mem_filter.mp h).2
  simp [own, beq_iff_eq.mp key, exportKey, host] at hx

/-- Every accepted put installs exactly its encoded descriptor in the authenticated slice. -/
theorem successful_put_slice {p p' : Registry} {w : Writer} {t recv : Nat}
    {bound : Option Nat} {r : Row}
    (h : propagateDelayed w t bound recv p (.put r) = (.ok (), p')) :
    ∃ u, delayedPayload t bound recv r = some u ∧ u.uri = r.info.uri ∧
      slice w r.info.uri p' =
        [install w recv (if u.ttl == 0 then none else some u.ttl) u] := by
  obtain ⟨u, hu, key, rows⟩ := successful_put h
  have host : r.info.uri.host ≠ "" := by
    unfold propagateDelayed at h
    split at h
    · cases h
    next child =>
      simp only [hu] at h
      rw [← key]
      exact (wire_update (by simpa using child) h).1
  refine ⟨u, hu, key, ?_⟩
  unfold slice
  rw [rows, List.filter_cons, except_empty p w _ host]
  simp [Writer.owns, install, key]

/-- Actual delay evidence, a valid qualified payload and authority suffice for a successful
unique write. No premise assumes success, post-state membership or alignment. -/
theorem propagate_delta_updates_parent_slice (p : Registry) (w : Writer) (t recv : Nat)
    (bound : Option Nat) (r : Row) (u : Topic)
    (child : w.directChild = true) (wire : delayedPayload t bound recv r = some u)
    (valid : u.valid = true) (host : u.uri.host ≠ "")
    (auth : w.authorities.contains u.uri.host = true) :
    ∃ p', propagateDelayed w t bound recv p (.put r) = (.ok (), p') ∧
      slice w u.uri p' = [install w recv (if u.ttl == 0 then none else some u.ttl) u] := by
  have ok : validateBatch p w false [.put u] = none := by
    have topic := ((Bool.and_eq_true _ _).mp valid).1
    simp [validateBatch, Write.put, Write.valid, child, valid, topic, exportKey, host,
      List.contains_iff_mem.mp auth]
  have pos : ((if u.ttl == 0 then none else some u.ttl) == some 0) = false := by
    split <;> simp_all
  have existsP : ∃ p', propagateDelayed w t bound recv p (.put r) = (.ok (), p') := by
    simp only [propagateDelayed, child, wire, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      replicate, pos, ok, Bool.false_and]
    exact ⟨_, rfl⟩
  obtain ⟨p', h⟩ := existsP
  obtain ⟨v, hv, key, rows⟩ := successful_put_slice h
  cases Option.some.inj (hv.symm.trans wire)
  exact ⟨p', h, by rw [key]; exact rows⟩

/-- Any successful key-only removal empties the corresponding writer slice. -/
theorem successful_remove_slice {p p' : Registry} {w : Writer} {t recv : Nat}
    {bound : Option Nat} {k : Uri}
    (h : propagateDelayed w t bound recv p (.remove k) = (.ok (), p')) :
    slice w k p' = [] := by
  unfold propagateDelayed at h
  split at h
  · cases h
  next child =>
    have hx := wire_update (by simpa using child) h
    unfold slice
    rw [show p'.rows = exceptKey p w k from hx.2]
    exact except_empty p w k hx.1

/-- A live installed key can actually be removed by an authorized adjacent writer. -/
theorem propagate_removes_live (p : Registry) (w : Writer) (t recv : Nat)
    (bound : Option Nat) (k : Uri) (child : w.directChild = true)
    (valid : k.topic = true) (host : k.host ≠ "") (auth : w.authorities.contains k.host = true)
    (live : (slice w k p).any (current recv) = true) :
    ∃ p', propagateDelayed w t bound recv p (.remove k) = (.ok (), p') ∧ slice w k p' = [] := by
  have ok : validateBatch p w true [⟨k, none⟩] = none := by
    simp [validateBatch, Write.valid, child, valid, host, exportKey, List.contains_iff_mem.mp auth]
  have found : p.rows.any (fun r =>
      w.owns r && exportKey p.site.host r.info.uri == k && current recv r) = true := by
    obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp live
    obtain ⟨hm, ho⟩ := List.mem_filter.mp hr
    obtain ⟨hw, hk⟩ := (Bool.and_eq_true _ _).mp ho
    exact List.any_eq_true.mpr ⟨r, hm, by simp [hw, beq_iff_eq.mp hk, exportKey, host, hc]⟩
  have existsP : ∃ p', propagateDelayed w t bound recv p (.remove k) = (.ok (), p') := by
    have he : (Write.canonical p.site.host ⟨k, none⟩).key = k := by
      simp [Write.canonical, exportKey, host]
    simp only [propagateDelayed, child, Bool.not_true, Bool.false_eq_true, ↓reduceIte, replicate,
      beq_self_eq_true, ok, List.map_cons, List.map_nil, he, List.all_cons, found, List.all_nil,
      Bool.true_and]
    exact ⟨_, rfl⟩
  obtain ⟨p', h⟩ := existsP
  exact ⟨p', h, successful_remove_slice h⟩

private theorem other_slices (p : Registry) (w : Writer) (n : Nat) (ttl : Option UInt32)
    (xs : List Write) :
    (replicate true w n ttl xs p).2.rows.filter (fun r => !w.owns r) =
      p.rows.filter (fun r => !w.owns r) := by
  have strip (ks : List Uri) :
      (p.rows.filter fun r => !(w.owns r && ks.contains (exportKey p.site.host r.info.uri))).filter
        (fun r => !w.owns r) = p.rows.filter (fun r => !w.owns r) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    cases w.owns r <;> simp
  have skip (us : List Topic) :
      (us.map (install w n ttl)).filter (fun r => !w.owns r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    simp [Writer.owns, install]
  simp only [replicate, Bool.true_or, ↓reduceIte]
  (repeat' split) <;> simp only [commit_rows, List.filter_append, skip, strip, List.nil_append]

private theorem propagate_siblings (w : Writer) (p : Registry) (t recv : Nat) (b : Option Nat)
    (d : Delta) :
    (propagateDelayed w t b recv p d).2.rows.filter (fun r => !w.owns r) =
      p.rows.filter (fun r => !w.owns r) := by
  unfold propagateDelayed
  (repeat' split) <;> first | rfl | exact other_slices _ _ _ _ _

/-- Other writers' complete ordered slices survive arbitrary delayed put/remove streams,
including rejected writes, repeated keys, same-ID grantees and expired rows. -/
theorem propagate_stream_preserves_other_writers (w : Writer) (p : Registry)
    (ds : List (Nat × Option Nat × Nat × Delta)) :
    (ds.foldl (fun a e => (propagateDelayed w e.1 e.2.1 e.2.2.1 a e.2.2.2).2) p).rows.filter
      (fun r => !w.owns r) = p.rows.filter (fun r => !w.owns r) := by
  induction ds generalizing p with
  | nil => rfl
  | cons e ds ih => exact (ih _).trans (propagate_siblings w p e.1 e.2.2.1 e.2.1 e.2.2.2)

end ParentEffects

section ReadIsolation

/-- Query commits have their own linearization order. A read can never introduce a push
conflict for a second outstanding token, even on overlapping wildcard and exact scopes. -/
theorem read_not_push (q next : Sync) (s : Registry) (n : Nat) (r : Refresh) :
    superseded next (reconcile q n s r) = superseded next s := by
  have eq : (reconcile q n s r).revisions = s.revisions := by
    cases r <;> simp only [reconcile] <;> (repeat' split) <;>
      simp [retryScope, replaceScope, Registry.commit] <;> split <;> rfl
  simp only [superseded, eq]

/-- After any earlier read, both an assured update and an assured miss still take effect. -/
theorem ordered_reads (q next : Sync) (s : Registry) (t n o : Nat) (r : Refresh)
    (xs : List Topic) (cap : Option Nat) (v : next.pattern.valid = true)
    (clear : superseded next s = false) (time : o ≤ n) (shape : snapshotValid next xs = true) :
    let p := reconcile q t s r
    let other := p.rows.filter (fun row => !owned next row)
    (reconcile next n p (.success next xs true o cap)).rows =
      snapshotRows next n o cap xs ++ other ∧
    (reconcile next n p (.failure next .notFound true)).rows = other := by
  have ordered := (read_not_push q next s t r).trans clear
  exact ⟨(snapshot_complete v ordered time shape).1, (miss_scope v ordered).1⟩

private theorem read_other (q : Sync) (s : Registry) (n : Nat) (r : Refresh) :
    (reconcile q n s r).rows.filter (fun row => !owned q row) =
      s.rows.filter (fun row => !owned q row) := by
  cases r with
  | failure tok code full =>
    simp only [reconcile]
    (repeat' split) <;> simp [replaceScope, commit_rows, List.filter_filter, retryScope]
  | success tok xs full o cap =>
    by_cases ok : tok = q ∧ q.pattern.valid = true ∧ full = true ∧
        superseded q s = false ∧ o ≤ n ∧ snapshotValid q xs = true
    · obtain ⟨rfl, v, rfl, clear, time, shape⟩ := ok
      exact (snapshot_complete v clear time shape).2.2
    · simp only [reconcile]
      (repeat' split) <;> first | rfl | simp_all

private theorem read_site (q : Sync) (s : Registry) (n : Nat) (r : Refresh) :
    (reconcile q n s r).site = s.site := by
  cases r <;> simp only [reconcile] <;> (repeat' split) <;>
    simp [retryScope, replaceScope, Registry.commit] <;> split <;> rfl

private theorem branch_view (q : Sync) (s : Registry) (n : Nat) (k : Uri)
    (outside : q.pattern.accepts k = false) :
    (branchRows s.site n (s.rows.map s.rowEntry)).filter (·.key == k) =
    (branchRows s.site n ((s.rows.filter fun r => !owned q r).map s.rowEntry)).filter
      (·.key == k) := by
  simp only [branchRows, List.filter_map, List.filter_filter, Function.comp_def]
  congr 2
  apply List.filter_congr
  intro r _
  by_cases ho : owned q r = true
  · simp only [owned, Bool.and_eq_true, beq_iff_eq] at ho
    by_cases host : r.info.uri.host = ""
    · have noKey : localKey (s.rowEntry r) = false := by
        change (r.info.uri.host != "" || r.provenance == .localAuth ||
          r.provenance == .directGrantee) = false
        rw [host, ho.1.1]
        rfl
      simp [noKey]
    · have ne : r.info.uri ≠ k := by
        intro eq
        have ha := ho.2
        simp [exportKey, host] at ha
        simp [eq, outside] at ha
      simp [Entry.qualify, Registry.rowEntry, fromParent, Entry.key, Item.key, exportKey, host,
        beq_eq_false_iff_ne.mpr ne]
  · simp [ho]

private theorem agree_view (rows : List Entry) (k : Uri) :
    (rows.filter fun e => consistent (rows.filter (·.key == e.key))).filter (·.key == k) =
    (rows.filter (·.key == k)).filter (fun _ => consistent (rows.filter (·.key == k))) := by
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases h : e.key = k
  · simp [h]
  · simp [beq_eq_false_iff_ne.mpr h]

/-- No response can change a winner outside the query scope at any future or past sample.
Neither qualification nor the consistency check imports evidence from another key. -/
theorem reconcile_outside_winner (q : Sync) (s : Registry) (now : Nat) (r : Refresh) (k : Uri)
    (outside : q.pattern.accepts (exportKey s.site.host k) = false) (n : Nat) :
    (reconcile q now s r).branchWinner n k = s.branchWinner n k := by
  let a := reconcile q now s r
  let u := exportKey s.site.host k
  have site : a.site = s.site := read_site q s now r
  have entry : a.rowEntry = s.rowEntry := by
    funext row
    simp only [Registry.rowEntry, site]
  have view : (branchRows a.site n (a.rows.map a.rowEntry)).filter (·.key == u) =
      (branchRows s.site n (s.rows.map s.rowEntry)).filter (·.key == u) := by
    rw [branch_view q a n u outside, branch_view q s n u outside, site, entry]
    exact congrArg (fun rows => (branchRows s.site n (rows.map s.rowEntry)).filter
      (·.key == u)) (read_other q s now r)
  have eq : (upwardCandidates a.site n (a.rows.map a.rowEntry)).filter (·.key == u) =
      (upwardCandidates s.site n (s.rows.map s.rowEntry)).filter (·.key == u) := by
    unfold upwardCandidates
    rw [agree_view, agree_view, view]
  change a.branchWinner n k = _
  unfold Registry.branchWinner upwardWinner bestForKey
  have key : exportKey a.site.host k = u := by rw [site]
  rw [key, eq]

/-- A sender-side read leaves the last confirmed push comparison unchanged at all times. -/
theorem reconcile_prior (s : Registry) (q : Sync) (t : Nat) (r : Refresh) (k : Uri)
    (parent : s.site.parent.isSome) (n : Nat) :
    (reconcile q t s r).priorAdvertised n k = s.priorAdvertised n k := by
  obtain ⟨ha, hs⟩ := reconcile_advertised_local s q t r parent
  simp only [Registry.priorAdvertised, read_site, ha, hs]

end ReadIsolation

section History

/-- A confirmed parent read aligns the installed rows, including every narrower or longer
lease, without falsely recording a successful push of a different version. -/
theorem pull_preserves_alignment (l : Link) (q : Sync) (n : Nat) (r : Refresh) :
    (l.pull q n r).Aligned ∧
    (∀ k, slice l.writer k (reconcile q n l.parent r) ≠ l.sender.advertised k →
      (l.pull q n r).sender.sent k = none) ∧
    (l.sender.site.parent.isSome → l.repairKeys n (reconcile q n l.parent r) = [] →
      (l.pull q n r).sender.upward = l.sender.upward) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro k h
    simp [Link.pull, Link.observed, h]
  · intro parent empty
    have hp : l.sender.site.parent.isNone = false := by
      cases h : l.sender.site.parent <;> simp_all
    simp [Link.pull, Link.observed, empty, Registry.commit, hp, Registry.upwardChanges,
      distinctKeys]

/-- Pushes and deletions below the sender, reads at either end and delayed transmissions
preserve correspondence over arbitrary interleavings, including rejected operations. -/
theorem interleaved_alignment (l : Link) (h : l.Aligned) (events : List Link.Event) :
    (events.foldl Link.step l).Aligned := by
  induction events generalizing l with
  | nil => exact h
  | cons e es ih =>
    apply ih
    unfold Link.step
    split
    · exact h
    next hn =>
      have parent : l.sender.site.parent.isSome := by
        cases h : l.sender.site.parent <;> simp_all
      cases e with
      | write w n ttl xs => exact push_preserves_alignment l h w n ttl xs parent
      | read q n r => exact read_preserves_alignment l h q n r parent
      | pull q n r => exact (pull_preserves_alignment l q n r).1
      | send t b n k => exact transmit_aligned l h t n b k

private theorem aligned_live (l : Link) (h : l.Aligned) (n : Nat) (k : Uri)
    (host : k.host ≠ "") (live : (slice l.writer k l.parent).any (current n) = true) :
    l.sender.mayHold n k = true := by
  simp [Registry.mayHold, exportKey, host, h k host, live]

/-- An affected key with a live parent row always queues a removal on explicit last loss,
even if the sender's last push lease has expired or the parent changed it through a read. -/
theorem live_parent_loss_queued (l : Link) (h : l.Aligned) (n : Nat) (k : Uri)
    (host : k.host ≠ "") (parent : l.sender.site.parent.isSome)
    (live : (slice l.writer k l.parent).any (current n) = true)
    (was : (l.sender.branchWinner n k).isSome) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (hit : k ∈ keys)
    (gone : ({ l.sender with rows } : Registry).branchWinner n k = none) :
    .remove k ∈ (l.sender.commit n rows keys writes).upward := by
  let a := { l.sender with rows, revisions := writes ++ l.sender.revisions }
  have miss : a.branchWinner n k = none := gone
  have loss : upwardRemovalNeeded l.sender a n k = true := by
    simp [upwardRemovalNeeded, aligned_live l h n k host live, was, miss]
  have rm := (batch_loss l.sender a n keys k rfl parent hit loss).1
  have hp : l.sender.site.parent.isNone = false := by
    cases he : l.sender.site.parent <;> simp [he] at parent ⊢
  simp only [Registry.commit, hp, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_append.mpr
  exact .inr (by simpa [exportKey, host] using rm)

/-- A queued withdrawal is effective at the paired parent while that slice remains live.
It is independent of both the earlier delay debit and the lease last recorded by a push. -/
theorem queued_removal_effective (l : Link) (h : l.Aligned) (n : Nat) (b : Option Nat)
    (k : Uri) (host : k.host ≠ "") (valid : k.topic = true)
    (peer : l.sender.site.parent = some l.parent.site.host) (child : l.writer.directChild = true)
    (auth : l.writer.authorities.contains k.host = true)
    (live : (slice l.writer k l.parent).any (current n) = true)
    (gone : l.sender.branchWinner n k = none) (queued : .remove k ∈ l.sender.upward) :
    slice l.writer k (l.transmit n b n k).parent = [] ∧
      (l.transmit n b n k).sender.sent k = none := by
  have can := aligned_live l h n k host live
  have someWork : l.sender.upward.any (·.key == k) = true :=
    List.any_eq_true.mpr ⟨.remove k, queued, by simp [Delta.key]⟩
  have key : exportKey l.sender.site.host k = k := by simp [exportKey, host]
  have retry : l.sender.change l.sender n k = some (.remove k) := by
    simp [Registry.change, key, gone, queued, can]
  obtain ⟨p, ok, empty⟩ :=
    propagate_removes_live l.parent l.writer n n b k child valid host auth live
  simp only [Link.transmit, key, peer, someWork, retry, ok]
  simp [applyAdvertisedDelta, Delta.key, empty]

/-- A confirmed delivery cannot change either history projection at another key. -/
theorem applyAdvertisedDelta_other_key (s : Registry) (w : Writer) (d : Delta) (p : Registry)
    (k : Uri) (ne : k ≠ d.key) :
    (applyAdvertisedDelta s w d p).advertised k = s.advertised k ∧
    (applyAdvertisedDelta s w d p).sent k = s.sent k := by
  simp [applyAdvertisedDelta, ne]

/-- The two history projections remain unchanged along any stream of unrelated deliveries. -/
theorem foldl_applyAdvertisedDelta_other_key (s : Registry) (w : Writer)
    (ds : List (Delta × Registry)) (k : Uri) (ne : ∀ e ∈ ds, k ≠ e.1.key) :
    let f := ds.foldl (fun a e => applyAdvertisedDelta a w e.1 e.2) s
    f.advertised k = s.advertised k ∧ f.sent k = s.sent k := by
  induction ds generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons e ds ih =>
    have first := applyAdvertisedDelta_other_key s w e.1 e.2 k (ne e List.mem_cons_self)
    have rest := ih (applyAdvertisedDelta s w e.1 e.2)
      (fun x hx => ne x (List.mem_cons_of_mem e hx))
    exact ⟨rest.1.trans first.1, rest.2.trans first.2⟩

end History

section ReturnProofs
variable {q : Query} {now budget : Nat} {rows : List Entry} {path : List Level}
  {hook : Entry → Option Renewal} {xs : List Item}

/-- The public success boundary imposes chronological order on every pair of requests. -/
theorem resolve_chronological (ok : resolveWith hook q now rows budget path = .data xs) :
    path.Pairwise (fun a b => a.auth.request.created ≤ b.auth.request.created) ∧
      (returning q now q.site path).isSome := by
  simp only [resolveWith] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · contradiction
  next hd =>
    simp [pathValid] at hd
    exact ⟨hd.1.1.2, by
      cases e : returning q now q.site path <;> simp_all⟩

/-- Neither hidden winners nor higher-ranked child duplicates can mask a parent failure. -/
theorem failed_return (ok : valid q = true) (allowedCall : q.permitted = true)
    (failed : returning q now q.site path = none) :
    resolveWith hook q now rows budget path =
      .error (if budget == 0 then .deadlineExceeded else .unavailable) := by
  simp [resolveWith, ok, allowedCall, pathValid, failed]

/-- An ancestor failure cannot disappear while traversing the return path. -/
theorem ancestor_failure (l : Level) (child : Site)
    (failed : returning q (l.reply.getD (now, now)).1 l.site path = none) :
    returning q now child (l :: path) = none := by
  simp [returning, failed]

/-- Each encoded response retains the source bound independently of cache residence. -/
theorem hop_horizon {e f : Entry} {child : Site} {c r grant stop : Nat}
    (h : encodeHop child c r grant e = some f) (bound : e.metadataUntil = some stop) :
    ∃ endMs, f.metadataUntil = some endMs ∧ endMs ≤ stop := by
  obtain ⟨item, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases item with
  | service _ => exact ⟨stop, by simp [fromFreshParent, fromParent, bound, earlier], Nat.le_refl _⟩
  | topic u =>
    simp only [fromFreshParent, fromParent, bound]
    cases limit c (u.ttl.toNat * 1000) <;> simp [earlier, Nat.min_le_left]

/-- In particular the next wire horizon is bounded by the whole seconds actually emitted
at this hop, even if its parent supplied a strictly later absolute limit. -/
theorem hop_wire_floor {e f : Entry} {child : Site} {c r grant stop : Nat} {u : Topic}
    (h : encodeHop child c r grant e = some f) (bound : e.metadataUntil = some stop)
    (item : f.item = .topic u) :
    0 < u.ttl.toNat ∧ c + u.ttl.toNat * 1000 ≤ stop ∧
      f.metadataUntil = some (c + u.ttl.toNat * 1000) := by
  obtain ⟨i, sent, rfl⟩ := Option.map_eq_some_iff.mp h
  change i = .topic u at item
  subst i
  unfold emit at sent
  cases he : e.item <;> rw [he, bound] at sent
  · cases sent
  obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp sent
  cases eq
  obtain ⟨pos, le⟩ := reexport_bound _ _ _ _ hv
  refine ⟨pos, le, ?_⟩
  have ne : u.ttl.toNat * 1000 ≠ 0 := by omega
  simp [fromFreshParent, fromParent, bound, earlier, limit, ne, Nat.min_eq_right le]

/-- Wire horizons never grow across any finite sequence of successful response encodings. -/
theorem successive_horizons (hops : List (Site × Nat × Nat × Nat)) (e f : Entry) (stop : Nat)
    (bound : e.metadataUntil = some stop)
    (h : hops.foldl (fun v d =>
      v.bind (encodeHop d.1 d.2.1 d.2.2.1 d.2.2.2)) (some e) = some f) :
    ∃ endMs, f.metadataUntil = some endMs ∧ endMs ≤ stop := by
  induction hops generalizing e stop with
  | nil =>
    cases h
    exact ⟨stop, bound, Nat.le_refl _⟩
  | cons d hops ih =>
    have failed : hops.foldl (fun v d =>
        v.bind (encodeHop d.1 d.2.1 d.2.2.1 d.2.2.2)) (none : Option Entry) = none := by
      clear ih h
      induction hops <;> simp_all
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : encodeHop d.1 d.2.1 d.2.2.1 d.2.2.2 e with
    | none => rw [he, failed] at h; contradiction
    | some mid =>
      rw [he] at h
      obtain ⟨cap, hc, le⟩ := hop_horizon he bound
      obtain ⟨endMs, hf, le'⟩ := ih mid cap hc h
      exact ⟨endMs, hf, Nat.le_trans le' le⟩

/-- The refresh hook is synchronous. Its grant, wire creation and receipt share the
completion clock. An older metadata deadline remains independent of this timestamp. -/
theorem renewal_causal (auth : Assurance) (e f : Entry)
    (h : renewalEntry q now budget (.upstream auth e) = some f) :
    auth.fullScope = true ∧ auth.request.created ≤ e.origin ∧ e.origin ≤ e.received ∧
    e.received = now ∧ now ≤ auth.request.created + auth.request.granted ∧
    f.metadataUntil = e.metadataUntil ∧
    f.untilMs = earlier e.untilMs (some (e.origin + auth.request.granted)) := by
  simp only [renewalEntry] at h
  split at h
  next hg =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨full, granted⟩, _⟩, le⟩, time⟩, nowEq⟩, _⟩ := hg
    have eq := (issue_valid granted).2.1
    cases h
    exact ⟨full, le, time, nowEq, by omega, rfl, rfl⟩
  · contradiction

/-- A finite metadata cap constrains the output even for an indefinite descriptor.
The exact selected key and any replacement are preserved. -/
theorem resolved_lifetime {t : Topic} (ok : resolveWith hook q now rows budget path = .data xs)
    (hit : .topic t ∈ xs) :
    ∃ e ∈ select q now rows path, ∃ f, e.key = t.uri ∧ f.key = t.uri ∧
      emit now f = some (.topic t) ∧
      (e = f ∨ ∃ r, hook e = some r ∧
        replacement q now budget (candidates q now rows path) e r = some f) ∧
      ∀ stop, f.metadataUntil = some stop →
        0 < t.ttl.toNat ∧ now + t.ttl.toNat * 1000 ≤ stop := by
  obtain ⟨e, he, _, f, _, _, hk, out, hr⟩ := origin ok hit
  have key : t.uri = f.key := (emit_preserves out).1
  refine ⟨e, he, f, hk.symm.trans key.symm, key.symm, out, hr, ?_⟩
  intro stop eq
  cases h : f.item <;> simp [emit, h, eq] at out
  exact reexport_bound _ _ _ _ out

end ReturnProofs

/-! ## Discovery timing and visibility

These examples check renewal, time reversal and visibility failures using a leaf
and its parent. An earlier reply cannot renew a later request. -/

namespace Audit

private def a : Host := ⟨"a", by decide⟩
private def b : Host := ⟨"b", by decide⟩
private def c : Host := ⟨"c", by decide⟩
private def leaf : Site := { host := a, parent := some b }
private def top : Site := { host := b, parent := none }
private def t : Topic := ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "T", "X", [], some 1, 0⟩
private def wild : Uri := { t.uri with host := "*" }
private def q : Query :=
  { site := leaf, policy := fun _ => .visible, method := .topics, pattern := some wild
    recursive := true, permitted := true, level := 1, ttl := 2000 }
private def grant (n : Nat) : Dispatch := ⟨a, b, .topics, some wild, n, 2000 - n⟩
private def root (es : List Entry) : Level := ⟨top, es, ⟨grant 0, true⟩, none⟩
private def timed (ttl : UInt32) := fromParent 0 0 0 (.topic {t with ttl}) .localAuth
private def peerT := {t with uri := {t.uri with host := "b"}}
private def atTop (ttl : UInt32) (perm : UInt32 := 1) :=
  fromParent 0 0 0 (.topic {peerT with ttl, permission := some perm}) .localAuth
private def cached := fromParent 0 0 2000 (.topic {t with ttl := 1})
private def done := visit (start q 0 [cached]) 1 (.root (root []))
private def earlierReply := fromFreshParent 0 501 1499 (.topic {t with ttl := 5})
private def staleHook (_ : Entry) := some (Renewal.upstream ⟨grant 501, true⟩ earlierReply)

/-- An earlier response cannot renew a later request. -/
theorem preDispatch : earlierReply.origin < (grant 501).created ∧
    (visit done 501 (.finish staleHook)).result =
      some (.error .unavailable) := by decide +kernel

private def rq := {q with site := top, level := 0, ttl := 1900}
private def learned := fromFreshParent 100 100 1900 (.topic {peerT with ttl := 1})
private def via (rows : List Entry) (r : Entry) :=
  visit (start q 100 rows 0) 100 (.root ⟨top, [r], ⟨grant 100, true⟩, none⟩)

/-- One millisecond after the first floor there is no encodable second left. -/
theorem lostFloor :
    resolve rq 100 [atTop 2] 1900 = .data [.topic {peerT with ttl := 1}] ∧
    emit 101 learned = none ∧
    (visit (via [] (atTop 2)) 101 (.finish)).result =
      some (.error .unavailable) := by decide
private def lateGrant : Dispatch := ⟨a, b, .topics, some wild, 100, 1900⟩
private def shortRoot : Level :=
  ⟨top, [atTop 1 0], ⟨lateGrant, true⟩, none⟩

/-- Even a hidden parent or a higher-ranked local duplicate cannot mask failure. -/
theorem maskedFailure :
    resolve rq 100 [atTop 1 0] 1900 = .error .unavailable ∧
    (visit (visit (start q 100 [timed 0] 0) 100 (.root shortRoot)) 100 (.finish)).result =
      some (.error .unavailable) ∧
    (via [fromParent 0 0 0 (.topic peerT) .localAuth] (atTop 1 0)).result =
      some (.error .unavailable) := by decide

private def mid : Level :=
  ⟨{host := b, parent := some c}, [], ⟨grant 10, true⟩, none⟩
private def early : Level :=
  ⟨{host := c, parent := none},
    [fromParent 0 0 0 (.topic {t with uri := {t.uri with host := "c"}}) .localAuth],
    ⟨⟨b, c, .topics, some wild, 9, 1991⟩, true⟩, none⟩

/-- The checked resolver rejects the same time reversal as the search machine. -/
theorem reversedPath :
    pathValid q 20 2000 leaf [mid, early] = false ∧
    resolve q 20 [] 1980 [mid, early] = .error .unavailable ∧
    (visit (visit (start q 10 [] 0) 10 (.parent mid)) 20 (.root early)).result =
      some (.error .unavailable) := by decide

private def db : Registry := {site := leaf}
private def central : Registry := {site := top}
private def grantee : Writer := ⟨2, ["a"], false, true⟩
private def writer : Writer := ⟨7, ["a"], true, false⟩
private def added := (replicate true grantee 0 none [.put {t with ttl := 5}] db).2
private def sent := (Link.mk added central writer).transmit 0 (some 2000) 0 t.uri
private def pull := beginSync sent.parent 7 a t.uri
private def pulled := reconcile pull 1000 sent.parent
  (.success pull [{t with ttl := 4}] true 1000)
private def loss := (replicate true grantee 3500 (some 0) [⟨t.uri, none⟩] sent.sender).2

/-- A sender need not know about a parent pull to withdraw its last live row. -/
theorem lostRemoval :
    sent.sender.advertised t.uri = slice writer t.uri sent.parent ∧
    (sent.sender.advertised t.uri).map Row.expires = [some 3000] ∧
    reconciliationResolve {q with pattern := some t.uri} 1000
      (sent.sender.rows.map sent.sender.rowEntry) 1000 = .data [.topic {t with ttl := 4}] ∧
    (slice writer t.uri pulled).map Row.expires = [some 5000] ∧
    (sent.sender.branchWinner 3500 t.uri).isSome = true ∧
    loss.rows = [] ∧ loss.upward = [.remove t.uri] ∧
    (slice writer t.uri pulled).any (current 3500) = true := by decide
private def paired := sent.pull pull 1000 (.success pull [{t with ttl := 4}] true 1000)
private def deleted := paired.step (.write grantee 3500 (some 0) [⟨t.uri, none⟩])

/-- The paired transition retains the longer lease and invalidates stale history. -/
theorem pullBreaksAlignment : paired.Aligned ∧
    (paired.sender.advertised t.uri).map Row.expires = [some 5000] ∧
    paired.sender.sent t.uri = none ∧ deleted.sender.upward = [.remove t.uri] ∧
    (deleted.transmit 3500 (some 0) 3500 t.uri).parent.rows = [] := by
  exact ⟨(pull_preserves_alignment _ _ _ _).1, by decide⟩

private def s1 := beginSync central 7 a wild
private def s2 := beginSync central 7 a t.uri
private def first := reconcile s1 1 central (.success s1 [t] true 1)
private def newer := {t with name := "New"}

/-- Neither replacement nor miss is blocked by an earlier overlapping read. -/
theorem readAsPush : superseded s2 first = false ∧
    (reconcile s2 2 first (.success s2 [newer] true 2)).rows.map Row.info = [newer] ∧
    (reconcile s2 2 first (.failure s2 .notFound true)).rows.map Row.info = [] := by decide

private def svc : Uri := {t.uri with resource := 0}
private def remote := {svc with host := "b"}
private def oldCopy := fromParent 0 0 5 (.service remote)
private def liveCopy := fromParent 1 1 5 (.service remote)
private def hit := fromParent 0 0 0 (.service svc) .localAuth
private def findQ : Query :=
  {q with method := .find, pattern := some {svc with host := "*"}, recursive := false
          policy := fun u => if u == remote then .unavailable else .visible}

/-- An expired duplicate cannot mask unavailable winning-service policy. -/
theorem expiredVeto :
    fresh 5 oldCopy = false ∧ fresh 5 liveCopy = true ∧
    resolve findQ 5 [hit,liveCopy] 1995 = .error .unavailable ∧
    (visit (start findQ 5 [hit,liveCopy,oldCopy]) 5 (.finish)).result =
      some (.error .unavailable) := by decide

private def localCall := invoke findQ 2 0 {svc with host := ""} [1]
private def configured := Rpc.drive (Rpc.beginCall 0 2 0
  {method := ⟨"a", 1, 1, 3, 1⟩, source := {svc with host := ""}, micros := 2000000,
   payload := some [1], localAuthority := "a"}) 0 0 (.submit .ok)
private def canonicalDenial : Rpc.Action :=
  match localCall with
  | .error _ => .poll
  | .ok s =>
    match s.request with
    | none => .poll
    | some r =>
      match Rpc.answer .unsupported r .record (.failure {code := .permissionDenied} false) with
      | none => .poll
      | some resp =>
        let packet : Rpc.ResponseCopy :=
          ⟨1, {resp with sink := svc}, .absent, some 1, some 5⟩
        .response ⟨packet, ⟨r, s.tenure, 5, packet, ⟨true, true, true, true⟩, .unchecked⟩⟩
private def client (authority : String) := invoke findQ 2 0 {svc with host := ""} [1] authority

/-- Configured authority agrees with the upstream slot and does not affect mismatches. -/
theorem contextMissing :
    committed (observe (client "a") 5 canonicalDenial) =
      some (Rpc.Delivery.ofUCode .permissionDenied) ∧
    committed (observe (client "b") 5 canonicalDenial) = none ∧
    committed (observe localCall 5 canonicalDenial) = none ∧
    committed (observe (.ok configured) 5 canonicalDenial) =
      some (Rpc.Delivery.ofUCode .permissionDenied) ∧
    committed (observe (observe localCall 5 canonicalDenial) 2001 .poll) =
      some (Rpc.Delivery.ofUCode .deadlineExceeded) := by decide

private def lost := observe (observe (observe localCall 1 .lose) 2 .clockFailed) 3 .observe

/-- Loss of the handle prevents observation but preserves the decision history. -/
theorem historyOnly :
    (lost.toOption.map (·.forgotten)) = some true ∧
    (lost.toOption.bind (·.observed)) = none ∧
    committed lost = some (Rpc.Delivery.ofUCode .deadlineExceeded) := by decide

/-- The initial send installs the actual narrowed lease. -/
theorem sentAligned : sent.Aligned :=
  transmit_aligned ⟨added,central,writer⟩ (by intro k _; rfl) 0 0 (some 2000) t.uri

/-- The withdrawal reaches even the separately reconciled parent. -/
theorem noRetry :
    (((Link.mk loss pulled writer).transmit 3500 (some 0) 3500 t.uri).parent.rows).any
      (current 3500) = false := by decide

private def miss := [Write.mk t.uri none]

/-- A validated missing deletion falls under general atomic rollback. -/
theorem uncoveredError :
    validateBatch db grantee true miss = none ∧
    (match (replicate true grantee 0 (some 0) miss db).1 with
     | .error .notFound => True
     | _ => False) ∧
    (replicate true grantee 0 (some 0) miss db).2 = db := by
  exact ⟨by decide, by trivial, atomic_failure _ _ _ _ _ .notFound (by rfl)⟩

/-- The parent’s floor is measured from creation rather than reception. -/
theorem delayed_response :
    let response : Level := ⟨top, [atTop 2], ⟨grant 100, true⟩, some (100, 101)⟩
    resolve q 101 [] 1899 [response] = .error .unavailable ∧
    resolve q 101 [] 1899 [{ response with reply := some (101, 100) }] =
      .error .unavailable ∧
    resolve q 101 [] 1899 [{ response with reply := some (101, 101) }] =
      .data [.topic { peerT with ttl := 1 }] := by decide

/-- A new response can carry metadata from an earlier origin. The earlier absolute cap
still bounds emission and the original stale response remains unusable. -/
theorem renewed_source_limit :
    let freshCopy := fromFreshParent 501 501 1499 (.topic { t with ttl := 5 }) 0 0 (some 3000)
    let refresh := fun _ => some (Renewal.upstream ⟨grant 501, true⟩ freshCopy)
    (visit done 501 (.finish refresh)).result =
      some (.data [.topic { t with ttl := 2 }]) := by decide +kernel

/-- A second correlated read is ordered after the first despite identical push revisions. -/
theorem read_order :
    let second := beginSync central 7 a wild 1
    let committed := reconcile second 2 first (.failure second .notFound true)
    committed.reads = [(second, 2), (s1, 1)] ∧ committed.revisions = [] ∧
      committed.rows = [] ∧ (reconcile second 2 first (.failure s1 .notFound true)).rows =
        first.rows := by decide

/-- A live metadata conflict blocks the entire response, including other visible data. -/
theorem live_conflict :
    resolve { findQ with policy := fun _ => .visible } 4 [hit, liveCopy, oldCopy] 1996 =
      .error .unavailable := by decide

end Audit

section Completeness
variable {q : Query} {n b : Nat} {es : List Entry} {path : List Level}
  {hook : Entry → Option Renewal} {xs : List Item}

private theorem fresh_context (site : Site) (e : Entry) :
    fresh n (inContext q site e) = fresh n e := by
  unfold inContext
  split
  · cases hi : e.item <;> simp [fresh, Entry.bounded, Entry.qualify, hi]
  split
  · cases hi : e.item <;> simp [fresh, Entry.bounded, hi]
  · rfl

private theorem fresh_qualified (site : Site) (e : Entry) :
    fresh n (e.qualify site.host) = fresh n e := by
  cases hi : e.item <;> simp [fresh, Entry.bounded, Entry.qualify, hi]

/-- Expired rows cannot change a policy outcome, even inserted amid conflicting versions. -/
theorem expired_irrelevant (q : Query) (n b : Nat) (before after : List Entry) (path : List Level)
    (hook : Entry → Option Renewal) (e : Entry) (old : fresh n e = false) :
    resolveWith hook q n (before ++ e :: after) b path =
      resolveWith hook q n (before ++ after) b path := by
  have eq : inventory q q.site n (before ++ e :: after) =
      inventory q q.site n (before ++ after) := by
    cases h : localKey e <;> simp [inventory, List.filter_append, h, admitted, fresh_context, old]
  simp only [resolveWith, sources, visible, select, candidates, eq]
  rfl

/-- The upward projection has the same independence from all expired copies. -/
theorem expired_upward (site : Site) (n : Nat) (before after : List Entry)
    (e : Entry) (old : fresh n e = false) :
    upwardCandidates site n (before ++ e :: after) = upwardCandidates site n (before ++ after) := by
  cases h : localKey e <;>
    simp [upwardCandidates, branchRows, List.filter_append, h, fresh_qualified, old]

/-- Every contradictory live inventory is rejected before the visibility stage. -/
theorem conflict_failure (ok : valid q = true) (perm : q.permitted = true)
    (bad : consistent (inventory q q.site n es) = false) :
    resolveWith hook q n es b path =
      .error (if b == 0 then .deadlineExceeded else .unavailable) := by
  simp [resolveWith, ok, perm, bad]

private theorem unique_empty (rows : List Entry) : unique rows = [] ↔ rows = [] := by
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have key := (key_membership rows e.key).mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp [h] at key
  · rintro rfl
    rfl

/-- A miss requires the raw eligible inventory and live parent contributions to be empty.
A contradictory nonempty inventory therefore cannot produce a miss. -/
theorem raw_miss_iff (ok : valid q = true) (perm : q.permitted = true)
    (scope : pathValid q n (n + b) q.site path = true) :
    resolveWith hook q n es b path = .error .notFound ↔
      (∀ e ∈ es, localKey e = true → (inContext q q.site e).provenance ≠ .parentFresh →
        admitted q q.site n (inContext q q.site e) = false) ∧
      (∀ e ∈ (returning q n q.site path).getD [], admitted q q.site n e = false) := by
  rw [not_found_iff _ _ _ _ _ _ ok perm scope]
  have empty : inventory q q.site n es = [] ↔
      ∀ e ∈ es, localKey e = true → (inContext q q.site e).provenance ≠ .parentFresh →
        admitted q q.site n (inContext q q.site e) = false := by
    simp [inventory, List.filter_eq_nil_iff]
    constructor
    · intro h e hm hk
      exact h _ e hm hk rfl
    · rintro h _ e hm hk rfl
      exact h e hm hk
  rw [← empty]
  simp only [select, unique_empty, candidates]
  cases hc : consistent (inventory q q.site n es)
  · have ne : inventory q q.site n es ≠ [] := by
      intro h
      simp [consistent, h] at hc
    simp [ne]
  · simp [List.filter_eq_nil_iff]

/-- Stage-two denial is independent of raw input, hook, grant, and parent status. -/
theorem denial (ok : valid q = true) (denied : q.permitted = false) :
    resolveWith hook q n es b path = .error .permissionDenied := by
  simp [resolveWith, ok, denied]

/-- An admitted root search completes at the first finish sample. -/
theorem search_completes (q : Query) (n : Nat) (es : List Entry) (hook : Entry → Option Renewal)
    (root : q.site.parent = none) (ok : valid q = true) (access : q.permitted = true) :
    (visit (start q n es) n (.finish hook)).result =
      some (resolveWith hook q n es q.ttl.toNat []) := by
  simp [visit, start, root, ok, access, remaining, Nat.not_lt.mpr (Nat.le_add_right n q.ttl.toNat)]

/-- The branch-only guarantee applies to the checked resolver itself, with any renewal hook. -/
theorem reconciliation_resolveWith_branch_only (recog : isReconciliationRead q = true)
    (ok : resolveWith hook q n es b path = .data xs) (y : Item) (hit : y ∈ xs) :
    ∃ e ∈ select q n es path, e.provenance.inBranch = true ∧
      ∃ f, f.provenance.inBranch = true ∧ allowed q f.item = true ∧ emit n f = some y ∧
        (e = f ∨ ∃ r, hook e = some r ∧
          replacement q n b (candidates q n es path) e r = some f) := by
  obtain ⟨a, ha, _, f, hf, hv, _, he, hr⟩ := origin ok hit
  exact ⟨a, ha, (admitted_props (chosen ha)).2.2.1 recog, f, (admitted_props hf).2.2.1 recog,
    hv, he, hr⟩

/-- No hook can bypass a required ascent, even at a late finish sample. -/
theorem recursive_finish_waits (q : Query) (n : Nat) (es : List Entry)
    (p : Host) (hp : q.site.parent = some p) (yes : ascends q = true)
    (ok : valid q = true) (perm : q.permitted = true) (hook : Entry → Option Renewal) :
    let s := start q n es
    (visit s n (.finish hook)).result = none ∧
    (visit s (n + q.ttl.toNat + 1) (.finish hook)).result =
      some (.error .deadlineExceeded) := by
  obtain ⟨inc, _, sent⟩ := ordinary_recursive_wildcard_ascends q n es p hp yes ok perm
  have pending : (start q n es).result = none := by
    cases h : (start q n es).result
    · rfl
    · simp [outbound, h] at sent
  have time : (start q n es).deadline = n + q.ttl.toNat := rfl
  have creation : (start q n es).now = n := rfl
  have late : ¬n + q.ttl.toNat + 1 < n := by omega
  have live : (start q n es).parentExpired n = false := by
    cases h : (start q n es).parentExpired n
    · rfl
    · simp [outbound, creation, h] at sent
  simp [visit, creation, inc, pending, time, Search.stop, late, live,
    Nat.not_lt.mpr (Nat.le_add_right n q.ttl.toNat)]

end Completeness

section Conservation

private theorem erase_nodup (ds acc : List Delta) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (fun x y => x == y) ds acc).Nodup := by
  induction ds generalizing acc with
  | nil =>
    rw [List.eraseDupsBy.loop]
    exact List.pairwise_reverse.mpr (h.imp fun ne => Ne.symm ne)
  | cons x ds ih =>
    rw [List.eraseDupsBy.loop]
    cases hx : acc.any (fun y => x == y)
    · apply ih
      refine List.nodup_cons.mpr ⟨fun mem => ?_, h⟩
      have yes : acc.any (fun y => x == y) = true :=
        List.any_eq_true.mpr ⟨x, mem, by simp⟩
      simp [hx] at yes
    · exact ih acc h

/-- One delta at most per canonical key, even with repeated aliases in the affected list. -/
theorem batch_unique (s a : Registry) (n : Nat) (keys : List Uri)
    (site : a.site.host = s.site.host) :
    ((s.upwardChanges a n keys).map Delta.key).Nodup := by
  have nodup : (s.upwardChanges a n keys).Nodup := by
    unfold Registry.upwardChanges
    split
    · exact List.nodup_nil
    · exact erase_nodup _ [] List.nodup_nil
  have injective := batch_exclusive s a n keys site
  generalize s.upwardChanges a n keys = ds at nodup injective ⊢
  induction ds with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    obtain ⟨ne, tail⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail (fun x y hx hy => injective x y
      (List.mem_cons_of_mem d hx) (List.mem_cons_of_mem d hy))⟩
    intro mem
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    exact ne ((injective x d (List.mem_cons_of_mem _ hx) List.mem_cons_self eq) ▸ hx)

/-- Invalidated, missing and subsecond delay promises all withhold finite data. -/
theorem propagate_delay_rejected (p : Registry) (w : Writer) (t d recv stop : Nat) (r : Row)
    (child : w.directChild = true)
    (finite : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop) :
    propagateDelayed w t none recv p (.put r) = (.error .deadlineExceeded, p) ∧
    (stop < t + d + 1000 ∨ t + d < recv → propagateDelayed w t (some d) recv p (.put r) =
      (.error .deadlineExceeded, p)) := by
  constructor
  · simp [propagateDelayed, child, delayedPayload, finite]
  · rintro (short | late)
    · have no := reexportWithDelay_subsecond_suppressed t d stop r finite short
      simp [propagateDelayed, child, delayedPayload, no]
    · simp [propagateDelayed, child, delayedPayload, finite, Nat.not_le.mpr late]

/-- Both hop constructors preserve the pending inventory on unassured failure, even overdue. -/
theorem unassured_visit (s : Search) (l : Level) (n : Nat)
    (pending : s.result = none) (inc : s.complete = false) (forward : s.now ≤ n)
    (request : s.dispatchedBudget = some l.auth.request) (bad : l.auth.fullScope = false) :
    let code := if s.deadline < n ∨ l.auth.request.created + l.auth.request.granted < n then
      UCode.deadlineExceeded else .unavailable
    (visit s n (.parent l)) = ({ s with now := n } : Search).stop code ∧
    (visit s n (.root l)) = ({ s with now := n } : Search).stop code := by
  by_cases late : s.deadline < n <;>
    by_cases expired : l.auth.request.created + l.auth.request.granted < n <;>
      simp [visit, pending, inc, Nat.not_lt.mpr forward, late, receive, request, bad,
        Search.parentExpired, expired]

private theorem growth_receive (s : Search) (l : Level) (root : Bool)
    (grew : (receive s l root).consumedDispatches.length > s.consumedDispatches.length ∨
      (s.complete = false ∧ (receive s l root).complete = true)) :
    ∃ d, s.dispatchedBudget = some d ∧ 0 < d.granted := by
  unfold receive at grew
  split at grew
  · simp [Search.stop, Search.consumedDispatches] at grew
  split at grew
  · simp [Search.stop, Search.consumedDispatches] at grew
  next eq =>
    split at grew
    · simp [Search.stop, Search.consumedDispatches] at grew
    split at grew
    · simp [Search.stop, Search.consumedDispatches] at grew
    next hv =>
      refine ⟨l.auth.request, by simpa using eq, ?_⟩
      simp at hv
      omega

/-- List growth or new completion alone proves consumption of an outstanding positive grant.
This includes a repeated dispatch and requires no valid-state or fresh-membership assumption. -/
theorem consumption_positive (s : Search) (n : Nat) (e : Hop)
    (grew : (visit s n e).consumedDispatches.length > s.consumedDispatches.length ∨
      (s.complete = false ∧ (visit s n e).complete = true)) :
    ∃ d, s.dispatchedBudget = some d ∧ 0 < d.granted := by
  simp only [visit] at grew
  split at grew
  · simp at grew
  split at grew
  · simp [Search.stop, Search.consumedDispatches] at grew
  split at grew
  · cases e <;> simp [Search.consumedDispatches] at grew
  · cases e with
    | parent l => exact growth_receive { s with now := n } l false grew
    | root l => exact growth_receive { s with now := n } l true grew
    | failure _ | finish _ => simp [Search.stop, Search.consumedDispatches] at grew

end Conservation

/-- Encoding reclassifies every returned winner and applies the receiving node’s priority. -/
theorem markFreshHop_always_parentFresh (site : Site) (c r g : Nat) (e f : Entry)
    (ok : encodeHop site c r g e = some f) :
    f.provenance = .parentFresh ∧ f.branchPriority = site.priority f.writer ∧
    f.origin = c ∧ f.received = r ∧ f.key = e.key := by
  obtain ⟨i, emitted, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl, rfl, rfl, rfl, (emit_preserves emitted).1⟩


section Withdrawal

/-- A live explicit loss records durable work as well as a coalescible queue entry. -/
theorem loss_recorded (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (k : Uri) (hit : k ∈ keys) (parent : s.site.parent.isSome)
    (lost : upwardRemovalNeeded s { s with rows } n k = true) :
    let out := s.commit n rows keys writes
    let u := exportKey s.site.host k
    .remove u ∈ out.upward ∧ u ∈ out.withdrawals := by
  let a := { s with rows, revisions := writes ++ s.revisions }
  have rm := (batch_loss s a n keys k rfl parent hit lost).1
  have hp : s.site.parent.isNone = false := by cases h : s.site.parent <;> simp_all
  simp only [Registry.commit, hp, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups,
    List.mem_append]
  exact ⟨Or.inr rm, Or.inl (Or.inl (Or.inl (List.mem_filterMap.mpr ⟨_, rm, rfl⟩)))⟩

/-- Even an in-flight first pull can cross a deletion before any push was acknowledged.
An already expired source has no live winner and leaves the marker unchanged. -/
theorem loss_clock (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (k : Uri) (parent : s.site.parent.isSome) :
    (s.commit n rows keys writes).lossAt k =
      if (keys.map (exportKey s.site.host)).contains k && (s.branchWinner n k).isSome &&
          (({ s with rows } : Registry).branchWinner n k).isNone then some n else s.lossAt k := by
  have hp : s.site.parent.isNone = false := by cases h : s.site.parent <;> simp_all
  simp only [Registry.commit, hp, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Only a successful push invalidates older reads by changing the parent's push revision.
An empty pull can discharge active work but preserves the sender's loss clock. -/
theorem pull_loss_clock (l : Link) (q : Sync) (n : Nat) (r : Refresh) (d : Delta) :
    (l.pull q n r).sender.lossAt = l.sender.lossAt ∧
    (applyAdvertisedDelta l.sender l.writer d l.parent).lossAt d.key = none := by
  simp [Link.pull, Link.observed, applyAdvertisedDelta]

/-- Neither a new winner, its expiry, nor a change to another key acknowledges a loss. -/
theorem commit_preserves_withdrawal (s : Registry) (n : Nat) (rows : List Row)
    (keys : List Uri) (writes : List (Nat × Uri)) (k : Uri)
    (parent : s.site.parent.isSome) (due : k ∈ s.withdrawals) :
    k ∈ (s.commit n rows keys writes).withdrawals := by
  have hp : s.site.parent.isNone = false := by cases h : s.site.parent <;> simp_all
  simp [Registry.commit, hp, due]

/-- Confirmed work discharges just the transmitted key, for both put and removal. -/
theorem confirmed_discharge (s : Registry) (w : Writer) (d : Delta) (p : Registry) (k : Uri) :
    k ∈ (applyAdvertisedDelta s w d p).withdrawals ↔ k ∈ s.withdrawals ∧ k ≠ d.key := by
  simp [applyAdvertisedDelta]

/-- A pull retains active work on nonempty slices and recovers pre-loss snapshots. -/
theorem pull_withdrawal (l : Link) (q : Sync) (n : Nat) (r : Refresh) (k : Uri) :
    k ∈ (l.pull q n r).sender.withdrawals ↔
      (k ∈ l.sender.withdrawals ∧ slice l.writer k (l.pull q n r).parent ≠ []) ∨
        k ∈ l.sender.restored l.writer n (l.pull q n r).parent := by
  simp [Link.pull, Link.observed, List.mem_eraseDups]

/-- A release witness is either a paired read showing absence, a successful send of this key,
or idempotent `.remove` convergence when the parent already reports `.notFound`. A mere attempt,
another key's delivery and any local commit are insufficient. -/
def Link.Confirmation (l : Link) (k : Uri) : Link.Event → Prop
  | .write .. | .read .. => False
  | .pull q n r => slice l.writer k (l.pull q n r).parent = []
  | .send t b recv u =>
    ∃ d p, d.key = k ∧
      l.sender.change l.sender t (exportKey l.sender.site.host u) = some d ∧
      (propagateDelayed l.writer t b recv l.parent d = (.ok (), p) ∨
        (d = .remove k ∧ propagateDelayed l.writer t b recv l.parent d = (.error .notFound, p))) ∧
      l.transmit t b recv u =
        { l with parent := p, sender := applyAdvertisedDelta l.sender l.writer d p }

/-- All sender changes preserve explicit withdrawals up to confirmation, including rejected
or suppressed replacement puts and repeated sends after a queued put ages out. -/
theorem withdrawal_step (l : Link) (k : Uri) (e : Link.Event)
    (due : k ∈ l.sender.withdrawals) :
    k ∈ (l.step e).sender.withdrawals ∨ l.Confirmation k e := by
  unfold Link.step
  split
  · exact Or.inl due
  next hp =>
    have parent : l.sender.site.parent.isSome := by
      cases h : l.sender.site.parent <;> simp_all
    cases e with
    | write w n ttl xs =>
      left
      simp only [replicate]
      (repeat' split) <;>
        first | exact due | exact commit_preserves_withdrawal _ _ _ _ _ k parent due
    | read q n r =>
      left
      cases r <;> simp only [reconcile] <;> (repeat' split) <;>
        first | exact due | exact commit_preserves_withdrawal _ _ _ _ _ k parent due
    | pull q n r =>
      by_cases empty : slice l.writer k (l.pull q n r).parent = []
      · exact Or.inr empty
      · exact Or.inl ((pull_withdrawal l q n r k).mpr (.inl ⟨due, empty⟩))
    | send t b recv u =>
      dsimp only
      cases hskip : (l.sender.site.parent != some l.parent.site.host ||
          !((l.sender.upward.any (·.key == exportKey l.sender.site.host u) ||
            l.sender.withdrawals.contains (exportKey l.sender.site.host u)) ||
            ((l.sender.sent (exportKey l.sender.site.host u)).any
              (fun r => r.invoked ≤ t && !current t r) ||
            (l.sender.advertised (exportKey l.sender.site.host u)).any
              (fun r => r.invoked ≤ t && !current t r)))) with
      | true =>
        left
        have heq : l.transmit t b recv u = l := by simp only [Link.transmit, hskip, ↓reduceIte]
        simpa [heq] using due
      | false =>
        cases hd : l.sender.change l.sender t (exportKey l.sender.site.host u) with
        | none =>
          left
          have heq : (l.transmit t b recv u).sender.withdrawals = l.sender.withdrawals := by
            simp only [Link.transmit, hskip, Bool.false_eq_true, ↓reduceIte, hd]
          simpa [heq] using due
        | some d =>
          cases hpr : propagateDelayed l.writer t b recv l.parent d with
          | mk res p =>
            cases res with
            | ok _ =>
              have heq : l.transmit t b recv u =
                  { l with parent := p, sender := applyAdvertisedDelta l.sender l.writer d p } := by
                simp only [Link.transmit, hskip, Bool.false_eq_true, ↓reduceIte, hd, hpr]
              by_cases same : k = d.key
              · exact Or.inr ⟨d, p, same.symm, hd, Or.inl hpr, heq⟩
              · left
                rw [heq]
                exact (confirmed_discharge _ _ _ _ _).mpr ⟨due, same⟩
            | error code =>
              cases d with
              | put _ =>
                left
                have heq : l.transmit t b recv u = l := by
                  simp only [Link.transmit, hskip, Bool.false_eq_true, ↓reduceIte, hd, hpr]
                simpa [heq] using due
              | remove rk =>
                cases code with
                | notFound =>
                  have heq : l.transmit t b recv u =
                      { l with
                        parent := p
                        sender := applyAdvertisedDelta l.sender l.writer (.remove rk) p } := by
                    simp only [Link.transmit, hskip, Bool.false_eq_true, ↓reduceIte, hd, hpr]
                  by_cases same : k = rk
                  · subst same
                    exact Or.inr ⟨.remove k, p, rfl, hd, Or.inr ⟨rfl, hpr⟩, heq⟩
                  · left
                    rw [heq]
                    exact (confirmed_discharge _ _ _ _ _).mpr ⟨due, same⟩
                | _ =>
                  left
                  have heq : l.transmit t b recv u = l := by
                    simp only [Link.transmit, hskip, Bool.false_eq_true, ↓reduceIte, hd, hpr]
                  simpa [heq] using due

/-- If a pending withdrawal disappears during any interleaving, exhibit a confirming event
at its actual pre-state. No assumption about eventual delivery or fair scheduling is needed. -/
theorem withdrawal_history (l : Link) (k : Uri) (events : List Link.Event)
    (due : k ∈ l.sender.withdrawals)
    (gone : k ∉ (events.foldl Link.step l).sender.withdrawals) :
    ∃ pre e post, events = pre ++ e :: post ∧
      k ∈ (pre.foldl Link.step l).sender.withdrawals ∧
      (pre.foldl Link.step l).Confirmation k e := by
  induction events generalizing l with
  | nil => exact False.elim (gone due)
  | cons e es ih =>
    rcases withdrawal_step l k e due with pending | done
    · obtain ⟨pre, f, post, eq, old, confirm⟩ := ih (l.step e) pending gone
      exact ⟨e :: pre, f, post, by rw [eq]; rfl, old, confirm⟩
    · exact ⟨[], e, es, rfl, due, done⟩

/-- If the replacement expires, the next authorized retry removes the actual parent row.
No hypothesis about the shape or continued presence of the coalesced queue entry is used. -/
theorem withdrawal_retry (l : Link) (n recv : Nat) (b : Option Nat) (k : Uri)
    (host : k.host ≠ "") (valid : k.topic = true)
    (peer : l.sender.site.parent = some l.parent.site.host) (child : l.writer.directChild = true)
    (auth : l.writer.authorities.contains k.host = true)
    (live : (slice l.writer k l.parent).any (current recv) = true)
    (gone : l.sender.branchWinner n k = none) (due : k ∈ l.sender.withdrawals) :
    let out := l.transmit n b recv k
    slice l.writer k out.parent = [] ∧ k ∉ out.sender.withdrawals ∧
      out.sender.sent k = none := by
  have key : exportKey l.sender.site.host k = k := by simp [exportKey, host]
  have retry : l.sender.change l.sender n k = some (.remove k) := by
    simp [Registry.change, key, gone, due]
  obtain ⟨p, ok, empty⟩ :=
    propagate_removes_live l.parent l.writer n recv b k child valid host auth live
  simp [Link.transmit, key, peer, due, retry, ok, applyAdvertisedDelta, Delta.key, empty]

/-- A restored key has a live pre-loss source or a pre-retirement copy that can outlast
every remaining branch source. A later snapshot or a sibling slice cannot trigger it. -/
theorem restored_iff (s : Registry) (w : Writer) (n : Nat) (p : Registry) (k : Uri) :
    k ∈ s.restored w n p ↔ ∃ row ∈ slice w k p, current n row = true ∧
      ((∃ loss, s.lossAt k = some loss ∧ row.invoked ≤ loss) ∨
        (∃ cut, s.retiredAt k = some cut ∧ row.invoked ≤ cut) ∧ s.outlastsBranch n row) := by
  simp only [Registry.restored, List.mem_map, List.mem_filter, Bool.and_eq_true, slice,
    Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨row, ⟨mem, ⟨⟨own, live⟩, lost⟩⟩, rfl⟩
    exact ⟨row, ⟨mem, own, rfl⟩, live, lost⟩
  · rintro ⟨row, ⟨mem, own, rfl⟩, live, lost⟩
    exact ⟨row, ⟨mem, ⟨own, live⟩, lost⟩, rfl⟩

/-- After any earlier flush and queue drain, a restoring read alone suffices for the
next authorized send to remove the live obsolete slice once no winner remains. -/
theorem restored_retry (l : Link) (q : Sync) (t : Nat) (r : Refresh) (row : Row)
    (loss n recv : Nat) (b : Option Nat) (k : Uri)
    (host : k.host ≠ "") (valid : k.topic = true)
    (peer : l.sender.site.parent = some l.parent.site.host) (child : l.writer.directChild = true)
    (auth : l.writer.authorities.contains k.host = true)
    (lost : l.sender.lossAt k = some loss) (old : row.invoked ≤ loss)
    (restored : row ∈ slice l.writer k (l.pull q t r).parent)
    (live : current t row = true) (still : current recv row = true)
    (gone : l.sender.branchWinner n k = none) :
    let paired := l.pull q t r
    let out := paired.transmit n b recv k
    k ∈ paired.sender.withdrawals ∧ slice l.writer k out.parent = [] ∧
      k ∉ out.sender.withdrawals ∧ out.sender.sent k = none := by
  have due := (pull_withdrawal l q t r k).mpr (.inr
    ((restored_iff _ _ _ _ _).mpr ⟨row, restored, live, Or.inl ⟨loss, lost, old⟩⟩))
  exact ⟨due, withdrawal_retry (l.pull q t r) n recv b k host valid
    (by simp only [Link.pull, Link.observed, read_site, peer]) child auth
    (List.any_eq_true.mpr ⟨row, restored, still⟩) gone due⟩

/-- If there is no earlier explicit loss, the absence of a live winner on both sides
of a commit cannot start a withdrawal for that key, even with a live parent copy. -/
theorem expiry_only_no_removal (s a : Registry) (n : Nat) (k : Uri)
    (before : s.branchWinner n k = none) (after : a.branchWinner n k = none)
    (clear : exportKey s.site.host k ∉ s.withdrawals)
    (noQueue : .remove (exportKey s.site.host k) ∉ s.upward) :
    s.change a n k = none := by
  simp [Registry.change, upwardRemovalNeeded, before, after, clear, noQueue]

end Withdrawal

section WireLifetime

/-- The complete wire answer is determined at creation. Arrival is inclusive at both
deadlines. Expiry of an encoded entry cannot turn a valid answer into a failed branch. -/
theorem returning_complete (q : Query) (now : Nat) (child : Site) (l : Level)
    (ls : List Level) (parent : List Entry) (c r : Nat)
    (clock : l.reply.getD (now, now) = (c, r))
    (up : returning q c l.site ls = some parent)
    (full : l.auth.fullScope = true) (start : l.auth.request.created ≤ c)
    (order : c ≤ r) (endTime : r ≤ now)
    (rpc : r ≤ l.auth.request.created + l.auth.request.granted)
    (agree : consistent (inventory q l.site c l.rows) = true) :
    let winners := unique (inventory q l.site c l.rows ++ parent.filter (fresh c))
    let encode := encodeHop child c r l.auth.request.granted
    returning q now child (l :: ls) =
      if winners.all (fun e => (encode e).isSome) then some (winners.filterMap encode)
      else none := by
  have transport : r ≤ c + l.auth.request.granted := by omega
  simp [returning, clock, up, full, start, order, endTime, rpc, transport, agree]

/-- A stale transport, a noncausal reply or missing assurance still fails even on a miss. -/
theorem returning_rejected (q : Query) (now : Nat) (child : Site) (l : Level)
    (ls : List Level) (c r : Nat) (clock : l.reply.getD (now, now) = (c, r))
    (bad : l.auth.fullScope = false ∨ c < l.auth.request.created ∨ r < c ∨ now < r ∨
      l.auth.request.created + l.auth.request.granted < r ∨ c + l.auth.request.granted < r) :
    returning q now child (l :: ls) = none := by
  simp only [returning, clock]
  split
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases bad with h' | h' | h' | h' | h' | h'
    · simp [h'] at h
    all_goals omega
  · rfl

/-- Neither the intermediate merge nor the final child inventory can use an expired copy. -/
theorem expired_wire_excluded (q : Query) (n : Nat) (rows parent : List Entry)
    (path : List Level) (e : Entry) (expired : fresh n e = false) :
    e ∉ parent.filter (fresh n) ∧ e ∉ candidates q n rows path := by
  refine ⟨by simp [expired], ?_⟩
  by_cases ok : consistent (inventory q q.site n rows) = true <;>
    simp [candidates, ok] <;> simp [inventory, admitted, expired]

end WireLifetime

section RetryBarrier

/-- Every abort advances just its own scope, even for repeated aborts of one request. -/
theorem retry_generation (s : Registry) (q : Sync) (code : UCode) (i : Nat) (k : Uri) :
    (retryScope q s code).aborts i k =
      if (i, k) = (q.child, q.pattern) then s.aborts i k + 1 else s.aborts i k := by
  simp [retryScope]

private theorem retry_keeps (s : Registry) (q : Sync) (code : UCode) (scope : Nat × Uri)
    (old : scope ∈ s.refetch) : scope ∈ (retryScope q s code).refetch := by
  by_cases h : scope = (q.child, q.pattern)
  · simp [retryScope, h]
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr old)

/-- Discharging any pending retry requires that exact scope, a request begun in the current
abort generation and a committed read. This also covers unrelated or invalid completions. -/
theorem only_current_fetch (s : Registry) (q : Sync) (n : Nat) (r : Refresh)
    (scope : Nat × Uri) (due : scope ∈ s.refetch)
    (cleared : scope ∉ (reconcile q n s r).refetch) :
    scope = (q.child, q.pattern) ∧ q.generation = s.aborts q.child q.pattern ∧
      (reconcile q n s r).reads = (q, n) :: s.reads := by
  have needed : scope ∉ (replaceScope q n s []).refetch →
      scope = (q.child, q.pattern) ∧ q.generation = s.aborts q.child q.pattern := by
    intro h
    simp only [replaceScope] at h
    split at h
    next he =>
      refine ⟨?_, beq_iff_eq.mp he⟩
      apply Decidable.byContradiction
      intro ne
      exact h (List.mem_filter.mpr ⟨due, bne_iff_ne.mpr ne⟩)
    · exact False.elim (h due)
  revert cleared
  cases r <;> simp only [reconcile] <;> (repeat' split) <;> intro cleared <;>
    first
    | exact False.elim (cleared due)
    | exact False.elim (cleared (retry_keeps s q _ scope due))
    | exact ⟨(needed cleared).1, (needed cleared).2, rfl⟩

/-- A valid concurrent read may replace or flush the cache without spending a later retry. -/
theorem pre_abort_read_keeps_retry (s : Registry) (q : Sync) (n : Nat) (r : Refresh)
    (due : (q.child, q.pattern) ∈ s.refetch)
    (earlier : q.generation < s.aborts q.child q.pattern) :
    (q.child, q.pattern) ∈ (reconcile q n s r).refetch := by
  apply Decidable.byContradiction
  intro cleared
  exact (Nat.ne_of_lt earlier) (only_current_fetch s q n r _ due cleared).2.1

/-- A fresh token captures the latest abort barrier along with the independent push revision. -/
theorem begin_generation (s : Registry) (i : Nat) (host : Host) (k : Uri) (id : Nat) :
    let q := beginSync s i host k id
    q.generation = s.aborts q.child q.pattern ∧ q.revision = s.revisions.length :=
  ⟨rfl, rfl⟩

/-- An assured current success or miss spends a retry even when periodic polling is not due. -/
theorem post_abort_resync (s : Registry) (q : Sync) (n o : Nat) (xs : List Topic)
    (cap : Option Nat) (due : (q.child, q.pattern) ∈ s.refetch)
    (gen : q.generation = s.aborts q.child q.pattern) (v : q.pattern.valid = true)
    (clear : superseded q s = false) (time : o ≤ n) (shape : snapshotValid q xs = true) :
    (q.child, q.pattern) ∉ (resync false q n s (.success q xs true o cap)).refetch ∧
    (q.child, q.pattern) ∉ (resync false q n s (.failure q .notFound true)).refetch := by
  simp only [superseded] at clear
  simp [resync, due, reconcile, v, superseded, clear, Nat.not_lt.mpr time, shape, replaceScope,
    gen, show (UCode.notFound != UCode.notFound) = false from rfl]

/-- Starting a request and then aborting another read of the same scope leaves that
request behind the barrier. No choice of request ID or independent push revision helps. -/
theorem abort_barrier (s : Registry) (q : Sync) (n : Nat) (code : UCode)
    (inFlight : Sync) (r : Refresh) (same : inFlight.child = q.child)
    (scope : inFlight.pattern = q.pattern)
    (begun : inFlight.generation ≤ s.aborts q.child q.pattern) :
    (q.child, q.pattern) ∈ (reconcile inFlight n (retryScope q s code) r).refetch := by
  have due : (inFlight.child, inFlight.pattern) ∈ (retryScope q s code).refetch := by
    simp [retryScope, same, scope]
  have earlier : inFlight.generation <
      (retryScope q s code).aborts inFlight.child inFlight.pattern := by
    rw [same, scope, retry_generation, ite_eq_left rfl]
    exact Nat.lt_succ_of_le begun
  simpa only [same, scope] using pre_abort_read_keeps_retry _ _ n r due earlier

end RetryBarrier

section Queue

private theorem export_idem (h : Host) (k : Uri) :
    exportKey h (exportKey h k) = exportKey h k := by
  by_cases bare : k.host = "" <;> simp [exportKey, bare, h.property.2.1]

private theorem batch_affected (s a : Registry) (n : Nat) (keys : List Uri)
    (site : a.site.host = s.site.host) (d : Delta) (h : d ∈ s.upwardChanges a n keys) :
    d.key ∈ keys.map (exportKey s.site.host) := by
  unfold Registry.upwardChanges at h
  split at h <;> try contradiction
  obtain ⟨k, hk, hd⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp h)
  exact List.mem_map.mpr ⟨k, (mem_distinctKeys _ _).mp hk, (change_key site hd).symm⟩

/-- The retained part and the new batch are disjoint under the same qualification.
This applies both to raw keys and to canonical equivalence classes. -/
private theorem commit_projection (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (f : Uri → Uri)
    (fixed : ∀ k, f (exportKey s.site.host k) = exportKey s.site.host k)
    (normalize : ∀ k, exportKey s.site.host (f k) = exportKey s.site.host k)
    (h : (s.upward.map (f ∘ Delta.key)).Nodup) :
    ((s.commit n rows keys writes).upward.map (f ∘ Delta.key)).Nodup := by
  let a := { s with rows, revisions := writes ++ s.revisions }
  let batch := s.upwardChanges a n keys
  have mem : ∀ d ∈ batch, d.key ∈ keys.map (exportKey s.site.host) :=
    batch_affected s a n keys rfl
  have canonical : batch.map (f ∘ Delta.key) = batch.map Delta.key := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (mem d hd)
    simp only [Function.comp_apply, ← hk, fixed]
  simp only [Registry.commit]
  split
  · exact List.nodup_nil
  rw [List.map_append, canonical, List.nodup_append]
  refine ⟨h.sublist (List.Sublist.map _ List.filter_sublist), batch_unique s a n keys rfl, ?_⟩
  intro u hu v hv same
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp (mem e he)
  have key := congrArg (exportKey s.site.host) same
  simp only [Function.comp_apply, normalize, ← eq, export_idem] at key
  have excluded := (List.mem_filter.mp hd).2
  have hit : exportKey s.site.host k ∈ keys.map (exportKey s.site.host) :=
    List.mem_map.mpr ⟨k, hk, rfl⟩
  simp [key, hit] at excluded

/-- Full queue uniqueness is preserved for arbitrary affected lists including mixed aliases. -/
theorem commit_unique (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (h : (s.upward.map Delta.key).Nodup) :
    ((s.commit n rows keys writes).upward.map Delta.key).Nodup :=
  commit_projection s n rows keys writes id (fun _ => rfl) (fun _ => rfl) h

/-- Even if old queue entries use bare names, no canonical key is duplicated. -/
theorem commit_canonical_unique (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri))
    (h : (s.upward.map (exportKey s.site.host ∘ Delta.key)).Nodup) :
    ((s.commit n rows keys writes).upward.map (exportKey s.site.host ∘ Delta.key)).Nodup :=
  commit_projection s n rows keys writes _ (export_idem _) (export_idem _) h

end Queue

section PullRepairs

/-- A key may occur only before the read (flush), only afterwards (insertion), or in both
versions. An unrelated writer's changes alone cannot schedule anything on this link. -/
theorem repair_keys_iff (l : Link) (aligned : l.Aligned) (p : Registry) (n : Nat)
    (k : Uri) (host : k.host ≠ "") :
    k ∈ l.repairKeys n p ↔ slice l.writer k p ≠ slice l.writer k l.parent ∧
      (l.sender.branchWinner n k).isSome := by
  simp only [Link.repairKeys, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    aligned k host]
  refine ⟨fun h => ⟨h.2.1.2, h.2.2⟩, fun h => ⟨?_, ⟨host, h.1⟩, h.2⟩⟩
  apply Decidable.byContradiction
  intro absent
  have empty (a : Registry) (sub : ∀ r ∈ a.rows, r ∈ l.parent.rows ++ p.rows) :
      slice l.writer k a = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row mem yes
    exact absent (List.mem_map.mpr ⟨row, sub row mem,
      beq_iff_eq.mp ((Bool.and_eq_true _ _).mp yes).2⟩)
  exact h.1 ((empty p (fun _ hr => List.mem_append_right _ hr)).trans
    (empty l.parent (fun _ hr => List.mem_append_left _ hr)).symm)

/-- Rebuilding the live part of the queue cannot duplicate a canonical key, even for
a wildcard replacement that mentions the same topic in both versions. -/
theorem pull_canonical_unique (l : Link) (q : Sync) (n : Nat) (r : Refresh)
    (unique : (l.sender.upward.map (exportKey l.sender.site.host ∘ Delta.key)).Nodup) :
    let s := (l.pull q n r).sender
    (s.upward.map (exportKey s.site.host ∘ Delta.key)).Nodup := by
  let p := reconcile q n l.parent r
  let s := l.observed n p
  exact commit_canonical_unique s n s.rows (l.repairKeys n p) [] unique

/-- Paired observations of changed slices turn a live branch winner into real work, even
when the previous queue was empty. Earlier puts and removals at that key are replaced. -/
theorem pull_queues_winner (l : Link) (aligned : l.Aligned) (q : Sync) (n : Nat)
    (r : Refresh) (k : Uri) (winner : Row) (host : k.host ≠ "")
    (parent : l.sender.site.parent.isSome)
    (changed : slice l.writer k (l.pull q n r).parent ≠ slice l.writer k l.parent)
    (live : l.sender.branchWinner n k = some winner) :
    let s := (l.pull q n r).sender
    s.sent k = none ∧ .put winner ∈ s.upward ∧
      ∀ d ∈ s.upward, exportKey s.site.host d.key = k → d = .put winner := by
  let p := reconcile q n l.parent r
  let s := l.observed n p
  let keys := l.repairKeys n p
  have hit : k ∈ keys := (repair_keys_iff l aligned p n k host).mpr
    ⟨changed, by simp [live]⟩
  have key : exportKey s.site.host k = k := by simp [exportKey, host]
  have sent : s.sent k = none := (pull_preserves_alignment l q n r).2.1 k
    (by rw [aligned k host]; exact changed)
  have prior : s.priorAdvertised n k ≠ some winner := by
    simp [Registry.priorAdvertised, key, sent]
  obtain ⟨put, only⟩ := batch_survivor s s n keys k winner rfl parent hit prior live
  have hp : s.site.parent.isNone = false := by
    have has : s.site.parent.isSome := parent
    cases h : s.site.parent <;> simp_all
  change s.sent k = none ∧ .put winner ∈ (s.commit n s.rows keys []).upward ∧
    ∀ d ∈ (s.commit n s.rows keys []).upward, exportKey s.site.host d.key = k → d = .put winner
  simp only [Registry.commit, hp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.mem_append]
  refine ⟨sent, Or.inr put, ?_⟩
  rintro d (kept | new) same
  · have mem := (List.mem_filter.mp kept).2
    have present : k ∈ keys.map (exportKey s.site.host) := List.mem_map.mpr ⟨k, hit, key⟩
    simp [same, present] at mem
  · obtain ⟨u, _, eq⟩ := List.mem_map.mp (batch_affected s s n keys rfl d new)
    apply only d new
    rw [key, ← same, ← eq, export_idem]

/-- The next eligible send reselects the winner, which can differ after expiry. No
success, prior pending work or installed row is assumed. The receiver gets exactly the
authorized delayed payload, and only then is that key's work acknowledged. -/
theorem pull_winner_retry (l : Link) (aligned : l.Aligned) (q : Sync) (t : Nat)
    (r : Refresh) (k : Uri) (host : k.host ≠ "") (n recv : Nat) (b : Option Nat)
    (now later : Row) (u : Topic) (peer : l.sender.site.parent = some l.parent.site.host)
    (child : l.writer.directChild = true) (auth : l.writer.authorities.contains k.host = true)
    (changed : slice l.writer k (l.pull q t r).parent ≠ slice l.writer k l.parent)
    (live : l.sender.branchWinner t k = some now)
    (selected : l.sender.branchWinner n k = some later)
    (wire : delayedPayload n b recv later = some u) (valid : u.valid = true) :
    let paired := l.pull q t r
    let out := paired.transmit n b recv k
    .put now ∈ paired.sender.upward ∧ out.Aligned ∧
      slice l.writer k out.parent =
        [install l.writer recv (if u.ttl == 0 then none else some u.ttl) u] ∧
      out.sender.sent k = some later ∧ k ∉ out.sender.upward.map Delta.key ∧
      k ∉ out.sender.withdrawals := by
  let a := l.pull q t r
  obtain ⟨sent, put, _⟩ := pull_queues_winner l aligned q t r k now host
    (by simp [peer]) changed live
  have key : exportKey l.sender.site.host k = k := by simp [exportKey, host]
  have before := (branch_key _ _ _ _ live).trans key
  have after := (branch_key _ _ _ _ selected).trans key
  have target := (payload_key wire).trans after
  have pending : a.sender.upward.any (·.key == k) = true :=
    List.any_eq_true.mpr ⟨.put now, put, by simp [Delta.key, before]⟩
  have canon : exportKey a.sender.site.host k = k := key
  have dest : a.sender.site.parent = some a.parent.site.host := by
    simp only [a, Link.pull, Link.observed, read_site, peer]
  have currentWin : a.sender.branchWinner n k = some later := selected
  have noPrior : a.sender.sent k = none := sent
  have work : a.sender.change a.sender n k = some (.put later) := by
    simp [Registry.change, currentWin, Registry.priorAdvertised, canon, noPrior]
  obtain ⟨p, ok, installed⟩ := propagate_delta_updates_parent_slice a.parent l.writer n recv
    b later u child wire valid (by rwa [target]) (by rwa [target])
  rw [target] at installed
  refine ⟨put, transmit_aligned a (pull_preserves_alignment l q t r).1 n recv b k, ?_⟩
  have sentOk : propagateDelayed a.writer n b recv a.parent (.put later) = (.ok (), p) := ok
  have effective : a.transmit n b recv k =
      { a with parent := p, sender := applyAdvertisedDelta a.sender a.writer (.put later) p } := by
    simp [Link.transmit, dest, canon, pending, work, sentOk]
  change slice l.writer k (a.transmit n b recv k).parent = _ ∧ _
  rw [effective]
  simp [installed, applyAdvertisedDelta, Delta.key, after]

/-- Work for any unchanged qualified slice survives the coalescing of other keys. -/
theorem pull_unchanged_key (l : Link) (aligned : l.Aligned) (q : Sync) (n : Nat)
    (r : Refresh) (d : Delta) (parent : l.sender.site.parent.isSome)
    (same : let k := exportKey l.sender.site.host d.key
            slice l.writer k (l.pull q n r).parent = slice l.writer k l.parent) :
    d ∈ (l.pull q n r).sender.upward ↔ d ∈ l.sender.upward := by
  let p := reconcile q n l.parent r
  let s := l.observed n p
  let keys := l.repairKeys n p
  have excluded : exportKey s.site.host d.key ∉ keys.map (exportKey s.site.host) := by
    intro hit
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp hit
    have qual := ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp (List.mem_filter.mp mem).2).1).1
    have host := bne_iff_ne.mp qual
    have fixed : exportKey s.site.host u = u := by simp [exportKey, host]
    have bad := ((repair_keys_iff l aligned p n u host).mp mem).1
    rw [← fixed, eq] at bad
    exact bad same
  have hp : s.site.parent.isNone = false := by
    have has : s.site.parent.isSome := parent
    cases h : s.site.parent <;> simp_all
  change d ∈ (s.commit n s.rows keys []).upward ↔ d ∈ s.upward
  have noNew : d ∉ s.upwardChanges s n keys := by
    intro new
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp (batch_affected s s n keys rfl d new)
    exact excluded (List.mem_map.mpr ⟨u, hu, by rw [← eq, export_idem]⟩)
  simp only [Registry.commit, hp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.mem_append, List.mem_filter]
  exact ⟨fun h => (h.resolve_right noNew).1, fun mem => Or.inl ⟨mem, by simp [excluded]⟩⟩

/-- A second clock records explicit edits even when a surviving writer takes over. -/
theorem retirement_clock (s : Registry) (n : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) (k : Uri) (parent : s.site.parent.isSome) :
    (s.commit n rows keys writes).retiredAt k =
      if k ∈ keys.map (exportKey s.site.host) ∧ s.retired n rows k then some n
      else s.retiredAt k := by
  have hp : s.site.parent.isNone = false := by cases h : s.site.parent <;> simp_all
  simp [Registry.commit, hp]

/-- With no dropped live row there is no retirement, even if older rows were purged. -/
theorem no_retirement_on_expiry (s : Registry) (n : Nat) (rows : List Row)
    (k : Uri) (keep : ∀ row ∈ s.rows, current n row → row ∈ rows) :
    s.retired n rows k = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨row, mem, hit⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true] at hit
  have kept := keep row mem hit.1.1.2
  simp [kept] at hit

/-- A delayed copy can outlive a short replacement. Even if the replacement cannot
be sent, the next authorized retry after its expiry removes the obsolete copy. -/
theorem outlasting_retry (l : Link) (q : Sync) (t : Nat) (r : Refresh) (row : Row)
    (cut n recv : Nat) (b : Option Nat) (k : Uri)
    (host : k.host ≠ "") (valid : k.topic = true)
    (peer : l.sender.site.parent = some l.parent.site.host) (child : l.writer.directChild = true)
    (auth : l.writer.authorities.contains k.host = true)
    (retired : l.sender.retiredAt k = some cut) (old : row.invoked ≤ cut)
    (restored : row ∈ slice l.writer k (l.pull q t r).parent)
    (long : l.sender.outlastsBranch t row) (still : current recv row)
    (gone : l.sender.branchWinner n k = none) :
    let paired := l.pull q t r
    let out := paired.transmit n b recv k
    k ∈ paired.sender.withdrawals ∧ slice l.writer k out.parent = [] ∧
      k ∉ out.sender.withdrawals ∧ out.sender.sent k = none := by
  have live : current t row := ((Bool.and_eq_true _ _).mp long).1
  have due := (pull_withdrawal l q t r k).mpr (.inr
    ((restored_iff _ _ _ _ _).mpr ⟨row, restored, live, Or.inr ⟨⟨cut, retired, old⟩, long⟩⟩))
  exact ⟨due, withdrawal_retry (l.pull q t r) n recv b k host valid
    (by simp only [Link.pull, Link.observed, read_site, peer]) child auth
    (List.any_eq_true.mpr ⟨row, restored, still⟩) gone due⟩

end PullRepairs

namespace Audit

private def base : Link := ⟨db, central, writer⟩
private def permanent := (base.step (.write grantee 0 none [.put t])).step
  (.send 0 (some 0) 0 t.uri)
private def erased := permanent.step (.write grantee 1 (some 0) miss)
private def short := { t with ttl := 1, name := "B" }
private def fleeting := erased.step (.write grantee 2 none [.put short])
private def blocked := fleeting.step (.send 3 (some 0) 3 t.uri)
private def retried := blocked.step (.send 1002 (some 0) 1002 t.uri)

/-- The old permanent row is withdrawn even though a suppressed replacement took its
queue position. A later retry leaves the now-empty slice alone. -/
theorem withdrawal_recovered :
    erased.sender.upward = [.remove t.uri] ∧
    blocked.sender.upward = [.put (install grantee 2 none short)] ∧
    blocked.sender.withdrawals = [t.uri] ∧ blocked.parent.rows.map Row.info = [t] ∧
    blocked.sender.branchWinner 1002 t.uri = none ∧
    retried.sender.withdrawals = [] ∧ retried.sender.upward = [] ∧
    retried.parent.rows = [] ∧
    (retried.transmit 90000 (some 0) 90000 t.uri).parent.rows = [] := by decide +kernel

private def refused := ({ fleeting with writer := { writer with authorities := [] } } :
  Link).transmit 2 (some 0) 2 t.uri
private def accepted := fleeting.transmit 2 (some 0) 2 t.uri
private def request := beginSync blocked.parent 7 a t.uri
private def retained := blocked.pull request 4 (.success request [t] true 4)
private def absent := blocked.pull request 4 (.failure request .notFound true)

#guard refused.sender.withdrawals == [t.uri] && refused.parent.rows == permanent.parent.rows
#guard ({ refused with writer } : Link).transmit 1002 (some 0) 1002 t.uri |>.parent.rows.isEmpty
#guard accepted.sender.withdrawals.isEmpty && accepted.parent.rows.map Row.info == [short]
#guard (accepted.sender.reset 1002).upward.isEmpty && (sent.sender.reset 5000).withdrawals.isEmpty
#guard retained.sender.withdrawals == [t.uri] &&
  (retained.transmit 1002 (some 0) 1002 t.uri).parent.rows.isEmpty
#guard absent.sender.withdrawals.isEmpty && absent.parent.rows.isEmpty &&
  (absent.transmit 1002 (some 0) 1002 t.uri).sender.upward.isEmpty

private def finishAt (rows : List Entry) (r : Level) (n : Nat) :=
  (visit (visit (start q 0 rows) n (.root r)) n .finish).result
private def arrival (rows : List Entry) (n : Nat) : Level :=
  { root rows with reply := some (0, n) }

/-- Empty replies have no entry-residence test. A nonempty reply can also arrive on time
after every residence cap has elapsed, yielding a completed miss if there is no local hit. -/
theorem deadline_equality :
    finishAt [timed 0] (arrival [] 2000) 2000 = some (.data [.topic t]) ∧
    finishAt [] (arrival [atTop 0] 2000) 2000 = some (.error .notFound) ∧
    finishAt [timed 0] (arrival [] 2001) 2001 = some (.error .deadlineExceeded) ∧
    let d : Dispatch := ⟨a, b, .topics, some wild, 0, 1⟩
    let r : Level := ⟨top, [], ⟨d, true⟩, some (0, 1)⟩
    resolve { q with ttl := 1 } 1 [timed 0] 0 [r] = .data [.topic t] := by decide +kernel

/-- A one-second descriptor expires exactly at receipt. Other winners still reach the child,
while failed encoding before departure continues to fail the whole branch. -/
theorem expiry_in_transit :
    finishAt [timed 0] (arrival [atTop 1] 999) 1000 = some (.data [.topic t]) ∧
    finishAt [timed 0] (arrival [atTop 1] 1000) 1000 = some (.data [.topic t]) ∧
    finishAt [] (arrival [atTop 1] 1000) 1000 = some (.error .notFound) ∧
    finishAt [] (arrival [atTop 1, timed 0] 1000) 1000 = some (.data [.topic t]) ∧
    finishAt [timed 0] { root [atTop 1] with reply := some (100, 1000) } 1000 =
      some (.error .unavailable) := by decide +kernel

private def earlyRead := beginSync central 7 a t.uri 10
private def afterPush := (replicate true writer 1 none [.put t] central).2
private def inFlight := beginSync afterPush 7 a t.uri 11
private def aborted := resync true earlyRead 3 afterPush (.failure earlyRead .notFound true)
private def completed := reconcile inFlight 4 aborted (.success inFlight [t] true 2)
private def nextRead := beginSync completed 7 a t.uri 12
private def action := resync false nextRead 5 completed (.success nextRead [newer] true 5)

/-- The pre-abort read can update the cache. Only the subsequent round spends the retry. -/
theorem retry_barrier :
    aborted.next 7 = 1003 ∧ completed.reads = [(inFlight, 4)] ∧
    completed.refetch = [(7, t.uri)] ∧ completed.rows.map Row.info = [t] ∧
    inFlight.generation < nextRead.generation ∧
    action.reads = [(nextRead, 5), (inFlight, 4)] ∧ action.rows.map Row.info = [newer] ∧
    action.refetch = [] := by decide +kernel

#guard (reconcile inFlight 4 aborted (.failure inFlight .notFound true)).refetch == [(7, t.uri)]
#guard let again := reconcile earlyRead 5 completed (.success earlyRead [t] true 2)
       let old := reconcile nextRead 6 again (.failure nextRead .notFound true)
       let freshRead := beginSync old 7 a t.uri 13
       old.refetch == [(7, t.uri)] && freshRead.generation == 2 &&
         (resync false freshRead 7 old (.failure freshRead .notFound true)).refetch.isEmpty

/-- Bare and qualified aliases invalidate the very same pending put. -/
theorem coalesced_aliases :
    let bare := { t.uri with host := "" }
    let s := (replicate true grantee 1 none [.put newer] permanent.sender).2
    s.upward = [.put (install grantee 1 none newer)] ∧
    (s.commit 2 [] [bare] []).upward = [.remove t.uri] ∧
    (s.commit 2 [] [t.uri, bare, bare, t.uri] []).upward = [.remove t.uri] ∧
    (s.commit 2 [] [bare, t.uri] []).withdrawals = [t.uri] := by decide +kernel

end Audit

namespace Boundaries

private def a : Host := ⟨"a", by decide⟩
private def b : Host := ⟨"b", by decide⟩
private def leaf : Site := {host := a, parent := some b}
private def top : Site := {host := b, parent := none}
private def t : Topic := ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "old", "X", [], some 1, 0⟩
private def bare := { t.uri with host := "" }
private def v := { t with name := "new", ttl := 1 }
private def wild := { t.uri with host := "*", resource := 65535 }
private def query : Query :=
  { site := leaf, policy := fun _ => .visible, method := .topics, pattern := some wild,
    recursive := true, permitted := true, level := 1, ttl := 2000 }
private def entry (x : Topic) := fromParent 0 0 0 (.topic x) .localAuth
private def origin : Registry := {site := leaf}
private def emptyParent : Registry := {site := top}
private def owner : Writer := ⟨2, ["a"], false, true⟩
private def sender : Writer := ⟨7, ["a"], true, false⟩
private def base : Link := ⟨origin, emptyParent, sender⟩
private def put := base.step (.write owner 0 none [.put t])
private def confirmed := put.step (.send 0 (some 0) 0 bare)
private def lost := confirmed.step (.write owner 2 (some 0) [⟨bare, none⟩])
private def added := lost.step (.write owner 4 none [.put {v with uri := bare}])
private def held := added.step (.send 5 (some 0) 5 bare)

-- Both requests begin after the acknowledged push. The first answer is created at 1.
-- At 2 explicit deletion is visible at the sender. The second answer is a miss at 3.
private def beforeDelete := beginSync confirmed.parent 7 a t.uri 70
private def afterDelete := beginSync lost.parent 7 a t.uri 71
private def missAtSix : Link.Event := .pull afterDelete 6 (.failure afterDelete .notFound true)
private def oldAtSeven : Link.Event := .pull beforeDelete 7 (.success beforeDelete [t] true 1)
private def cleared := held.step missAtSix
private def restored := cleared.step oldAtSeven
private def drained := restored.step (.send 1004 (some 0) 1004 bare)
private def late := drained.step (.send 90000 (some 0) 90000 t.uri)
private def result (l : Link) (now : Nat) := resolve {query with site := top} now
  (l.parent.rows.map l.parent.rowEntry) 2000
private def senderRead (l : Link) (n : Nat) :=
  reconciliationResolve {query with pattern := some t.uri} n
    (l.sender.rows.map l.sender.rowEntry) 2000

/-- The later miss retires active work. An older live answer restores it until delivery. -/
theorem reorderedPulls :
    senderRead confirmed 1 = .data [.topic t] ∧ senderRead lost 3 = .error .notFound ∧
    beforeDelete.requestId ≠ afterDelete.requestId ∧
    superseded afterDelete held.parent = false ∧ held.sender.withdrawals = [t.uri] ∧
    cleared.parent.rows = [] ∧ cleared.sender.withdrawals = [] ∧
    superseded beforeDelete cleared.parent = false ∧
    restored.parent.reads = [(beforeDelete, 7), (afterDelete, 6)] ∧
    (restored.sender.advertised t.uri).map Row.info = [t] ∧
    restored.sender.withdrawals = [t.uri] ∧ restored.sender.upward.map Delta.key = [t.uri] ∧
    drained.sender.upward = [] ∧ drained.sender.withdrawals = [] ∧
    cleared.sender.lossAt t.uri = some 2 ∧ restored.sender.lossAt t.uri = some 2 ∧
    restored.parent.revisions = confirmed.parent.revisions ∧
    drained.sender.lossAt t.uri = none ∧ drained.parent.rows = [] ∧
    senderRead late 90000 = .error .notFound ∧ result late 90000 = .error .notFound := by
  decide +kernel

/-- The corrected trace retains alignment over every paired transition. -/
theorem stillAligned : late.Aligned :=
  interleaved_alignment base (by intro k _; rfl)
    [.write owner 0 none [.put t], .send 0 (some 0) 0 bare,
      .write owner 2 (some 0) [⟨bare, none⟩], .write owner 4 none [.put {v with uri := bare}],
      .send 5 (some 0) 5 bare, missAtSix, oldAtSeven,
      .send 1004 (some 0) 1004 bare, .send 90000 (some 0) 90000 t.uri]

-- Same authenticated snapshots, without any replacement, with an intervening empty-slice send.
private def noReplacement := (lost.step missAtSix).transmit 6 (some 0) 6 bare
private def resurrected := noReplacement.step oldAtSeven

/-- Without a replacement, even an intervening send on the empty slice is harmless. -/
theorem staleAfterDrain :
    noReplacement.sender.upward = [] ∧ noReplacement.sender.withdrawals = [] ∧
    noReplacement.parent.rows = [] ∧ resurrected.sender.rows = [] ∧
    (resurrected.sender.advertised t.uri).map Row.info = [t] ∧
    resurrected.sender.withdrawals = [t.uri] ∧
    (resurrected.transmit 8 (some 0) 8 bare).parent.rows = [] ∧
    result (resurrected.transmit 8 (some 0) 8 bare) 90000 = .error .notFound ∧
    result ((lost.step missAtSix).step oldAtSeven |>.transmit 8 (some 0) 8 bare) 90000 =
      .error .notFound := by decide +kernel

/-- No false recovery on a later snapshot, ordinary expiry, or a superseding push. -/
theorem replacement_and_expiry :
    let newRead := beginSync added.parent 7 a t.uri 72
    let newer := cleared.pull newRead 7 (.success newRead [v] true 4)
    let expired := newer.transmit 1004 none 1004 bare
    let accepted := added.transmit 4 (some 0) 4 bare
    senderRead added 4 = .data [.topic v] ∧
    newer.sender.withdrawals = [] ∧ newer.sender.lossAt t.uri = some 2 ∧
    (newer.step oldAtSeven).sender.withdrawals = [t.uri] ∧
    expired.sender.withdrawals = [] ∧ expired.sender.upward = [] ∧
    expired.parent.revisions = confirmed.parent.revisions ∧
    accepted.sender.lossAt t.uri = none ∧ (accepted.sender.reset 1004).lossAt t.uri = none ∧
    (accepted.step oldAtSeven).sender.withdrawals = [] ∧
    (accepted.step oldAtSeven).parent.rows.map Row.info = [v] := by decide +kernel

/-- A first in-flight read can also outlive a deletion, even within the same tick.
No withdrawal is active until the delayed answer installs the old topic. -/
theorem before_first_push :
    let first := beginSync put.parent 7 a t.uri 73
    let deleted := put.step (.write owner 2 (some 0) [⟨bare, none⟩])
    let paired := deleted.pull first 3 (.success first [t] true 2)
    senderRead put 2 = .data [.topic t] ∧ deleted.sender.upward = [] ∧
    deleted.sender.withdrawals = [] ∧ deleted.sender.lossAt t.uri = some 2 ∧
    paired.sender.withdrawals = [t.uri] ∧ paired.parent.revisions = [] ∧
    (paired.transmit 4 none 4 bare).parent.rows = [] := by decide +kernel

private def md : Dispatch := ⟨a, b, .topics, some wild, 0, 2000⟩

-- A child that observes the outbound call after its capped deadline.
private def cap : Nat := 0xffffffff
private def offsetQ := {query with ttl := 0xffffffff}
private def offset := start offsetQ 0 [entry t] 2
private def capped := {md with granted := cap}
private def cappedRoot : Level := ⟨top, [], ⟨capped, true⟩, none⟩
private def afterCap := visitTimed offset (some (cap + 1)) .finish

/-- Either creation lead shortens the parent budget. A late wait closes immediately. -/
theorem missedParentTimeout :
    offset.deadline = cap + 2 ∧ offset.dispatchedBudget = some capped ∧
    (visitTimed offset (some cap) .finish).result = none ∧
    (visit (visit offset cap (.root cappedRoot)) cap .finish).result =
      some (.data [.topic t]) ∧
    capped.created + capped.granted < afterCap.now ∧ afterCap.now < afterCap.deadline ∧
    afterCap.result = some (.error .deadlineExceeded) ∧ outbound afterCap = none ∧
    afterCap.dispatchedBudget = none ∧ outbound {offset with now := cap + 1} = none ∧
    (visit offset (cap + 1) (.failure false)).result = some (.error .deadlineExceeded) ∧
    (visit offset (cap + 1) (.root cappedRoot)).result = some (.error .deadlineExceeded) ∧
    (visit offset (cap + 1) (.failure true)).result = some (.error .deadlineExceeded) ∧
    (visitTimed (start offsetQ 0 [entry t] 1) (some (cap + 1)) .finish).result =
      some (.error .deadlineExceeded) ∧
    (visitTimed offset (some (cap + 3)) .finish).result = some (.error .deadlineExceeded) := by
  decide +kernel

/-- A consumed grant no longer limits the admitted call. Equality permits the reply
and a non-timeout failure, while the next pending observation must expire. -/
theorem capped_boundary :
    let one := start offsetQ 0 [entry t] 1
    let completed := visit offset cap (.root cappedRoot)
    (visit one cap .finish).result = none ∧
    (visit one cap (.failure false)).result = some (.error .unavailable) ∧
    (visit one (cap + 1) (.failure false)).result = some (.error .deadlineExceeded) ∧
    (visit one (cap + 1) .finish).dispatchedBudget = none ∧
    outbound (visit one (cap + 1) .finish) = none ∧
    (visit (visit one cap (.root cappedRoot)) cap .finish).result = some (.data [.topic t]) ∧
    (visit offset cap (.failure false)).result = some (.error .unavailable) ∧
    (visit completed (cap + 1) .finish).result = some (.data [.topic t]) ∧
    (visit afterCap cap (.root cappedRoot)).result = some (.error .deadlineExceeded) := by
  decide +kernel

private def svc := { t.uri with resource := 0 }
private def remote := {svc with host := "b"}
private def service (key : Uri) := fromParent 0 0 0 (.service key) .localAuth
private def find (p : Visibility) :=
  {query with method := .find, policy := fun k => if k == remote then p else .visible}
private def atEnd (p : Visibility) (n : Nat) :=
  let d := {md with method := Method.find}
  let r : Level := ⟨top, [service remote], ⟨d, true⟩, some (1, n)⟩
  visit (start (find p) 0 [service svc]) n (.root r)
private def finishAt (p : Visibility) (n : Nat) := (visit (atEnd p n) n .finish).result

/-- At equality both winners reach stage 4. A missing policy blocks the entire reply. -/
theorem policyAtD :
    (atEnd .unavailable 2000).result = none ∧ (atEnd .unavailable 2000).complete = true ∧
    pathValid (find .unavailable) 2000 2000 leaf (atEnd .unavailable 2000).path = true ∧
    (select (find .unavailable) 2000 [service svc] (atEnd .unavailable 2000).path).map
      Entry.key = [svc, remote] ∧
    finishAt .visible 2000 = some (.data [.service svc, .service remote]) ∧
    finishAt .restricted 2000 = some (.data [.service svc]) ∧
    finishAt .unavailable 1999 = some (.error .unavailable) ∧
    finishAt .unavailable 2000 = some (.error .unavailable) ∧
    finishAt .unavailable 2001 = some (.error .deadlineExceeded) := by decide +kernel

/-- Local policy failure observes the same inclusive deadline and clock failure rule. -/
theorem localPolicyAtD :
    let k := {find .unavailable with recursive := false}
    let s := start k 0 [service remote]
    (visitTimed s (some 2000) .finish).result = some (.error .unavailable) ∧
    (visitTimed s (some 2001) .finish).result = some (.error .deadlineExceeded) ∧
    (visitTimed s (some 1999) .finish).result = some (.error .unavailable) ∧
    (visitTimed s none .finish).result = some (.error .deadlineExceeded) ∧
    (visitTimed (start (find .unavailable) 0 []) (some 2000) (.failure false)).result =
      some (.error .unavailable) ∧
    (visitTimed (start (find .unavailable) 0 []) (some 2000) .finish).result = none := by
  decide +kernel

-- A push of the survivor is redundant at deletion time. The parent has not yet installed
-- the higher-priority grantee's answer. These reads are independent of the push log.
private def higher : Writer := { owner with id := 1 }
private def oldAnswer := { t with name := "deleted" }
private def initial (x : Topic) :=
  (base.step (.write owner 0 none [.put x])).step (.send 0 (some 0) 0 bare)
private def dominant (x : Topic) := (initial x).step (.write higher 1 none [.put oldAnswer])
private def snapshot (x : Topic) := beginSync (dominant x).parent 7 a t.uri 80
private def removeHigh : Link.Event := .write higher 3 (some 0) [⟨bare, none⟩]
private def fallback (x : Topic) := (dominant x).step removeHigh
private def response (x : Topic) (n : Nat) : Link.Event :=
  .pull (snapshot x) n (.success (snapshot x) [oldAnswer] true 2)
private def delayed (x : Topic) := (fallback x).step (response x 4)
private def delivered (x : Topic) := (delayed x).step (.send 5 (some 0) 5 bare)

/-- The delayed response really commits. The next push alone restores the survivor. -/
theorem delayed_survivor :
    senderRead (dominant t) 2 = .data [.topic oldAnswer] ∧
    senderRead (fallback t) 3 = .data [.topic t] ∧ (fallback t).sender.upward = [] ∧
    (fallback t).sender.lossAt t.uri = none ∧ (delayed t).parent.reads = [(snapshot t, 4)] ∧
    (delayed t).parent.revisions = confirmed.parent.revisions ∧
    result (delayed t) 4 = .data [.topic oldAnswer] ∧ (delayed t).sender.sent t.uri = none ∧
    (delayed t).sender.upward = [.put (install owner 0 none t)] ∧
    (delayed t).sender.withdrawals = [] ∧ (delivered t).sender.upward = [] ∧
    (delivered t).sender.sent t.uri = some (install owner 0 none t) ∧
    (delivered t).parent.revisions = (7, t.uri) :: confirmed.parent.revisions ∧
    superseded (snapshot t) (delivered t).parent = true ∧
    result (delivered t) 5 = .data [.topic t] ∧
    result ((delivered t).step (.send 90000 none 90000 t.uri)) 90000 = .data [.topic t] := by
  decide +kernel

private def restricted := { t with permission := some 0 }
private def wide (l : Link) (now : Nat) :=
  reconciliationResolve { query with level := 0 } now (l.sender.rows.map l.sender.rowEntry) 2000

/-- The low-permission version can no longer leak through the parent after delivery. -/
theorem delayed_restricted :
    wide (dominant restricted) 2 = .data [.topic oldAnswer] ∧
    wide (fallback restricted) 3 = .data [.topic restricted] ∧
    result (initial restricted) 0 = .error .permissionDenied ∧
    (delayed restricted).sender.upward = [.put (install owner 0 none restricted)] ∧
    (delivered restricted).parent.rows.map Row.info = [restricted] ∧
    result (delivered restricted) 5 = .error .permissionDenied ∧
    result (delivered restricted) 90000 = .error .permissionDenied := by decide +kernel

private def interim := confirmed.step (.write owner 0 (some 0) [⟨bare, none⟩])
private def missing := beginSync interim.parent 7 a t.uri 81
private def again := interim.step (.write owner 0 none [.put t])
private def flush : Link.Event := .pull missing 1 (.failure missing .notFound true)
private def flushed := again.step flush
private def resent := flushed.step (.send 2 (some 0) 2 t.uri)

/-- Identical source versions in one millisecond cannot hide a destructive miss. -/
theorem same_tick_reinsert :
    senderRead interim 0 = .error .notFound ∧ again.sender.upward = [] ∧
    again.sender.withdrawals = [t.uri] ∧ flushed.sender.withdrawals = [] ∧
    flushed.parent.rows = [] ∧ flushed.parent.revisions = confirmed.parent.revisions ∧
    flushed.sender.upward = [.put (install owner 0 none t)] ∧
    resent.sender.upward = [] ∧ result resent 2 = .data [.topic t] ∧
    resent.parent.revisions = (7, t.uri) :: confirmed.parent.revisions := by decide +kernel

/-- Alignment and successful correction hold on the same event stream. -/
theorem repaired_alignment (x : Topic) : (delivered x).Aligned ∧ resent.Aligned := by
  exact ⟨interleaved_alignment base (by intro k _; rfl)
    [.write owner 0 none [.put x], .send 0 (some 0) 0 bare, .write higher 1 none [.put oldAnswer],
      removeHigh, response x 4, .send 5 (some 0) 5 bare],
    interleaved_alignment base (by intro k _; rfl)
      [.write owner 0 none [.put t], .send 0 (some 0) 0 bare,
       .write owner 0 (some 0) [⟨bare, none⟩], .write owner 0 none [.put t],
       flush, .send 2 (some 0) 2 t.uri]⟩

/-- A short survivor cannot be exported. The deleted permanent answer can arrive on
either side of expiry. A successful withdrawal is still needed in both orders. -/
theorem delayed_short_survivor :
    let short := { t with ttl := 1 }
    let early := (delivered short).transmit 1000 none 1000 bare
    let lateRead := (fallback short).step (response short 1000)
    let after := lateRead.transmit 1001 none 1001 t.uri
    let natural := (initial short).sender.reset 1000
    (fallback short).sender.retiredAt t.uri = some 3 ∧
    (delivered short).sender.upward = [.put (install owner 0 none short)] ∧
    (delivered short).sender.withdrawals = [t.uri] ∧
    (delivered short).parent.rows.map Row.info = [oldAnswer] ∧
    early.parent.rows = [] ∧ early.sender.retiredAt t.uri = none ∧
    lateRead.sender.withdrawals = [t.uri] ∧ after.parent.rows = [] ∧
    natural.retiredAt t.uri = none ∧ natural.withdrawals = [] ∧ natural.upward = [] := by
  decide +kernel

/-- Repeated reads preserve one queued put. Failed authentication cannot consume it.
Re-evaluation at send time skips the expired higher-priority version. -/
theorem delayed_revalidation :
    let transient := { oldAnswer with ttl := 1 }
    let queued := (delayed t).step (.write higher 5 none [.put transient])
    let twice := queued.step (response t 6)
    let denied := ({ twice with writer := { sender with authorities := [] } } :
      Link).transmit 1005 (some 0) 1005 bare
    twice.sender.upward = [.put (install higher 5 none transient)] ∧
    denied.sender.upward = twice.sender.upward ∧ denied.parent.rows = twice.parent.rows ∧
    result (twice.transmit 1005 (some 0) 1005 bare) 1005 = .data [.topic t] := by
  decide +kernel

/-- One wildcard result both omits a confirmed key and introduces a second key with a
pending version. Coalescing leaves exactly the two current winners. Each send is local. -/
theorem mixed_pull :
    let u := { t with uri := { t.uri with resource := 32769 }, id := 32769 }
    let token := beginSync confirmed.parent 7 a wild 82
    let source := confirmed.step (.write owner 3 none [.put u])
    let reply := Refresh.success token [{ u with name := "prior" }] true 2
    let out := source.pull token 4 reply
    let second := out.transmit 5 none 5 u.uri
    let done := second.transmit 6 none 6 bare
    out.parent.revisions = confirmed.parent.revisions ∧
    out.sender.upward = [.put (install owner 0 none t), .put (install owner 3 none u)] ∧
    second.sender.upward.map Delta.key = [t.uri] ∧ second.parent.rows.map Row.info = [u] ∧
    done.sender.upward = [] ∧ done.parent.rows.map Row.info = [t, u] ∧
    (done.pull token 7 reply).sender.upward = [] ∧
    (done.pull token 7 reply).parent.rows = done.parent.rows := by decide +kernel

private def temporary := { t with name := "temporary", ttl := 3 }
private def lower : Writer := { owner with id := 3 }
private def alongside (x : Topic) := (initial temporary).step (.write lower 10 none [.put x])
private def due : Link.Event := .send 3000 (some 0) 3000 bare

/-- A lower grantee stays silent until the exact source boundary. The send through a
local alias changes one qualified key, supersedes older reads and never repeats the put. -/
theorem expiry_successor :
    let both := alongside t
    let token := beginSync both.parent 7 a t.uri 83
    let out := both.step due
    both.sender.upward = [] ∧ both.sender.withdrawals = [] ∧
    both.sender.branchWinner 2999 t.uri = some (install owner 0 none temporary) ∧
    (both.transmit 2999 (some 0) 2999 bare).parent.revisions = [(7, t.uri)] ∧
    out.sender.sent t.uri = some (install lower 10 none t) ∧
    out.parent.revisions = [(7, t.uri), (7, t.uri)] ∧ superseded token out.parent ∧
    result out 3000 = .data [.topic t] ∧ result out 91000 = .data [.topic t] ∧
    (out.transmit 91000 none 91000 t.uri).parent.revisions = out.parent.revisions ∧
    ((initial temporary).step due).parent.revisions = [(7, t.uri)] := by decide +kernel

/-- An earlier successful repair clears its queue but preserves the next source deadline. -/
theorem expiry_after_repair :
    let high := (alongside t).step (.write higher 20 none [.put oldAnswer])
    let token := beginSync high.parent 7 a t.uri 84
    let gone := high.step (.write higher 40 (some 0) [⟨bare, none⟩])
    let waiting := gone.pull token 50 (.success token [oldAnswer] true 30)
    let fixed := waiting.transmit 1000 (some 0) 1000 t.uri
    waiting.sender.upward = [.put (install owner 0 none temporary)] ∧
    result fixed 1000 = .data [.topic { temporary with ttl := 2 }] ∧
    fixed.sender.upward = [] ∧ fixed.sender.withdrawals = [] ∧
    result (fixed.step due) 3000 = .data [.topic t] ∧
    result (waiting.step due) 3000 = .data [.topic t] := by decide +kernel

/-- A reconciled child can succeed a domain grantee. Preserve the remote authority. -/
theorem expiry_after_child_read :
    let domain : Site := { host := ⟨"domain", by decide⟩, parent := some b }
    let middle : Link := ⟨{site := domain}, emptyParent, sender⟩
    let sent := (middle.step (.write owner 0 none [.put temporary])).step
      (.send 0 (some 0) 0 t.uri)
    let token := beginSync sent.sender 31 a t.uri 85
    let learned := sent.step (.read token 10 (.success token [t] true 8))
    let out := learned.transmit 3000 (some 0) 3000 t.uri
    learned.sender.upward = [] ∧ learned.sender.withdrawals = [] ∧
    out.sender.sent t.uri = some ⟨31, t, 8, none, .childReplicated⟩ ∧
    result out 3000 = .data [.topic t] ∧ out.parent.revisions = [(7, t.uri), (7, t.uri)] := by
  decide +kernel

/-- Suppressed and denied finite puts remain eligible. A successful retry debits the
delay and narrows the wire lease. Its earlier expiry alone cannot retrigger a push. -/
theorem expiry_finite_retry :
    let both := alongside { t with ttl := 6 }
    let refused := ({ both with writer := { sender with authorities := [] } } : Link).step due
    let unbounded := ({ refused with writer := sender } : Link).transmit 3000 none 3000 bare
    let late := unbounded.transmit 3000 (some 9) 3010 bare
    let ok := late.transmit 3100 (some 200) 3200 bare
    refused.parent.revisions = [(7, t.uri)] ∧ unbounded.parent.revisions = [(7, t.uri)] ∧
    late.parent.revisions = [(7, t.uri)] ∧ late.sender.sent t.uri = some
      (install owner 0 none temporary) ∧ ok.parent.revisions = [(7, t.uri), (7, t.uri)] ∧
    result ok 3200 = .data [.topic { t with ttl := 2 }] ∧
    (slice sender t.uri ok.parent).map Row.expires = [some 5200] ∧
    (ok.transmit 5200 (some 0) 5200 bare).parent.revisions = ok.parent.revisions ∧
    (ok.transmit 6010 (some 0) 6010 bare).parent.revisions = ok.parent.revisions := by
  decide +kernel

/-- An outer cap on an otherwise unlimited winner controls the first handoff. Before the narrowed
parent wire lease expires (`t = 999`), transmit is inert; at `t = 1000` when the parent wire lease
expires while `owner` still has 2s remaining, transmit refreshes `owner` on the parent
until `t = 3000`; then `lower` and a third writer take over at `3000` and `5010`. -/
theorem consecutive_expiries :
    let limited := base.step (.write owner 0 (some 3) [.put t])
    let first := limited.step (.send 0 (some 2000) 0 bare)
    let next := first.step (.write lower 10 none [.put { v with ttl := 5 }])
    let all := next.step (.write { lower with id := 4 } 20 none [.put oldAnswer])
    let before := all.transmit 999 (some 0) 999 t.uri
    let refreshed := before.transmit 1000 (some 0) 1000 t.uri
    let second := refreshed.step due
    let third := second.transmit 5010 none 5010 bare
    (slice sender t.uri first.parent).map Row.expires = [some 1000] ∧
    before.parent.revisions = [(7, t.uri)] ∧
    result refreshed 1000 = .data [.topic { t with ttl := 2 }] ∧
    (slice sender t.uri refreshed.parent).map Row.expires = [some 3000] ∧
    second.sender.upward = [] ∧
    result second 3000 = .data [.topic { v with ttl := 2 }] ∧
    result third 5010 = .data [.topic oldAnswer] ∧
    third.parent.revisions = [(7, t.uri), (7, t.uri), (7, t.uri), (7, t.uri)] := by decide +kernel

end Boundaries

/-- Expiring the last confirmed source makes its successor eligible without any queued
edit. An authorized, encodable send installs exactly that winner and discharges its key.
The argument permits a local alias, a shortened earlier push and an empty work list. -/
theorem expired_winner_retry (l : Link) (n recv : Nat) (b : Option Nat) (alias k : Uri)
    (old winner : Row) (u : Topic) (key : exportKey l.sender.site.host alias = k)
    (host : k.host ≠ "") (peer : l.sender.site.parent = some l.parent.site.host)
    (child : l.writer.directChild = true) (auth : l.writer.authorities.contains k.host = true)
    (sent : l.sender.sent k = some old) (started : old.invoked ≤ n)
    (expired : current n old = false) (selected : l.sender.branchWinner n k = some winner)
    (wire : delayedPayload n b recv winner = some u) (valid : u.valid = true) :
    let out := l.transmit n b recv alias
    slice l.writer k out.parent =
      [install l.writer recv (if u.ttl == 0 then none else some u.ttl) u] ∧
      out.sender.sent k = some winner ∧ k ∉ out.sender.upward.map Delta.key ∧
      k ∉ out.sender.withdrawals := by
  have canon : exportKey l.sender.site.host k = k := by simp [exportKey, host]
  have uri := (branch_key _ _ _ _ selected).trans canon
  have target := (payload_key wire).trans uri
  have distinct : old ≠ winner := by
    rintro rfl
    simp [delayedPayload, reexportWithDelay, expired] at wire
  have prior : l.sender.priorAdvertised n k ≠ some winner := by
    simp [Registry.priorAdvertised, canon, sent, distinct]
  have work : l.sender.change l.sender n k = some (.put winner) := by
    simp [Registry.change, selected, prior]
  obtain ⟨p, ok, installed⟩ := propagate_delta_updates_parent_slice l.parent l.writer n recv
    b winner u child wire valid (by rwa [target]) (by rwa [target])
  rw [target] at installed
  have effective : l.transmit n b recv alias =
      { l with parent := p, sender := applyAdvertisedDelta l.sender l.writer (.put winner) p } := by
    simp [Link.transmit, key, peer, sent, started, expired, work, ok]
  simp [effective, installed, applyAdvertisedDelta, Delta.key, uri]

/-- No queued work and live source plus live parent wire lease at this key make a send inert. -/
theorem idle_before_expiry (l : Link) (n recv : Nat) (b : Option Nat) (k : Uri)
    (clear : l.sender.upward = []) (quiet : l.sender.withdrawals = [])
    (live : ∀ r, l.sender.sent (exportKey l.sender.site.host k) = some r →
      r.invoked ≤ n → current n r = true)
    (advLive : ∀ r ∈ l.sender.advertised (exportKey l.sender.site.host k),
      r.invoked ≤ n → current n r = true) : l.transmit n b recv k = l := by
  have earlySent : ((l.sender.sent (exportKey l.sender.site.host k)).any fun r =>
      r.invoked ≤ n && !current n r) = false := by
    cases h : l.sender.sent (exportKey l.sender.site.host k) with
    | none => rfl
    | some r =>
      by_cases started : r.invoked ≤ n
      · simp [started, live r h started]
      · simp [started]
  have earlyAdv : ((l.sender.advertised (exportKey l.sender.site.host k)).any fun r =>
      r.invoked ≤ n && !current n r) = false := by
    cases h : ((l.sender.advertised (exportKey l.sender.site.host k)).any fun r =>
        r.invoked ≤ n && !current n r) with
    | false => rfl
    | true =>
      obtain ⟨r, hm, hcond⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      have := advLive r hm hcond.1
      rw [hcond.2] at this
      cases this
  simp [Link.transmit, clear, quiet, earlySent, earlyAdv]

/-- When the narrowed parent wire lease (`advertised`) expires while the sender still
holds a live branch winner, `Link.transmit` refreshes the parent even with no queued edit. -/
theorem transmit_refreshes_expired_advertised (l : Link) (n recv : Nat) (b : Option Nat)
    (alias k : Uri) (adv winner : Row) (u : Topic)
    (key : exportKey l.sender.site.host alias = k)
    (host : k.host ≠ "") (peer : l.sender.site.parent = some l.parent.site.host)
    (child : l.writer.directChild = true) (auth : l.writer.authorities.contains k.host = true)
    (hadv : adv ∈ l.sender.advertised k) (started : adv.invoked ≤ n)
    (expired : current n adv = false)
    (allExp : ∀ r ∈ l.sender.advertised k, current n r = false)
    (selected : l.sender.branchWinner n k = some winner)
    (wire : delayedPayload n b recv winner = some u) (valid : u.valid = true) :
    let out := l.transmit n b recv alias
    slice l.writer k out.parent =
      [install l.writer recv (if u.ttl == 0 then none else some u.ttl) u] ∧
    out.sender.sent k = some winner ∧ out.sender.advertised k = slice l.writer k out.parent := by
  have canon : exportKey l.sender.site.host k = k := by simp [exportKey, host]
  have uri := (branch_key _ _ _ _ selected).trans canon
  have target := (payload_key wire).trans uri
  have prior : l.sender.priorAdvertised n k = none := by
    have hnone : (l.sender.advertised k).any (current n) = false := by
      cases h : (l.sender.advertised k).any (current n) with
      | false => rfl
      | true =>
        obtain ⟨r, hm, hc⟩ := List.any_eq_true.mp h
        rw [allExp r hm] at hc; cases hc
    simp [Registry.priorAdvertised, canon, hnone]
  have work : l.sender.change l.sender n k = some (.put winner) := by
    simp [Registry.change, selected, prior]
  have hexp : ((l.sender.advertised k).any fun r => r.invoked ≤ n && !current n r) = true :=
    List.any_eq_true.mpr ⟨adv, hadv, by simp [started, expired]⟩
  obtain ⟨p, ok, installed⟩ := propagate_delta_updates_parent_slice l.parent l.writer n recv
    b winner u child wire valid (by rwa [target]) (by rwa [target])
  rw [target] at installed
  have effective : l.transmit n b recv alias =
      { l with parent := p, sender := applyAdvertisedDelta l.sender l.writer (.put winner) p } := by
    simp [Link.transmit, key, peer, hexp, work, ok]
  simp [effective, installed, applyAdvertisedDelta, Delta.key, uri]

/-- When an upward `.remove k` reaches a parent whose copy has already expired
(`.error .notFound`), `Link.transmit` converges idempotently, clearing `upward`, `withdrawals`,
and `sent` for `k`. -/
theorem transmit_remove_notFound_converges (l : Link) (n recv : Nat) (b : Option Nat)
    (alias k : Uri) (p : Registry)
    (key : exportKey l.sender.site.host alias = k)
    (peer : l.sender.site.parent = some l.parent.site.host)
    (pend : l.sender.upward.any (·.key == k) = true ∨ l.sender.withdrawals.contains k = true)
    (work : l.sender.change l.sender n k = some (.remove k))
    (nf : propagateDelayed l.writer n b recv l.parent (.remove k) = (.error .notFound, p)) :
    let out := l.transmit n b recv alias
    k ∉ out.sender.withdrawals ∧ out.sender.upward.all (·.key != k) = true ∧
      out.sender.sent k = none := by
  have hpend : (l.sender.upward.any (·.key == k) || l.sender.withdrawals.contains k) = true := by
    rcases pend with h | h <;> rw [h] <;> simp
  have heff : l.transmit n b recv alias =
      { l with parent := p, sender := applyAdvertisedDelta l.sender l.writer (.remove k) p } := by
    simp only [Link.transmit, key, peer, hpend, work, nf, bne_self_eq_false, Bool.true_or,
      Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [heff]
  refine ⟨by simp [applyAdvertisedDelta, Delta.key], ?_, by simp [applyAdvertisedDelta, Delta.key]⟩
  simp only [applyAdvertisedDelta, Delta.key, List.all_eq_true, List.mem_filter]
  intro d hd
  exact hd.2

-- Expired advertised-lease refresh & `.remove` + `.notFound` convergence regression guards:
#guard
  let hP : Host := ⟨"p", by decide⟩
  let hC : Host := ⟨"c", by decide⟩
  let k1 : Uri := ⟨"c", 1, 1, 1, 0x8001⟩
  let t5 : Topic := ⟨k1, 0x8001, "t", "M", [], none, 5⟩
  let wG : Writer := ⟨1, ["c"], false, true⟩
  let wC : Writer := ⟨2, ["c"], true, false⟩
  let l0 : Link := ⟨{ site := { host := hC, parent := some hP } },
                    { site := { host := hP, parent := none } }, wC⟩
  let l1 := l0.step (.write wG 0 none [.put t5])
  let l2 := l1.step (.send 0 (some 4000) 0 k1)   -- parent expires at 1000, sender at 5000
  let l3 := l2.step (.send 4000 (some 0) 4000 k1) -- refreshes remaining 1s at parent
  let l4 := l2.step (.write wG 4000 (some 0) [⟨k1, none⟩])
  let l5 := l4.step (.send 4000 (some 0) 4000 k1) -- .remove + .notFound converges
  !(slice wC k1 l2.parent).any (current 4000) &&
    (slice wC k1 l3.parent).any (current 4000) &&
    l5.sender.upward.isEmpty && l5.sender.withdrawals.isEmpty && (l5.sender.sent k1).isNone

/-- Without an explicit loss to retry or a successor to put, expiry alone cannot
change either peer, even when the last confirmed source has reached its deadline. -/
theorem expiry_without_successor (l : Link) (n recv : Nat) (b : Option Nat) (k : Uri)
    (clear : l.sender.upward = []) (quiet : l.sender.withdrawals = [])
    (empty : l.sender.branchWinner n (exportKey l.sender.site.host k) = none) :
    l.transmit n b recv k = l := by
  have work : l.sender.change l.sender n (exportKey l.sender.site.host k) = none := by
    simp [Registry.change, empty, clear, quiet, upwardRemovalNeeded]
  have keep : l.sender.upward.filter (·.key != exportKey l.sender.site.host k) =
      l.sender.upward := by simp [clear]
  simp only [Link.transmit, work, keep]
  split <;> rfl

-- ============================================================================
-- Universal branch, boundary, and error-pinning theorems
-- ============================================================================

-- 1. Entry.outranks

/-- Strict preference is irreflexive on every entry. -/
theorem outranks_irrefl (a : Entry) : Entry.outranks a a = false := by
  simp [Entry.outranks]

/-- A strictly higher provenance rank always outranks a lower one. -/
theorem outranks_of_strict_provenance (a b : Entry)
    (h : a.provenance.rank < b.provenance.rank) : Entry.outranks a b = true := by
  simp [Entry.outranks, h]

/-- A strictly lower provenance rank never outranks a higher one. -/
theorem outranks_false_of_lower_provenance (a b : Entry)
    (h : b.provenance.rank < a.provenance.rank) : Entry.outranks a b = false := by
  have hlt : ¬a.provenance.rank < b.provenance.rank := by omega
  have hne : a.provenance.rank ≠ b.provenance.rank := by omega
  simp [Entry.outranks, hlt, hne]

/-- Within equal provenance and the same writer, a strictly higher `updateSeq` wins. -/
theorem outranks_same_writer_updateSeq (a b : Entry)
    (hp : a.provenance.rank = b.provenance.rank) (hw : a.writer = b.writer)
    (hu : b.updateSeq < a.updateSeq) : Entry.outranks a b = true := by
  simp [Entry.outranks, hp, hw, hu]

/-- Within equal provenance, same writer, and equal `updateSeq`, `branchPriority` breaks ties. -/
theorem outranks_same_writer_tie_branchPriority (a b : Entry)
    (hp : a.provenance.rank = b.provenance.rank) (hw : a.writer = b.writer)
    (hu : a.updateSeq = b.updateSeq) :
    Entry.outranks a b = decide (a.branchPriority < b.branchPriority) := by
  simp [Entry.outranks, hp, hw, hu]

/-- Across distinct equal-rank writers, `Entry.outranks` ignores `updateSeq` and compares
`branchPriority`, tie-broken by `writer`. -/
theorem outranks_distinct_writers_ignores_updateSeq (a b : Entry)
    (hp : a.provenance.rank = b.provenance.rank) (hw : a.writer ≠ b.writer) :
    Entry.outranks a b = (decide (a.branchPriority < b.branchPriority) ||
      (a.branchPriority == b.branchPriority && decide (a.writer < b.writer))) := by
  simp [Entry.outranks, hp, hw]

/-- `Entry.outranks` is strictly asymmetric on all entries. -/
theorem outranks_asymm (a b : Entry) (h : Entry.outranks a b = true) :
    Entry.outranks b a = false := by
  unfold Entry.outranks at h ⊢
  by_cases hpr : a.provenance.rank < b.provenance.rank
  · have h1 : ¬b.provenance.rank < a.provenance.rank := by omega
    have h2 : b.provenance.rank ≠ a.provenance.rank := by omega
    simp [h1, h2]
  · simp only [hpr, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hpeq, hrest⟩ := h
    simp only [hpeq, Nat.lt_irrefl, decide_false, Bool.false_or, beq_self_eq_true, Bool.true_and,
      beq_iff_eq]
    by_cases hw : a.writer = b.writer
    · rw [ite_eq_left hw] at hrest
      rw [ite_eq_left hw.symm]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne]
      rcases hrest with hgt | ⟨heq, hbp⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · rw [ite_eq_right hw] at hrest
      rw [ite_eq_right (Ne.symm hw)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne]
      rcases hrest with hbp | ⟨heq, hwl⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩

-- 2. stub

/-- Any query failing `checked` is rejected at the stub with `.invalidArgument`. -/
theorem stub_unchecked (q : Query) (h : checked q = false) :
    stub q = some .invalidArgument := by
  simp [stub, h]

/-- Recursive `FindServices` that does not ascend is rejected with `.invalidArgument`. -/
theorem stub_find_recursive_nonascending (q : Query) (hm : q.method = .find)
    (hr : q.recursive = true) (ha : ascends q = false) :
    stub q = some .invalidArgument := by
  simp [stub, hm, hr, ha]

/-- Any checked non-recursive query passes the stub. -/
theorem stub_ok_nonrecursive (q : Query) (hc : checked q = true) (hr : q.recursive = false) :
    stub q = none := by
  simp [stub, hc, hr]

/-- Any checked `GetServiceTopics` query passes the stub regardless of `recursive`. -/
theorem stub_ok_topics (q : Query) (hc : checked q = true) (hm : q.method = .topics) :
    stub q = none := by
  simp [stub, hc, hm]

/-- Any checked ascending query passes the stub. -/
theorem stub_ok_ascending (q : Query) (hc : checked q = true) (ha : ascends q = true) :
    stub q = none := by
  simp [stub, hc, ha]

/-- Exact characterization of stub acceptance. -/
theorem stub_eq_none_iff (q : Query) :
    stub q = none ↔
      checked q = true ∧ (q.method ≠ .find ∨ q.recursive = false ∨ ascends q = true) := by
  cases hc : checked q <;> cases hm : q.method <;> cases hr : q.recursive <;> cases ha : ascends q
  all_goals simp [stub, hc, hm, hr, ha]

-- 3. invoke

/-- Pre-dispatch stub rejection propagates unchanged as `.error c` from `invoke`. -/
theorem invoke_error_of_stub (q : Query) (id now : Nat) (source : Uri) (args : Bytes)
    (loc : String) (c : UCode) (h : stub q = some c) :
    invoke q id now source args loc = .error c := by
  simp [invoke, h]

/-- Unchecked queries fail `invoke` immediately with `.error .invalidArgument`. -/
theorem invoke_error_invalidArgument_unchecked (q : Query) (id now : Nat) (source : Uri)
    (args : Bytes) (loc : String) (h : checked q = false) :
    invoke q id now source args loc = .error .invalidArgument := by
  simp [invoke, stub_unchecked q h]

/-- Accepted `FindServices` invocations target resource `1` with TTL scaled to microseconds. -/
theorem invoke_ok_find (q : Query) (id now : Nat) (source : Uri) (args : Bytes) (loc : String)
    (hs : stub q = none) (hm : q.method = .find) :
    invoke q id now source args loc =
      .ok (Rpc.drive (Rpc.beginCall 0 id now
        { method := ⟨q.site.host.val, 1, 1, 3, 1⟩, source, micros := q.ttl.toNat * 1000,
          payload := some args, localAuthority := loc }) 0 now (.submit .ok)) := by
  simp [invoke, hs, hm]

/-- Accepted `GetServiceTopics` invocations target resource `2` with TTL scaled to microseconds. -/
theorem invoke_ok_topics (q : Query) (id now : Nat) (source : Uri) (args : Bytes) (loc : String)
    (hs : stub q = none) (hm : q.method = .topics) :
    invoke q id now source args loc =
      .ok (Rpc.drive (Rpc.beginCall 0 id now
        { method := ⟨q.site.host.val, 1, 1, 3, 2⟩, source, micros := q.ttl.toNat * 1000,
          payload := some args, localAuthority := loc }) 0 now (.submit .ok)) := by
  simp [invoke, hs, hm]

-- 4. committed

/-- A pre-dispatch `.error c` commits immediately as `Delivery.ofUCode c`. -/
theorem committed_error (c : UCode) :
    committed (.error c) = some (Rpc.Delivery.ofUCode c) := rfl

/-- An `.ok` slot whose terminal outcome is `.delivered d` commits `some d`. -/
theorem committed_ok_delivered (s : Rpc.Slot) (d : Rpc.Delivery)
    (h : s.outcome = some (.delivered d)) :
    committed (.ok s) = some d := by
  simp [committed, h]

/-- An `.ok` slot with outcome `.abandoned` commits `none`. -/
theorem committed_ok_abandoned (s : Rpc.Slot) (h : s.outcome = some .abandoned) :
    committed (.ok s) = none := by
  simp [committed, h]

/-- An `.ok` slot with no outcome yet commits `none`. -/
theorem committed_ok_none (s : Rpc.Slot) (h : s.outcome = none) :
    committed (.ok s) = none := by
  simp [committed, h]

/-- Complete characterization of when `committed` yields a delivery. -/
theorem committed_eq_some_iff (call : Except UCode Rpc.Slot) (d : Rpc.Delivery) :
    committed call = some d ↔
      (∃ c, call = .error c ∧ d = Rpc.Delivery.ofUCode c) ∨
      (∃ s, call = .ok s ∧ s.outcome = some (.delivered d)) := by
  cases call with
  | error c =>
    simp [committed, eq_comm]
  | ok s =>
    cases ho : s.outcome with
    | none => simp [committed, ho]
    | some e =>
      cases e with
      | delivered d' => simp [committed, ho, eq_comm]
      | abandoned => simp [committed, ho]

-- 5. assessable

/-- Every topic item is unconditionally assessable regardless of service policy. -/
theorem assessable_topic_always_true (q : Query) (t : Topic) :
    assessable q (.topic t) = true := rfl

/-- A service whose policy evaluates to `.unavailable` is not assessable. -/
theorem assessable_service_unavailable_false (q : Query) (u : Uri)
    (h : q.policy (exportKey q.site.host u) = .unavailable) :
    assessable q (.service u) = false := by
  simp [assessable, h]

/-- A service whose policy evaluates to `.visible` is assessable. -/
theorem assessable_service_visible_true (q : Query) (u : Uri)
    (h : q.policy (exportKey q.site.host u) = .visible) :
    assessable q (.service u) = true := by
  simp [assessable, h]

/-- A service whose policy evaluates to `.restricted` is still assessable. -/
theorem assessable_service_restricted_true (q : Query) (u : Uri)
    (h : q.policy (exportKey q.site.host u) = .restricted) :
    assessable q (.service u) = true := by
  simp [assessable, h]

-- 6. allowed

/-- An unauthorized query (`q.permitted = false`) disallows every item. -/
theorem allowed_false_of_not_permitted (q : Query) (x : Item) (h : q.permitted = false) :
    allowed q x = false := by
  simp [allowed, h]

/-- A service item whose policy is not `.visible` is disallowed. -/
theorem allowed_service_false_of_nonvisible (q : Query) (u : Uri)
    (h : q.policy (exportKey q.site.host u) ≠ .visible) :
    allowed q (.service u) = false := by
  simp [allowed, h]

/-- A topic whose qualified URI appears in `q.hidden` is disallowed. -/
theorem allowed_topic_false_of_hidden (q : Query) (t : Topic)
    (h : exportKey q.site.host t.uri ∈ q.hidden.map (exportKey q.site.host)) :
    allowed q (.topic t) = false := by
  simp [allowed, h]

/-- Lower trust than the winning declaration permits is denied. -/
theorem allowed_topic_false_of_low_level (q : Query) (t : Topic)
    (h : t.permission.getD q.maxLevel < q.level) :
    allowed q (.topic t) = false := by
  have bad : ¬(q.level ≤ t.permission.getD q.maxLevel) := fun le => Nat.not_lt.mpr le h
  simp [allowed, bad]

/-- A declaration above the deployment ceiling never falls back to absence. -/
theorem invalid_declaration (q : Query) (t : Topic)
    (h : q.maxLevel < t.permission.getD q.maxLevel) :
    allowed q (.topic t) = false := by
  simp [allowed]
  intros
  omega

/-- Exact permission boundary: a permitted, unhidden topic with `q.level = permission` is
allowed. -/
theorem allowed_topic_true_at_exact_level (q : Query) (t : Topic) (hp : q.permitted = true)
    (hh : exportKey q.site.host t.uri ∉ q.hidden.map (exportKey q.site.host))
    (hl : q.level = t.permission.getD q.maxLevel) (hv : q.level ≤ q.maxLevel) :
    allowed q (.topic t) = true := by
  simp [allowed, hp, hh, ← hl, hv]

-- 7. grantsValid

/-- An empty level path is grant-valid whenever the query does not ascend. -/
theorem grantsValid_nil_of_nonascending (q : Query) (now deadline : Nat) (site : Site)
    (h : ascends q = false) :
    grantsValid q now deadline site [] = true := by
  simp [grantsValid, h]

/-- An empty level path is grant-valid at a root site (`site.parent = none`). -/
theorem grantsValid_nil_of_root (q : Query) (now deadline : Nat) (site : Site)
    (h : site.parent = none) :
    grantsValid q now deadline site [] = true := by
  simp [grantsValid, h]

/-- An ascending query at a non-root site rejects an empty level path. -/
theorem grantsValid_nil_false_of_ascending_nonroot (q : Query) (now deadline : Nat)
    (site : Site) (p : Host) (ha : ascends q = true) (hp : site.parent = some p) :
    grantsValid q now deadline site [] = false := by
  simp [grantsValid, ha, hp]

/-- A hop lacking `fullScope` authorization fails `grantsValid`. -/
theorem grantsValid_cons_false_of_not_fullScope (q : Query) (now deadline : Nat)
    (site : Site) (l : Level) (ls : List Level) (h : l.auth.fullScope = false) :
    grantsValid q now deadline site (l :: ls) = false := by
  simp [grantsValid, h]

/-- A hop whose grant creation timestamp exceeds `now` fails `grantsValid`. -/
theorem grantsValid_cons_false_of_created_gt_now (q : Query) (now deadline : Nat)
    (site : Site) (l : Level) (ls : List Level) (h : now < l.auth.request.created) :
    grantsValid q now deadline site (l :: ls) = false := by
  have hle : ¬l.auth.request.created ≤ now := by omega
  simp [grantsValid, hle]

/-- A hop whose assurance, parent identity, creation boundary (`≤ now`), exact issued grant, and
recursive tail all hold satisfies `grantsValid`. -/
theorem grantsValid_cons_true (q : Query) (now deadline : Nat) (site : Site) (l : Level)
    (ls : List Level) (hfs : l.auth.fullScope = true) (hpar : l.auth.request.parent = l.site.host)
    (hcr : l.auth.request.created ≤ now)
    (hiss : issue q site l.auth.request.created deadline = some l.auth.request)
    (htail : grantsValid q now (l.auth.request.created + l.auth.request.granted) l.site ls = true) :
    grantsValid q now deadline site (l :: ls) = true := by
  simp [grantsValid, hfs, hpar, hcr, hiss, htail]

-- 8. refreshEligible

/-- Identical entries in the same slot are always refresh-eligible. -/
theorem refreshEligible_refl (e : Entry) : refreshEligible e e = true := by
  simp [refreshEligible]

/-- Same-slot replacement succeeds at equal priority with strictly newer `updateSeq` and
non-regressing `origin` (including exact equality `e.origin = f.origin`). -/
theorem refreshEligible_same_slot_newer (e f : Entry) (hp : f.provenance = e.provenance)
    (hw : f.writer = e.writer) (hb : f.branchPriority = e.branchPriority)
    (hs : e.updateSeq < f.updateSeq) (ho : e.origin ≤ f.origin) :
    refreshEligible e f = true := by
  simp [refreshEligible, hp, hw, hb, hs, ho]

/-- Priority drift within the same `(provenance, writer)` slot is rejected. -/
theorem refreshEligible_same_slot_priority_drift_false (e f : Entry)
    (hp : f.provenance = e.provenance) (hw : f.writer = e.writer)
    (hb : f.branchPriority ≠ e.branchPriority) :
    refreshEligible e f = false := by
  simp [refreshEligible, hp, hw, hb]

/-- A distinct same-slot entry whose `updateSeq` is not strictly greater (`≤`) is rejected. -/
theorem refreshEligible_same_slot_seq_not_gt_false (e f : Entry)
    (hp : f.provenance = e.provenance) (hw : f.writer = e.writer)
    (hne : e ≠ f) (hs : f.updateSeq ≤ e.updateSeq) :
    refreshEligible e f = false := by
  have hlt : ¬e.updateSeq < f.updateSeq := by omega
  simp [refreshEligible, hp, hw, hne, hlt]

/-- A distinct same-slot entry whose `origin` regresses (`f.origin < e.origin`) is rejected. -/
theorem refreshEligible_same_slot_origin_regressed_false (e f : Entry)
    (hp : f.provenance = e.provenance) (hw : f.writer = e.writer)
    (hne : e ≠ f) (ho : f.origin < e.origin) :
    refreshEligible e f = false := by
  have hle : ¬e.origin ≤ f.origin := by omega
  simp [refreshEligible, hp, hw, hne, hle]

/-- Across distinct `(provenance, writer)` slots, `refreshEligible` delegates to
`writerOutranks`. -/
theorem refreshEligible_diff_slot (e f : Entry)
    (h : f.provenance ≠ e.provenance ∨ f.writer ≠ e.writer) :
    refreshEligible e f = f.writerOutranks e := by
  rcases h with hp | hw
  · simp [refreshEligible, hp]
  · simp [refreshEligible, hw]

-- 9. renewalEntry

/-- A branch renewal with in-branch provenance and valid local key yields its contextual entry. -/
theorem renewalEntry_branch_some (q : Query) (now budget : Nat) (e : Entry)
    (hb : e.provenance.inBranch = true) (hl : localKey e = true) :
    renewalEntry q now budget (.branch e) = some (inContext q q.site e) := by
  simp [renewalEntry, hb, hl]

/-- A branch renewal with parent-derived provenance (`inBranch = false`) is rejected. -/
theorem renewalEntry_branch_none_not_inBranch (q : Query) (now budget : Nat) (e : Entry)
    (hb : e.provenance.inBranch = false) :
    renewalEntry q now budget (.branch e) = none := by
  simp [renewalEntry, hb]

/-- A branch renewal failing `localKey` is rejected. -/
theorem renewalEntry_branch_none_not_localKey (q : Query) (now budget : Nat) (e : Entry)
    (hl : localKey e = false) :
    renewalEntry q now budget (.branch e) = none := by
  simp [renewalEntry, hl]

/-- A fully assured, timely, qualified `.parentFresh` upstream renewal narrows `untilMs` to the
earlier of its existing bound and `e.origin + auth.request.granted`. -/
theorem renewalEntry_upstream_some (q : Query) (now budget : Nat) (auth : Assurance) (e : Entry)
    (hfs : auth.fullScope = true) (hiss : issue q q.site now (now + budget) = some auth.request)
    (hp : e.provenance = .parentFresh) (ho1 : auth.request.created ≤ e.origin)
    (ho2 : e.origin ≤ e.received) (hr : e.received = now) (hk : e.key.host ≠ "") :
    renewalEntry q now budget (.upstream auth e) =
      some { e with untilMs := earlier e.untilMs (some (e.origin + auth.request.granted)) } := by
  have ho2' : e.origin ≤ now := hr ▸ ho2
  simp [renewalEntry, hfs, hiss, hp, ho1, ho2', hr, hk]

/-- An upstream renewal without `fullScope` assurance is rejected. -/
theorem renewalEntry_upstream_none_not_fullScope (q : Query) (now budget : Nat)
    (auth : Assurance) (e : Entry) (hfs : auth.fullScope = false) :
    renewalEntry q now budget (.upstream auth e) = none := by
  simp [renewalEntry, hfs]

/-- An upstream renewal whose provenance is not `.parentFresh` is rejected. -/
theorem renewalEntry_upstream_none_wrong_provenance (q : Query) (now budget : Nat)
    (auth : Assurance) (e : Entry) (hp : e.provenance ≠ .parentFresh) :
    renewalEntry q now budget (.upstream auth e) = none := by
  simp [renewalEntry, hp]

/-- An upstream renewal with an unqualified empty host is rejected. -/
theorem renewalEntry_upstream_none_empty_host (q : Query) (now budget : Nat)
    (auth : Assurance) (e : Entry) (hk : e.key.host = "") :
    renewalEntry q now budget (.upstream auth e) = none := by
  simp [renewalEntry, hk]

-- 10. source

/-- An already emittable entry is returned directly by `source` without calling `refresh`. -/
theorem source_keeps_when_emittable (refresh : Entry → Option Renewal) (q : Query)
    (now budget : Nat) (pool : List Entry) (e : Entry) (i : Item) (h : emit now e = some i) :
    source refresh q now budget pool e = e := by
  simp [source, h]

/-- At zero dispatch budget (`budget = 0`), `source` retains `e` without invoking `refresh`. -/
theorem source_keeps_when_zero_budget (refresh : Entry → Option Renewal) (q : Query)
    (now : Nat) (pool : List Entry) (e : Entry) :
    source refresh q now 0 pool e = e := by
  simp [source]

/-- When `refresh e = none`, `source` retains the original entry `e`. -/
theorem source_keeps_when_refresh_none (refresh : Entry → Option Renewal) (q : Query)
    (now budget : Nat) (pool : List Entry) (e : Entry) (hr : refresh e = none) :
    source refresh q now budget pool e = e := by
  simp [source, hr]

/-- When `e` is unemittable, `0 < budget`, and `refresh`/`replacement` produce `f`, `source`
substitutes `f`. -/
theorem source_replaces_when_valid (refresh : Entry → Option Renewal) (q : Query)
    (now budget : Nat) (pool : List Entry) (e f : Entry) (r : Renewal)
    (hne : emit now e = none) (hb : 0 < budget) (hr : refresh e = some r)
    (hrep : replacement q now budget pool e r = some f) :
    source refresh q now budget pool e = f := by
  have hbz : budget ≠ 0 := by omega
  simp [source, hne, hbz, hr, hrep]

/-- When `replacement` rejects the supplied renewal, `source` retains `e`. -/
theorem source_keeps_when_replacement_rejected (refresh : Entry → Option Renewal) (q : Query)
    (now budget : Nat) (pool : List Entry) (e : Entry) (r : Renewal)
    (hr : refresh e = some r) (hrep : replacement q now budget pool e r = none) :
    source refresh q now budget pool e = e := by
  simp [source, hr, hrep]

-- 11. resolveWith (pins unpinned `.invalidArgument` + complete error precedence)

/-- Stage 1 invalid queries always fail `resolveWith` with `.error .invalidArgument`. -/
theorem resolveWith_invalid_error (refresh : Entry → Option Renewal) (q : Query) (now : Nat)
    (es : List Entry) (budget : Nat) (path : List Level) (hv : valid q = false) :
    resolveWith refresh q now es budget path = .error .invalidArgument := by
  simp [resolveWith, hv]

/-- Stage 2 unauthorized queries fail `resolveWith` with `.error .permissionDenied`. -/
theorem resolveWith_not_permitted_error (refresh : Entry → Option Renewal) (q : Query) (now : Nat)
    (es : List Entry) (budget : Nat) (path : List Level)
    (hv : valid q = true) (hp : q.permitted = false) :
    resolveWith refresh q now es budget path = .error .permissionDenied := by
  simp [resolveWith, hv, hp]

/-- An inconsistent local inventory at zero budget fails with `.error .deadlineExceeded`. -/
theorem resolveWith_inconsistent_deadlineExceeded (refresh : Entry → Option Renewal) (q : Query)
    (now : Nat) (es : List Entry) (path : List Level) (hv : valid q = true)
    (hp : q.permitted = true) (hc : consistent (inventory q q.site now es) = false) :
    resolveWith refresh q now es 0 path = .error .deadlineExceeded := by
  simp [resolveWith, hv, hp, hc]

/-- An inconsistent local inventory with positive budget fails with `.error .unavailable`. -/
theorem resolveWith_inconsistent_unavailable (refresh : Entry → Option Renewal) (q : Query)
    (now : Nat) (es : List Entry) (budget : Nat) (path : List Level) (hv : valid q = true)
    (hp : q.permitted = true) (hb : 0 < budget)
    (hc : consistent (inventory q q.site now es) = false) :
    resolveWith refresh q now es budget path = .error .unavailable := by
  have hbz : budget ≠ 0 := by omega
  simp [resolveWith, hv, hp, hbz, hc]

/-- A valid, permitted, path-valid, consistent query with no winners returns `.error .notFound`. -/
theorem resolveWith_notFound (refresh : Entry → Option Renewal) (q : Query) (now : Nat)
    (es : List Entry) (budget : Nat) (path : List Level) (hv : valid q = true)
    (hp : q.permitted = true) (hpv : pathValid q now (now + budget) q.site path = true)
    (hc : consistent (inventory q q.site now es) = true) (hw : select q now es path = []) :
    resolveWith refresh q now es budget path = .error .notFound := by
  simp [resolveWith, hv, hp, hpv, hc, hw]

-- 12. reexport

/-- Any non-current registry row yields `none` under `reexport`. -/
theorem reexport_none_when_not_current (now : Nat) (r : Row) (h : current now r = false) :
    reexport now r = none := by
  simp [reexport, h]

/-- An unlimited live row (`expires = none`, `ttl = 0`, `invoked ≤ now`) re-exports unchanged. -/
theorem reexport_unlimited_some (now : Nat) (r : Row) (hinv : r.invoked ≤ now)
    (hexp : r.expires = none) (httl : r.info.ttl = 0) :
    reexport now r = some r.info := by
  simp [reexport, current, limit, earlier, exportTopic, hinv, hexp, httl]

/-- Exact outer-expiry boundary: at or past `r.expires = some stop`, `reexport` returns `none`. -/
theorem reexport_none_at_outer_expiry (now stop : Nat) (r : Row)
    (hexp : r.expires = some stop) (hge : stop ≤ now) :
    reexport now r = none := by
  have hlt : ¬now < stop := by omega
  simp [reexport, current, hexp, hlt]

/-- A finite row with less than one whole second remaining (`stop - now < 1000`) is withheld. -/
theorem reexport_finite_subsecond_none (now stop : Nat) (r : Row)
    (hb : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (hsub : stop - now < 1000) :
    reexport now r = none := by
  have hdiv : (stop - now) / 1000 = 0 := Nat.div_eq_of_lt hsub
  cases hc : current now r with
  | false => simp [reexport, hc]
  | true =>
    simp only [reexport, hc, ↓reduceIte, hb, exportTopic, hdiv]
    split <;> simp

/-- Every successful finite `reexport` requires `current now r = true`, positive re-exported TTL,
and never extends past the combined expiry bound. -/
theorem reexport_finite_some_bounds (now stop : Nat) (r : Row) (u : Topic)
    (hb : earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000)) = some stop)
    (h : reexport now r = some u) :
    current now r = true ∧ 0 < u.ttl.toNat ∧ now + u.ttl.toNat * 1000 ≤ stop := by
  cases hc : current now r with
  | false => simp [reexport, hc] at h
  | true =>
    simp only [reexport, hc, ↓reduceIte, hb] at h
    obtain ⟨hpos, hbound⟩ := reexport_bound now stop r.info u h
    exact ⟨rfl, hpos, hbound⟩

-- 13. Writer.kind

/-- A direct child writer maps to `.childReplicated` provenance. -/
theorem writer_kind_directChild (w : Writer) (h : w.directChild = true) :
    Writer.kind w = .childReplicated := by
  simp [Writer.kind, h]

/-- A non-child writer maps to `.directGrantee` provenance. -/
theorem writer_kind_grantee (w : Writer) (h : w.directChild = false) :
    Writer.kind w = .directGrantee := by
  simp [Writer.kind, h]

/-- Every writer's provenance belongs to the local branch (`inBranch = true`). -/
theorem writer_kind_inBranch (w : Writer) : (Writer.kind w).inBranch = true := by
  cases h : w.directChild <;> simp [Writer.kind, h, Provenance.inBranch]

/-- Neither remote writer role can ever produce `.localAuth` provenance. -/
theorem writer_kind_ne_localAuth (w : Writer) : Writer.kind w ≠ .localAuth := by
  cases h : w.directChild <;> simp [Writer.kind, h]

-- 14. Entry.asRow

/-- Service entries have no sendable topic row representation (`Entry.asRow = none`). -/
theorem asRow_service_none (e : Entry) (u : Uri) (h : e.item = .service u) :
    Entry.asRow e = none := by
  simp [Entry.asRow, h]

/-- Topic entries convert to rows carrying writer, topic, origin, `metadataUntil`, and
provenance. -/
theorem asRow_topic_some (e : Entry) (t : Topic) (h : e.item = .topic t) :
    Entry.asRow e = some ⟨e.writer, t, e.origin, e.metadataUntil, e.provenance⟩ := by
  simp [Entry.asRow, h]

/-- `Entry.asRow` returns `none` if and only if the entry holds a `.service`. -/
theorem asRow_eq_none_iff (e : Entry) :
    Entry.asRow e = none ↔ ∃ u, e.item = .service u := by
  cases hi : e.item with
  | service u => simp [Entry.asRow, hi]
  | topic t => simp [Entry.asRow, hi]

/-- Every successful `Entry.asRow` preserves writer, origin, expiry horizon, and provenance. -/
theorem asRow_preserves_fields (e : Entry) (r : Row) (h : Entry.asRow e = some r) :
    r.child = e.writer ∧ r.invoked = e.origin ∧
      r.expires = e.metadataUntil ∧ r.provenance = e.provenance := by
  cases hi : e.item with
  | service u => simp [Entry.asRow, hi] at h
  | topic t =>
    simp [Entry.asRow, hi] at h
    subst r
    exact ⟨rfl, rfl, rfl, rfl⟩

-- 15. validateBatch (pins BOTH unpinned `.invalidArgument` and `.permissionDenied`)

/-- An empty write batch fails validation with `some .invalidArgument`. -/
theorem validateBatch_empty_invalidArgument (s : Registry) (w : Writer) (del : Bool) :
    validateBatch s w del [] = some .invalidArgument := by
  simp [validateBatch]

/-- A batch containing any invalid write fails validation with `some .invalidArgument`. -/
theorem validateBatch_bad_write_invalidArgument (s : Registry) (w : Writer) (del : Bool)
    (xs : List Write) (h : xs.all (Write.valid w del) = false) :
    validateBatch s w del xs = some .invalidArgument := by
  simp [validateBatch, h]

/-- A batch with duplicate canonical keys fails validation with `some .invalidArgument`. -/
theorem validateBatch_dup_keys_invalidArgument (s : Registry) (w : Writer) (del : Bool)
    (xs : List Write) (h : ¬(xs.map fun x => exportKey s.site.host x.key).Nodup) :
    validateBatch s w del xs = some .invalidArgument := by
  simp [validateBatch, h]

/-- A syntactically valid batch from a writer with neither `directChild` nor `grant` fails with
`some .permissionDenied`. -/
theorem validateBatch_no_grant_permissionDenied (s : Registry) (w : Writer) (del : Bool)
    (xs : List Write) (hne : xs ≠ []) (hv : xs.all (Write.valid w del) = true)
    (hnd : (xs.map fun x => exportKey s.site.host x.key).Nodup)
    (hdc : w.directChild = false) (hg : w.grant = false) :
    validateBatch s w del xs = some .permissionDenied := by
  have he : xs.isEmpty = false := by cases xs <;> simp_all
  simp [validateBatch, he, hv, hnd, hdc, hg]

/-- A syntactically valid batch targeting an unauthorized host fails with
`some .permissionDenied`. -/
theorem validateBatch_unauthorized_host_permissionDenied (s : Registry) (w : Writer) (del : Bool)
    (xs : List Write) (hne : xs ≠ []) (hv : xs.all (Write.valid w del) = true)
    (hnd : (xs.map fun x => exportKey s.site.host x.key).Nodup)
    (hauth : ((xs.map fun x => exportKey s.site.host x.key).all fun k =>
      w.authorities.contains k.host ||
        (!w.directChild && k.host == s.site.host.val && w.authorities.contains "")) = false) :
    validateBatch s w del xs = some .permissionDenied := by
  have he : xs.isEmpty = false := by cases xs <;> simp_all
  simp only [validateBatch, he, hv, hnd, hauth, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_true, Bool.false_eq_true, decide_true, ↓reduceIte]

/-- A non-empty, valid, duplicate-free batch from an authorized writer passes `validateBatch`. -/
theorem validateBatch_ok (s : Registry) (w : Writer) (del : Bool) (xs : List Write)
    (hne : xs ≠ []) (hv : xs.all (Write.valid w del) = true)
    (hnd : (xs.map fun x => exportKey s.site.host x.key).Nodup)
    (hrole : w.directChild = true ∨ w.grant = true)
    (hauth : ∀ x ∈ xs, (exportKey s.site.host x.key).host ∈ w.authorities) :
    validateBatch s w del xs = none := by
  have he : xs.isEmpty = false := by cases xs <;> simp_all
  have hroleB : (w.directChild || w.grant) = true := by
    rcases hrole with h | h <;> simp [h]
  have hall : ((xs.map fun x => exportKey s.site.host x.key).all fun k =>
      w.authorities.contains k.host ||
        (!w.directChild && k.host == s.site.host.val && w.authorities.contains "")) = true := by
    rw [List.all_eq_true]
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    simp [hauth x hx]
  simp only [validateBatch, he, hv, hnd, hroleB, hall, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, decide_true, ↓reduceIte]

-- 16. propagateDelayed (pins unpinned `.permissionDenied` + complete dispatch)

/-- A non-`directChild` writer is rejected by `propagateDelayed` with `.error .permissionDenied`
and leaves the parent registry unchanged. -/
theorem propagateDelayed_not_directChild_permissionDenied (w : Writer) (calcNow recv : Nat)
    (bound : Option Nat) (parent : Registry) (d : Delta) (h : w.directChild = false) :
    propagateDelayed w calcNow bound recv parent d = (.error .permissionDenied, parent) := by
  simp [propagateDelayed, h]

/-- When `delayedPayload` withholds a `.put` row, `propagateDelayed` returns
`.error .deadlineExceeded` and leaves `parent` unchanged. -/
theorem propagateDelayed_put_none_deadlineExceeded (w : Writer) (calcNow recv : Nat)
    (bound : Option Nat) (parent : Registry) (row : Row)
    (hdc : w.directChild = true) (hpay : delayedPayload calcNow bound recv row = none) :
    propagateDelayed w calcNow bound recv parent (.put row) =
      (.error .deadlineExceeded, parent) := by
  simp [propagateDelayed, hdc, hpay]

/-- For a direct child, `propagateDelayed` on `.remove k` delegates to atomic `replicate` with
`ttl = some 0`. -/
theorem propagateDelayed_remove_replicates (w : Writer) (calcNow recv : Nat)
    (bound : Option Nat) (parent : Registry) (k : Uri) (hdc : w.directChild = true) :
    propagateDelayed w calcNow bound recv parent (.remove k) =
      replicate true w recv (some 0) [⟨k, none⟩] parent := by
  simp [propagateDelayed, hdc]

/-- For a direct child with an admissible delayed payload `t`, `propagateDelayed` replicates `t`
with `none` batch TTL when `t.ttl = 0` and `some t.ttl` otherwise. -/
theorem propagateDelayed_put_some_replicates (w : Writer) (calcNow recv : Nat)
    (bound : Option Nat) (parent : Registry) (row : Row) (t : Topic)
    (hdc : w.directChild = true) (hpay : delayedPayload calcNow bound recv row = some t) :
    propagateDelayed w calcNow bound recv parent (.put row) =
      replicate true w recv (if t.ttl == 0 then none else some t.ttl) [.put t] parent := by
  simp [propagateDelayed, hdc, hpay]

-- 17. resync

/-- When unchanged, strictly before `s.next q.child`, and not in `s.refetch`, `resync` is a
no-op. -/
theorem resync_skipped_before_due (q : Sync) (now : Nat) (s : Registry) (r : Refresh)
    (hdue : now < s.next q.child) (hno : (q.child, q.pattern) ∉ s.refetch) :
    resync false q now s r = s := by
  have hge : ¬s.next q.child ≤ now := by omega
  simp [resync, hge, hno]

/-- Exact due boundary (`now = s.next q.child`): `resync` runs `reconcile` and advances
`next q.child` by `s.frequency`. -/
theorem resync_runs_at_exact_due (changed : Bool) (q : Sync) (s : Registry) (r : Refresh) :
    resync changed q (s.next q.child) s r =
      reconcile q (s.next q.child)
        { s with next := fun i =>
            if i == q.child then s.next q.child + s.frequency else s.next i } r := by
  simp [resync]

/-- With `changed = true`, `resync` runs `reconcile` even before `s.next q.child`. -/
theorem resync_runs_on_changed (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    resync true q now s r =
      reconcile q now
        { s with next := fun i => if i == q.child then now + s.frequency else s.next i } r := by
  simp [resync]

/-- When `(q.child, q.pattern)` is queued in `s.refetch`, `resync` runs `reconcile` even before
`s.next q.child`. -/
theorem resync_runs_on_refetch (changed : Bool) (q : Sync) (now : Nat) (s : Registry)
    (r : Refresh) (href : (q.child, q.pattern) ∈ s.refetch) :
    resync changed q now s r =
      reconcile q now
        { s with next := fun i => if i == q.child then now + s.frequency else s.next i } r := by
  simp [resync, href]

/-! ## Event order separated from the deadline clock -/

/-- A forward or equal reading is exactly `visit`. -/
theorem visitClocked_forward (clock : SearchClock) (s : Search) (now : Nat) (e : Hop)
    (fwd : s.now ≤ now) : visitClocked clock s (some now) e = visit s now e := by
  have nb : ¬ now < s.now := by omega
  cases hr : s.result with
  | none => simp [visitClocked, hr, nb]
  | some r => simp [visitClocked, visit, hr]

/-- A failed read expires the pending search exactly as `visitTimed` does. -/
theorem visitClocked_unreadable (clock : SearchClock) (s : Search) (e : Hop) :
    visitClocked clock s none e = visitTimed s none e := rfl

/-- A lawful backward step of a wall deadline clock processes the current event at the last
accepted instant; time in the search never moves backward. -/
theorem visitClocked_wall_backward (s : Search) (now : Nat) (e : Hop) (pending : s.result = none)
    (back : now < s.now) : visitClocked .wall s (some now) e = visit s s.now e := by
  simp [visitClocked, pending, back]

/-- A backward step of a receipt-anchored monotonic clock is a detected rollback, a failed
required time reading: the pending search expires with `DeadlineExceeded`. -/
theorem visitClocked_monotonic_rollback (s : Search) (now : Nat) (e : Hop)
    (pending : s.result = none) (back : now < s.now) :
    (visitClocked .monotonic s (some now) e).result = some (.error .deadlineExceeded) := by
  simp [visitClocked, pending, back, Search.stop]

/-- Regression: a current non-timeout parent failure arriving with a lawful backward wall
step (a pending branch, live parent grant, deadline not passed) is dropped by `visitTimed`,
which leaves the search unchanged, but finishes the search as `Unavailable` under
`visitClocked .wall`. -/
theorem visitClocked_wall_failure_not_dropped (s : Search) (now : Nat)
    (pending : s.result = none) (back : now < s.now) (branch : s.complete = false)
    (live : ¬ s.deadline < s.now) (grant : s.parentExpired s.now = false) :
    visitTimed s (some now) (.failure false) = s ∧
      (visitClocked .wall s (some now) (.failure false)).result = some (.error .unavailable) := by
  constructor
  · simp [visitTimed, visit, back]
  · simp [visitClocked, visit, pending, back, branch, live, grant, Search.stop]

/-- A remaining duration below one millisecond grants nothing: the dispatch is omitted. -/
theorem issueFine_sub_ms_omitted (q : Query) (site : Site) (nowFine deadlineFine unit : Nat)
    (short : deadlineFine - nowFine < unit) :
    issueFine q site nowFine deadlineFine unit = none := by
  have : (deadlineFine - nowFine) / unit = 0 := Nat.div_eq_of_lt short
  simp [issueFine, this]

/-- On whole-millisecond samples the pre-floor grant is the held `issue`. -/
theorem issueFine_whole_ms (q : Query) (site : Site) (now deadline unit : Nat) (pos : 0 < unit) :
    issueFine q site (now * unit) (deadline * unit) unit = issue q site now deadline := by
  have h1 : (deadline * unit - now * unit) / unit = deadline - now := by
    rw [← Nat.sub_mul, Nat.mul_div_cancel _ pos]
  have h2 : now * unit / unit = now := Nat.mul_div_cancel _ pos
  simp [issueFine, issue, h1, h2, pos, Nat.sub_pos_iff_lt]

/-- Pre-floor regression (`D = 10.0 ms`, creation at `9.6 ms`): subtracting the floored
timestamps grants one whole millisecond, while the grant computed before flooring omits the
dispatch. -/
theorem issueFine_prefloor_regression (q : Query) (site : Site) (p : Host)
    (up : ascends q = true) (parent : site.parent = some p) :
    issue q site 9 10 = some ⟨site.host, p, q.method, q.pattern, 9, 1⟩ ∧
      issueFine q site 9600 10000 1000 = none := by
  constructor
  · simp [issue, up, parent]
  · exact issueFine_sub_ms_omitted q site 9600 10000 1000 (by decide)

end UPProtocol.Execution.Discovery
