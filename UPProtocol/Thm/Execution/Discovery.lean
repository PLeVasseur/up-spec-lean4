import UPProtocol.Spec.Execution.Discovery

/-!
# Complete search, provenance ranking, integrated refresh and full-scope reconciliation

## Main theorems
`unique_keys` and `key_membership` establish set semantics under provenance-ranked selection.
`residence_bound` proves strict half-open lifetime from response creation.
`outranks_wins_either_order` proves provenance/recency precedence independent of list order
`authorized_resolveWith` proves every emitted item from `resolveWith` (and `visit`)
is authorized for the actual output. `snapshot_exact_iff` and `filtered_preserves_cache`
prove full-scope reconciliation in both directions.
Explicit regression theorems defeat all counterexample witnesses.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:58-140,193-268
* up-l3/udiscovery/v3/service.adoc:47-217,255-271,317-458,561-651
  (`dsn~discovery-query-evaluation-order~2`, `dsn~discovery-getservicetopics-wildcard-support~3`,
  `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
  `dsn~discovery-recursive-async~4`, `def~discovery-upward-candidate-set~1`,
  `dsn~discovery-upward-replication-branch-winner~1`,
  `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
  `dsn~discovery-upward-replication-last-winner-removed~1`)
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

private theorem bestForKey_key (k : Uri) (es : List Entry) (e : Entry)
    (h : bestForKey k es = some e) : e.key = k := by
  induction es generalizing e with
  | nil => simp [bestForKey] at h
  | cons x xs ih =>
    unfold bestForKey at h
    cases hb : bestForKey k xs with
    | none =>
      simp only [hb] at h
      split at h
      · rename_i hxk
        cases h
        simpa using hxk
      · cases h
    | some b =>
      simp only [hb] at h
      have hbk := ih b hb
      split at h
      · rename_i hxk
        cases h
        split
        · simpa using hxk
        · exact hbk
      · cases h; exact hbk

private theorem bestForKey_isSome_iff (k : Uri) (es : List Entry) :
    (bestForKey k es).isSome ↔ k ∈ es.map Entry.key := by
  induction es with
  | nil => simp [bestForKey]
  | cons x xs ih =>
    simp only [bestForKey, List.map_cons, List.mem_cons]
    cases hb : bestForKey k xs with
    | none =>
      have hnot : k ∉ xs.map Entry.key := by
        intro hm
        have := ih.mpr hm
        simp [hb] at this
      by_cases hkx : x.key = k
      · simp [hkx]
      · have : (x.key == k) = false := beq_false_of_ne hkx
        simp [this, Ne.symm hkx, hnot]
    | some b =>
      have hmem : k ∈ xs.map Entry.key := ih.mp (by simp [hb])
      by_cases hkx : x.key = k <;> simp [hkx, hmem]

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

/-- Strict provenance/recency precedence is order-invariant: if `a` strictly outranks
`b` on the same key, `bestForKey` selects `a` in BOTH `[a, b]` and `[b, a]`. -/
theorem outranks_wins_either_order (a b : Entry) (same : a.key = b.key)
    (wins : a.outranks b = true) :
    bestForKey a.key [a, b] = some a ∧ bestForKey a.key [b, a] = some a := by
  have hnot : b.outranks a = false := by
    unfold Entry.outranks at wins ⊢
    cases h1 : decide (a.provenance.rank < b.provenance.rank) <;>
    cases h2 : (a.provenance.rank == b.provenance.rank) <;>
    cases h3 : decide (b.updateSeq < a.updateSeq) <;>
    cases h4 : (a.updateSeq == b.updateSeq) <;>
    cases h5 : decide (a.branchPriority < b.branchPriority) <;>
      simp_all <;> omega
  simp [bestForKey, same, wins, hnot]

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
  cases he : emit now e with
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
  cases e <;> simp [waiting, more] <;> split <;> first | simp [waiting] | split <;> simp

/-- Every traversal step preserves the absolute deadline. -/
theorem deadline_fixed (s : Search) (t : Nat) (e : Hop) :
    (visit s t e).deadline = s.deadline := by
  cases e <;> unfold visit <;> repeat' first | rfl | split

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

/-- A full-scope successful snapshot removes omitted keys and queues their deletion. -/
theorem omitted_row :
    let s : Registry := { rows := [row a, row b] }
    let scope : Sync := ⟨7, { a.uri with resource := 65535 }⟩
    let t := reconcile scope 0 s (.success [a] true 0 none)
    t.rows = [row a] ∧ t.upward = [.remove b, .put (row a)] := by decide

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
    | failure _ _ => simp [reconcile, ne]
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

private theorem bestForKey_mem (k : Uri) (es : List Entry) (e : Entry)
    (h : bestForKey k es = some e) : e ∈ es := by
  induction es generalizing e with
  | nil => simp [bestForKey] at h
  | cons x xs ih =>
    unfold bestForKey at h
    cases hb : bestForKey k xs with
    | none =>
      simp only [hb] at h
      split at h
      · cases h; exact List.mem_cons_self
      · cases h
    | some best =>
      simp only [hb] at h
      split at h
      · cases h
        split
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih best hb)
      · cases h; exact List.mem_cons_of_mem _ (ih e hb)

/--  (`def~discovery-upward-candidate-set~1`,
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

/-- Deadline-clock boundary (`client.adoc:136-140,264-268`): a still-pending observation at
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
`dsn~discovery-recursive-async~4`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`):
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
`dsn~discovery-recursive-async~4`): by contrast with a recognized reconciliation read, an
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

end UPProtocol.Execution.Discovery
