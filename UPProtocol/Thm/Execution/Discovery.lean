import UPProtocol.Spec.Execution.Discovery

/-!
# Complete search and child-scoped reconciliation

## Main theorems
`unique_keys` and `key_membership` establish set semantics. `no_partial_return` protects
the root barrier. Concrete traces distinguish cache and replication policies.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:89-116,139,167-182
* up-l3/udiscovery/v3/service.adoc:48-158,185-250,278-350
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

/-- The first occurrence survives and no URI occurs twice in the projection. -/
theorem unique_keys (xs : List Item) : ((unique xs).map Item.key).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique, List.map_cons, List.nodup_cons]
    constructor
    · simp
    · have h := List.Pairwise.filter (fun u => u != x.key) ih
      rw [List.filter_map] at h
      exact h

/-- Merging conflicting metadata preserves exactly the union of URI keys. -/
theorem key_membership (xs : List Item) (k : Uri) :
    k ∈ (unique xs).map Item.key ↔ k ∈ xs.map Item.key := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique, List.map_cons, List.mem_cons]
    by_cases h : k = x.key
    · simp [h]
    · have e := List.filter_map (l := unique xs) (f := Item.key) (p := (· != x.key))
      simp only [Function.comp_def] at e
      rw [← e]
      simp [h, ih]

/-- Service-level misses are exactly empty live pattern selections after validation and access. -/
theorem not_found_iff (q : Query) (now : Nat) (es : List Entry)
    (ok : valid q = true) (access : q.permitted = true) :
    resolve q (select q now es) = .error .notFound ↔
      ∀ e ∈ es, fresh now e = true → matchesItem q e.item = false := by
  have empty (xs : List Item) : unique xs = [] ↔ xs = [] := by cases xs <;> simp [unique]
  have miss (xs : List Item) : resolve q xs = .error .notFound ↔ xs = [] := by
    simp [resolve, ok, access]
    split <;> simp_all
  rw [miss, select, empty]
  simp [List.filter_eq_nil_iff]
  grind

/-- Any successful result consists entirely of permitted records. -/
theorem authorized (q : Query) (xs ys : List Item) (h : resolve q xs = .data ys) :
    ∀ y ∈ ys, allowed q y = true := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact List.all_eq_true.mp (by assumption)

/-- Permission denial cannot disclose any result, even on a miss. -/
theorem denial (q : Query) (xs : List Item) (ok : valid q = true)
    (no : q.permitted = false) : resolve q xs = .error .permissionDenied := by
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

/-- All other errors preserve the exact cache and record the failure. -/
theorem failure_logged (q : Sync) (now : Nat) (s : Registry) (c : UCode)
    (h : c ≠ .notFound) (b : Bool) :
    let t := reconcile b q now s (.failure c)
    t.rows = s.rows ∧ t.errors = c :: s.errors := by
  simp [reconcile, h]

/-- A child miss flushes precisely that child's matching rows. -/
theorem miss_scope (q : Sync) (now : Nat) (s : Registry) (x : Row) (b : Bool) :
    x ∈ (reconcile b q now s (.failure .notFound)).rows ↔ x ∈ s.rows ∧ owned q x = false := by
  simp [reconcile]

private def a : Topic := ⟨⟨"a", 1, 1, 1, 32768⟩, "A", "Event", 1, 3, 0⟩
private def b : Topic := { a with uri := { a.uri with resource := 32769 }, name := "B" }
private def q : Query := ⟨.topics, some ⟨"*", 1, 1, 1, 65535⟩, true, true, 1, 500⟩
private def child : Writer := ⟨7, "a", true, false⟩
private def row (t : Topic) : Row := ⟨7, t, 0, none⟩

/-- Arrival-based and transit-charged clocks disagree after 400 ms in flight. -/
theorem transit_changes_hit :
    fresh 501 (fromParent false 0 400 500 (.topic a)) = true ∧
    fresh 501 (fromParent true 0 400 500 (.topic a)) = false := by decide

/-- Deduplication alone leaves incompatible permissions when precedence changes. -/
theorem conflicting_metadata :
    let x := Item.topic a
    let y := Item.topic { a with permission := 2 }
    resolve q (unique [x, y]) = .data [x] ∧
    resolve q (unique [y, x]) = .error .permissionDenied := by decide

/-- Permission and absence overlap on the same otherwise valid query. -/
theorem denied_miss :
    valid q = true ∧ resolve { q with permitted := false } [] = .error .permissionDenied ∧
    resolve q [] = .error .notFound := by decide

/-- Outer lease can end while inner validity still advertises forever. -/
theorem inconsistent_lease :
    let xs := (replicate true child 0 (some 2) [a] []).2
    xs.map (·.info.ttl) = [0] ∧ xs.filter (current 2001) = [] ∧
    (exportTopic 1000 a (some 2000)).map Topic.ttl = some 1 := by decide

/-- Mixed deletion admits different effects even with the same error code. -/
theorem mixed_delete :
    (replicate true child 0 (some 0) [a, b] [row a]).2 = [row a] ∧
    (replicate false child 0 (some 0) [a, b] [row a]).2 = [] := by decide

/-- A partial refresh can preserve an omitted indefinite row. Snapshot replacement drops it. -/
theorem omitted_row :
    let s : Registry := { rows := [row a, row b] }
    let scope : Sync := ⟨7, { a.uri with resource := 65535 }⟩
    (reconcile false scope 0 s (.success [a])).rows = [row a, row b] ∧
    (reconcile true scope 0 s (.success [a])).rows = [row a] := by decide

/-- Defensive zero response survives beyond any positive producer horizon. -/
theorem defensive_zero :
    produced 1 0 = false ∧ fresh 5000000000 (fromParent false 0 0 0 (.topic a)) = true := by
  decide

/-- Parent failure defeats a live local hit without converting it to a definitive miss. -/
theorem incomplete_branch :
    let es := [fromParent false 0 0 500 (.topic a)]
    resolve q (select q 1 es) = .data [.topic a] ∧
    (visit (start q 0 es false) 1 .failure).result = some (.error .unavailable) := by
  decide

/-- Positive parent TTL caps residence under either origin, including service-only answers. -/
theorem residence_bound (charge : Bool) (sent received now : Nat) (ttl : UInt32)
    (i : Item) (positive : ttl.toNat ≠ 0)
    (hit : fresh now (fromParent charge sent received ttl i) = true) :
    received ≤ now ∧ now ≤ (if charge then sent else received) + ttl.toNat := by
  cases i with
  | service => simpa [fresh, fromParent, limit, positive, earlier] using hit
  | topic t =>
    by_cases zero : t.ttl.toNat = 0
    · simpa [fresh, fromParent, limit, positive, earlier, zero] using hit
    · have nz : t.ttl.toNat * 1000 ≠ 0 := by omega
      simp [fresh, fromParent, limit, positive, earlier, nz] at hit
      omega

/-- Under local-first precedence the first selected record is retained whole. -/
theorem first_wins (i : Item) (xs : List Item) : (unique (i :: xs)).head? = some i := by
  simp [unique]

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

/-- A complete child snapshot leaves no row of that slice absent from the response. -/
theorem snapshot_complete (query : Sync) (now : Nat) (s : Registry) (xs : List Topic)
    (x : Row) (mem : x ∈ (reconcile true query now s (.success xs)).rows)
    (inside : owned query x = true) : x.info ∈ xs := by
  simp [reconcile] at mem
  rcases mem with ⟨i, ⟨inList, _⟩, rfl⟩ | ⟨_, other⟩
  · exact inList
  · simp [inside] at other

end UPProtocol.Execution.Discovery
