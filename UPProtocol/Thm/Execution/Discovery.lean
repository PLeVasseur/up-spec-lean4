import UPProtocol.Spec.Execution.Discovery

/-!
# Complete search and child-scoped reconciliation

## Main theorems
`unique_keys` and `key_membership` establish set semantics. `no_partial_return` protects
the root barrier. Concrete traces distinguish cache and replication policies.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:57-139,162-212
* up-l3/udiscovery/v3/service.adoc:48-174,201-282,315-393
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

/-- The first occurrence survives and no URI occurs twice in the projection. -/
theorem unique_keys (xs : List Entry) : ((unique xs).map Entry.key).Nodup := by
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
theorem key_membership (xs : List Entry) (k : Uri) :
    k ∈ (unique xs).map Entry.key ↔ k ∈ xs.map Entry.key := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique, List.map_cons, List.mem_cons]
    by_cases h : k = x.key
    · simp [h]
    · have e := List.filter_map (l := unique xs) (f := Entry.key) (p := (· != x.key))
      simp only [Function.comp_def] at e
      rw [← e]
      simp [h, ih]

/-- NotFound requires a completed search with no matching live entry. -/
theorem not_found_iff (q : Query) (now : Nat) (es : List Entry)
    (ok : valid q = true) (access : q.permitted = true) :
    resolve q now (select q now es) = .error .notFound ↔
      ∀ e ∈ es, fresh now e = true → matchesItem q e.item = false := by
  have empty (xs : List Entry) : unique xs = [] ↔ xs = [] := by cases xs <;> simp [unique]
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

/-- Every successful result comes from an authorized complete entry. -/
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

/-- Narrowing validity changes no authorization input. -/
theorem authorized (q : Query) (now : Nat) (xs : List Entry) (ys : List Item)
    (h : resolve q now xs = .data ys) (y : Item) (mem : y ∈ ys) : allowed q y := by
  obtain ⟨x, _, visible, sent⟩ := origin q now xs ys h y mem
  cases e : x.item with
  | service => simp [emit, e] at sent; simpa [e, sent] using visible
  | topic t =>
    cases b : x.metadataUntil with
    | none => simp [emit, e, b, exportTopic] at sent; simpa [e, sent] using visible
    | some n =>
      simp [emit, e, b, exportTopic] at sent
      split at sent <;> obtain ⟨u, ⟨_, rfl⟩, rfl⟩ := sent <;> rw [e] at visible <;>
        exact visible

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

/-- All other errors preserve the exact cache and record the failure. -/
theorem failure_logged (q : Sync) (now : Nat) (s : Registry) (c : UCode)
    (h : c ≠ .notFound) :
    let t := reconcile q now s (.failure c)
    t.rows = s.rows ∧ t.errors = c :: s.errors := by
  simp [reconcile, h]

/-- A child miss flushes precisely that child's matching rows. -/
theorem miss_scope (q : Sync) (now : Nat) (s : Registry) (x : Row) :
    x ∈ (reconcile q now s (.failure .notFound)).rows ↔ x ∈ s.rows ∧ owned q x = false := by
  simp [reconcile]

private def a : Topic :=
  ⟨⟨"a", 1, 1, 1, 32768⟩, 32768, "A", "Event", ["front"], some 1, 0⟩
private def b : Topic :=
  { a with uri := { a.uri with resource := 32769 }, id := 32769, name := "B" }
private def q : Query := ⟨.topics, some ⟨"*", 1, 1, 1, 65535⟩, true, true, 1, 500, []⟩
private def child : Writer := ⟨7, ["a"], true, false⟩
private def row (t : Topic) : Row := ⟨7, t, 0, none⟩

/-- Arrival-based and transit-charged clocks disagree after 400 ms in flight. -/
theorem transit_changes_hit :
    fresh 501 (fromParent false 0 400 500 (.topic a)) = true ∧
    fresh 501 (fromParent true 0 400 500 (.topic a)) = false := by decide

/-- A restricted live local copy wins over a more permissive parent. Other keys survive. -/
theorem nearest_authority :
    let x := fromParent false 0 0 500 (.topic { a with permission := some 2 })
    let y := fromParent false 0 0 500 (.topic a)
    let z := fromParent false 0 0 500 (.topic b)
    resolve q 0 (select q 0 [x, y]) = .error .permissionDenied ∧
    resolve q 0 (select q 0 [x, y, z]) = .data [.topic b] := by decide

/-- Authorization precedes absence on an otherwise valid query. -/
theorem denied_miss :
    valid q ∧ resolve { q with permitted := false } 0 [] = .error .permissionDenied ∧
    resolve q 0 [] = .error .notFound := by decide

/-- Outer lease can end while inner validity still advertises forever. -/
theorem replication_limit :
    let xs := (replicate true child 0 (some 2) [a] []).2
    xs.map (·.info.ttl) = [0] ∧ xs.filter (current 2001) = [] ∧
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

/-- A successful snapshot removes omitted keys and queues their deletion. -/
theorem omitted_row :
    let s : Registry := { rows := [row a, row b] }
    let scope : Sync := ⟨7, { a.uri with resource := 65535 }⟩
    let t := reconcile scope 0 s (.success [a])
    t.rows = [row a] ∧ t.upward = [.remove b, .put (row a)] := by decide

/-- Defensive zero response survives beyond any positive producer horizon. -/
theorem defensive_zero :
    produced 1 0 = false ∧ fresh 5000000000 (fromParent false 0 0 0 (.topic a)) = true := by
  decide

/-- Parent failure defeats a live local hit without converting it to a definitive miss. -/
theorem incomplete_branch :
    let es := [fromParent false 0 0 500 (.topic a)]
    resolve q 1 (select q 1 es) = .data [.topic a] ∧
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
theorem first_wins (i : Entry) (xs : List Entry) : (unique (i :: xs)).head? = some i := by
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
    (x : Row) (mem : x ∈ (reconcile query now s (.success xs)).rows)
    (inside : owned query x = true) : x.info ∈ xs := by
  simp [reconcile] at mem
  rcases mem with ⟨i, ⟨inList, _⟩, rfl⟩ | ⟨_, other⟩
  · exact inList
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
    let e := fromParent false 0 0 5000 (.topic t)
    let s := start { q with ttl := 2000 } 0 [e] true
    fresh 900 e ∧ (visit s 900 .finish).result = some (.error .unavailable) ∧
      fresh 1800 (fromParent false 900 900 5000 (.topic t)) ∧ !fresh 1800 e := by decide

/-- Two registry interpretations of the identical descriptor can disagree.
The resource strings and optional permission remain observable in either interpretation. -/
theorem format_not_encoded :
    let first := (a, (1 : UInt32))
    let second := (a, (2 : UInt32))
    first.1 = second.1 ∧ first.2 ≠ second.2 ∧
      a ≠ { a with resources := [] } ∧ a ≠ { a with permission := none } := by decide

/-- A registry is sufficient precisely on the assignments for which it is authoritative. -/
theorem registry_needed (lookup : Topic → UInt32) (x y : Topic × UInt32)
    (same : x.1 = y.1) (left : lookup x.1 = x.2) (right : lookup y.1 = y.2) :
    x.2 = y.2 := left.symm.trans ((congrArg lookup same).trans right)

/-- Only the queried child's periodic deadline advances, including on failures. -/
theorem sibling_due (changed : Bool) (scope : Sync) (time : Nat) (s : Registry)
    (result : Refresh) (other : Nat) (ne : other ≠ scope.child) :
    (resync changed scope time s result).next other = s.next other := by
  unfold resync
  split
  · cases result <;> simp [reconcile, ne]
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

end UPProtocol.Execution.Discovery
