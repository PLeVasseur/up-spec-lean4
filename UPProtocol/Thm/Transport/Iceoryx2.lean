import UPProtocol.Spec.Transport.ReturnBank

/-!
# iceoryx2 bounds, deferred ownership and producer exclusion

## Main definitions

* `Layout`, `header`, `checkLayout`, `check`, `physical`, `library`, `write`.
* `Bank`, `winner`, `lifecycle`, `localStep`, `workerStep`, `propose`, `valid`, `step`.

## Main theorems

* `header_size`, `checked_end`, `version_first`.
* `reserve_requires_debit`, `arrivals_accounted`, `repayment_unique`, `stale_worker`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-frame-checks~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc`
  * `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`
  * `req~ssr-binding-iceoryx2-done-ends-h-once~1`
  * `req~ssr-binding-iceoryx2-t-observes-ack-before-replace~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc`
  * `req~ssr-binding-iceoryx2-terminal-accounting-window~1`
  * `req~ssr-binding-iceoryx2-four-distinct-milestones~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-arbitration.adoc`
  * `req~ssr-binding-iceoryx2-arbitrator-selects-first-true~1`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Each native-order field is eight bytes on either processor. -/
theorem word_size (order : Endian) (n : UInt64) : (word order n).length = 8 := by
  cases order <;> simp [word,little]

/-- User header size is 40 bytes independent of data or processor endianness. -/
theorem header_size (order : Endian) (h : Layout) : (header order h).length = 40 := by
  simp [header,word_size]

/-- No mapped slice may run past storage, even if alignment and metadata look valid. -/
theorem checked_end (r : Limits) (base size : Nat) (h : Layout)
    (ok : checkLayout r base size h = none) :
    h.offset.toNat + h.payload.toNat ≤ size ∧
    base + (h.offset.toNat + h.payload.toNat) ≤ r.addressMax := by
  have limit : bounded r base size h := by
    unfold checkLayout at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp_all
  simp only [bounded, decide_eq_true_eq] at limit
  omega

/-- Check 1 wins over corrupt reserved bytes and invalid region geometry. -/
theorem version_first (r : Limits) (f : Frame) (width : f.headerBytes.length = 40)
    (aligned : f.headerBase % 8 = 0) (fits : f.headerBase + 39 ≤ r.addressMax)
    (bad : f.headerBytes.head? ≠ some 0) : check r f = some .version := by
  simp [check, width, aligned, Nat.not_lt.mpr fits, bad]

/-- U01. The illustrative reservation order fails the normative prefix check. -/
theorem example_order_counterexample : ordered false [.reserve,.debit,.pin,.pop] = false ∧
    ordered false [.debit,.reserve,.pin,.pop] = true := by decide

/-- U01. Transport T cannot jump directly from physical FREE to RESERVED. -/
theorem reserve_requires_debit (b : Bank) (i : Nat) (c : Owner)
    (ok : (localStep b { actor := .transport, action := .reserve, cell := i } c).isSome) :
    c.phase = .debited := by
  cases c with
  | mk tenure phase lease sample faults tally =>
    cases phase <;> simp_all [localStep, guard]

/-- The last H debit closes the gate even with an external physical cell reference. -/
theorem no_extra_debit (b : Bank) (i : Nat) (full : b.capacity ≤ used b) :
    localStep b { actor := .transport, action := .debit, cell := i } {} = none := by
  simp [localStep, guard, Nat.not_lt.mpr full]

/-- All H and S budgets start balanced and no sample has duplicate custody. -/
theorem initial_valid (h s : Nat) : valid (initial h s) = true := by
  simp [valid, conserved, initial, owners, used, List.all_replicate, charged]
  induction h with
  | zero =>
    induction s <;> simp_all [List.replicate_succ]
  | succ h ih => simp_all

/-- Rollback and worker/manager steps preserve the global ownership and repayment ledger. -/
theorem step_valid (b : Bank) (e : Event) (ok : valid b) : valid (step b e) = true := by
  unfold step
  split
  · exact ok
  · split <;> assumption

/-- Arbitrary interleavings preserve H, S, sample disjointness and once-only H repayment. -/
theorem history_valid (b : Bank) (es : List Event) (ok : valid b) :
    valid (es.foldl step b) = true := by
  induction es generalizing b with
  | nil => exact ok
  | cons e es ih => exact ih _ (step_valid b e ok)

/-- A tenure never repays twice over any history, even through repeated reclaim. -/
theorem repayment_unique (h s : Nat) (es : List Event) :
    (es.foldl step (initial h s)).repayments.Nodup := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  exact inv.1.2

/-- The outstanding aggregate owner count never exceeds H. -/
theorem owner_budget (b : Bank) (ok : valid b) : used b ≤ b.capacity := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  omega

/-- Other cells remain unchanged during a local worker update. -/
theorem other_cell (b : Bank) (i j : Nat) (ne : i ≠ j) (c : Owner) :
    (setOwner b i c).cells[j]? = b.cells[j]? := by
  simp [setOwner, ne]

/-- The arbitrator selects only a requesting cell, never a private sample body. -/
theorem grant_requested (h : Nat) (e : Endpoint) (i : Nat) (ok : winner h e = some i) :
    i ∈ e.requests := by
  exact List.contains_iff_mem.mp (List.find?_eq_some_iff_append.mp ok).1

/-- A stale worker cannot perform any producer operation against a different tenure. -/
theorem stale_worker (b : Bank) (i old : Nat) (op : Action) (l : Lease)
    (c : Owner) (e : Endpoint) (stale : old ≠ c.tenure) :
    workerStep b ⟨.worker i old,op,i,l⟩ c e = none := by
  simp [workerStep, guard, stale]

/-- A retired endpoint cannot seal while even a different cell's pin is outstanding. -/
theorem outstanding_pin_blocks_seal (b : Bank) (l : Lease) (e : Endpoint)
    (retired : e.membership = .retiredOpen) (held : 0 < pins b l) :
    lifecycle b { actor := .transport, endpoint := l, action := .seal } e = none := by
  simp [lifecycle, retired, guard, Nat.ne_of_gt held]

/-- No sample has duplicate custody across arrivals, workers and committed returns. -/
theorem custody_disjoint (h s : Nat) (es : List Event) :
    (owners (es.foldl step (initial h s))).Nodup := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at inv
  obtain ⟨⟨⟨_,unique⟩,_⟩,_⟩ := inv
  exact unique

/-- After decrement, the matching worker records one new payment and advances the tally. -/
theorem terminal_payment (b : Bank) (i n : Nat) (c : Owner)
    (ready : c.phase = .decremented) (tenure : c.tenure = n)
    (fresh : n ∉ b.repayments) :
    localStep b ⟨.worker i n,.done,i,⟨0,0⟩⟩ c =
      some { setOwner b i { c with phase := .done, tally := c.tally + 1 } with
             repayments := n :: b.repayments, debits := b.debits - 1 } := by
  simp [localStep, guard, ready, tenure, fresh]

/-- A second accounting attempt for the same tenure is refused even after a tally wrap. -/
theorem no_second_payment (b : Bank) (i : Nat) (c : Owner)
    (ready : c.phase = .decremented) (paid : c.tenure ∈ b.repayments) :
    localStep b ⟨.worker i c.tenure,.done,i,⟨0,0⟩⟩ c = none := by
  simp [localStep, guard, ready, paid]

/-- A proved pre-commit rollback keeps custody and n but frees the producer. -/
theorem rollback_custody (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.lease = some l) :
    workerStep b ⟨.worker i c.tenure,.fault .uncommittedQuiescent,i,l⟩ c e =
      some (setEndpoint (setOwner b i
        { c with phase := .fault, faults := [.uncommittedQuiescent] })
        l.endpoint { e with producer := .free }) := by
  simp [workerStep, guard, working, pin]

/-- An ambiguous fault preserves the queue word and the pending sample, without a count. -/
theorem uncertain_retains (b : Bank) (i : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.lease = some l) :
    workerStep b ⟨.worker i c.tenure,.fault .uncertain,i,l⟩ c e =
      some (setEndpoint (setOwner b i { c with phase := .fault, faults := [.uncertain] })
        l.endpoint e) := by
  simp [workerStep, guard, working, pin]

/-- A scheduled grantee can physically commit regardless of the other workers' states. -/
theorem grantee_progress (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (working : c.phase = .producing) (pin : c.lease = some l)
    (grant : e.producer = .granted i) (body : c.sample = some id) :
    workerStep b ⟨.worker i c.tenure,.commit,i,l⟩ c e =
      some (setEndpoint (setOwner b i { c with phase := .committed, sample := none })
        l.endpoint { e with returned := e.returned ++ [id] }) := by
  simp [workerStep, guard, working, pin, grant, body]

/-- A fresh debit increments the ledger before any queue action or pin. -/
theorem debit_first (b : Bank) (i : Nat) (credit : b.debits < b.capacity)
    (room : used b < b.capacity) :
    localStep b ⟨.transport,.debit,i,⟨0,0⟩⟩ {} =
      some { setOwner b i { phase := .debited, tenure := b.next } with
             next := b.next + 1, debits := b.debits + 1 } := by
  simp [localStep, guard, credit, room]

/-- Each arrival is still in custody or returned, even across endpoint replacement. -/
theorem arrivals_accounted (h s : Nat) (es : List Event) :
    let b := es.foldl step (initial h s)
    b.debits = used b ∧ ∀ id, id ∈ b.arrivals ↔ id ∈ owners b := by
  have inv := history_valid _ es (initial_valid h s)
  simp only [valid, conserved, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at inv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨eq,forward⟩,back⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := inv
  exact ⟨eq,fun id => ⟨forward id,back id⟩⟩

end UPProtocol.Transport.Iceoryx2
