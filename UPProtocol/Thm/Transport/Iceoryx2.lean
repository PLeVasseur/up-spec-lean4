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

/-- W637 empty removal rolls back credit, reservation and pin, with no completion. -/
theorem empty_pop :
    let es := [Action.debit,.reserve,.pin,.pop].map (Event.mk .transport · 0 ⟨0,0⟩)
    let b := es.foldl step (initial 1 1)
    b.next = 1 ∧ b.debits = 0 ∧ pins b ⟨0,0⟩ = 0 ∧ b.repayments = [] ∧
      b.cells[0]? = some ({} : Owner) := by decide +kernel

/-- Transport T cannot jump directly from physical FREE to RESERVED. -/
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
  have initCells : (List.replicate h ({} : Owner)).filterMap Owner.sample = [] := by
    induction h <;> simp_all [List.replicate_succ]
  have initEnds : (List.replicate s ({} : Endpoint)).flatMap
      (fun e => e.incoming ++ e.returned) = [] := by
    induction s <;> simp_all [List.replicate_succ]
  have free : (List.replicate h ({} : Owner)).filter charged = [] := by
    induction h <;> simp_all [List.replicate_succ,charged]
  simp [initial, provision, valid, conserved, owners, used, initCells, initEnds, free,
    disciplined, controls, List.all_replicate, producerView, endpointView, within]
  constructor
  all_goals
    intros x i mem
    have m := List.mem_zipIdx mem
    have f := m.2.2
    rw [List.getElem_replicate] at f
    subst x
    simp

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

private theorem map_replace {α β : Type} (f : α → β) (xs : List α) (i : Nat) (x y : α)
    (atI : xs[i]? = some x) (same : f y = f x) :
    (xs.set i y).map f = xs.map f := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [same]
    | succ i => simp at atI; simp [ih i atI]

private theorem remove_sample (xs : List Owner) (i id : Nat) (x y : Owner)
    (atI : xs[i]? = some x) (held : x.sample = some id) (empty : y.sample = none) :
    (xs.filterMap Owner.sample).Perm (id :: (xs.set i y).filterMap Owner.sample) := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero => simp at atI; subst a; simp [held,empty]
    | succ i =>
      simp at atI
      cases h : a.sample with
      | none => simpa [h] using ih i atI
      | some z =>
        simp only [List.set_cons_succ,List.filterMap_cons,h]
        exact ((ih i atI).cons z).trans (List.Perm.swap _ _ _)

private theorem append_return (xs : List Endpoint) (i id : Nat) (e : Endpoint)
    (atI : xs[i]? = some e) :
    let items := fun (a : Endpoint) => a.incoming ++ a.returned
    ((xs.set i { e with returned := e.returned ++ [id] }).flatMap items).Perm
      (id :: xs.flatMap items) := by
  dsimp only
  induction xs generalizing i with
  | nil => simp at atI
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at atI
      subst a
      rw [List.set_cons_zero,List.flatMap_cons,List.flatMap_cons,← List.append_assoc,
        List.append_assoc]
      exact List.perm_middle
    | succ i =>
      simp at atI
      rw [List.set_cons_succ,List.flatMap_cons,List.flatMap_cons]
      exact ((ih i atI).append_left _).trans List.perm_middle

/-- A real commit moves the sample between disjoint custody sets without creating a copy. -/
theorem commit_permutation (b : Bank) (i j id : Nat) (c : Owner) (e : Endpoint)
    (cell : b.cells[i]? = some c) (endpoint : b.endpoints[j]? = some e)
    (body : c.sample = some id) : (owners (commit b i j id c e)).Perm (owners b) := by
  let c' := { c with phase := Phase.committed, sample := none }
  have drop := remove_sample b.cells i id c c' cell body rfl
  have add := append_return b.endpoints j id e endpoint
  simp only [owners,commit,setOwner,setEndpoint,List.append_assoc]
  apply List.Perm.append_left
  exact ((add.append_left _).trans List.perm_middle).trans (drop.symm.append_right _)

private theorem queue_update (xs : List Endpoint) (j : Nat) (q : Bounds) (e a : Endpoint)
    (atJ : xs[j]? = some e) (room : within q a) (ok : xs.all (within q)) :
    (xs.set j a).all (within q) := by
  induction xs generalizing j with
  | nil => simp at atJ
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    cases j with
    | zero => simp [room,ok.2]
    | succ j => simp at atJ; simp [ok.1,ih j atJ ok.2]

/-- Publication preserves the full ledger before any global check is applied. -/
theorem commit_valid (b : Bank) (i j id : Nat) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (endpoint : b.endpoints[j]? = some e)
    (working : c.phase = .producing) (body : c.sample = some id)
    (room : e.returned.length < b.bounds.completion) : valid (commit b i j id c e) := by
  let a := commit b i j id c e
  let c' := { c with phase := Phase.committed, sample := none }
  let e' := { e with returned := e.returned ++ [id] }
  have views : a.cells.map producerView = b.cells.map producerView :=
    map_replace _ _ _ c c' cell (by simp [producerView,c',working,body])
  have ends : a.endpoints.map endpointView = b.endpoints.map endpointView :=
    map_replace _ _ _ e e' endpoint rfl
  have eq : used a = used b := by
    have marks : a.cells.map charged = b.cells.map charged :=
      map_replace _ _ _ c c' cell (by simp [charged,c',working];rfl)
    unfold used
    simpa [List.filter_map,Function.comp_def] using
      congrArg (fun bs : List Bool => (bs.filter (· == true)).length) marks
  have roles : disciplined a = disciplined b := by
    unfold disciplined
    rw [views,ends]
    rfl
  have perm := commit_permutation b i j id c e cell endpoint body
  have same : (owners a).contains = (owners b).contains := funext fun _ => perm.contains_eq
  have balance : conserved a = conserved b := by
    unfold conserved
    rw [eq,same,perm.all_eq]
    rfl
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ledger,h⟩,s⟩,limit⟩,unique⟩,paid⟩,ctrl,queues⟩ := ok
  have inside := List.all_eq_true.mp queues e (List.mem_iff_getElem?.mpr ⟨j,endpoint⟩)
  have new : within b.bounds e' := by
    simp [within,e'] at inside ⊢
    exact ⟨inside.1,room⟩
  change valid a
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,roles,balance,eq]
  refine ⟨⟨⟨⟨⟨⟨ledger,?_⟩,?_⟩,limit⟩,perm.symm.nodup unique⟩,paid⟩,ctrl,?_⟩
  · simpa [a,commit,setOwner,setEndpoint] using h
  · simpa [a,commit,setOwner,setEndpoint] using s
  · exact queue_update _ _ _ _ e' endpoint new queues

/-- A scheduled live grantee with space commits on the actual checked transition. -/
theorem grantee_progress (b : Bank) (i id : Nat) (l : Lease) (c : Owner) (e : Endpoint)
    (ok : valid b) (cell : b.cells[i]? = some c) (ep : b.endpoints[l.endpoint]? = some e)
    (inc : e.incarnation = l.incarnation) (working : c.phase = .producing)
    (pin : c.lease = some l) (grant : e.producer = .granted i) (body : c.sample = some id)
    (room : e.returned.length < b.bounds.completion) :
    let v := Event.mk (.worker i c.tenure) .commit i l
    let a := step b v
    outcome b v = .applied ∧
      a.cells[i]? = some { c with phase := .committed, sample := none } ∧
      a.endpoints[l.endpoint]? = some { e with returned := e.returned ++ [id] } := by
  let v := Event.mk (.worker i c.tenure) .commit i l
  have run : propose b v = some (commit b i l.endpoint id c e) := by
    simp [propose,v,localStep,lifecycle,acquireSample,workerStep,guard,cell,ep,inc,
      working,pin,grant,body,room]
  have pass := commit_valid b i _ id c e ok cell ep working body room
  have hi := (List.getElem?_eq_some_iff.mp cell).choose
  have hj := (List.getElem?_eq_some_iff.mp ep).choose
  change outcome b v = _ ∧ (step b v).cells[i]? = _ ∧ (step b v).endpoints[l.endpoint]? = _
  simp only [outcome,step,run,pass,ite_true]
  simp only [commit,setOwner,setEndpoint,
    List.getElem?_set_self hi,List.getElem?_set_self hj]
  simp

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

/-! ## Repayments in unchecked proposal histories -/

private theorem local_payments (b q : Bank) (v : Event) (c : Owner)
    (ok : b.repayments.Nodup) (run : localStep b v c = some q) : q.repayments.Nodup := by
  simp only [localStep,guard,Bind.bind,Option.bind,pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run
  all_goals first | exact ok | simp_all

private theorem remote_payments (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    q.repayments = b.repayments := by
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop,Option.orElse_some,Option.some.injEq] at run
    subst a
    simp only [acquireSample,guard,Bind.bind,Option.bind,pure] at pop
    repeat' first | contradiction | (cases pop; rfl) | split at pop | dsimp at pop
  | none =>
    simp only [pop,Option.orElse_none,workerStep,guard,Bind.bind,Option.bind,pure] at run
    repeat' first | contradiction | (cases run; rfl) | split at run | dsimp at run

/-- Raw proposals, before global validation, never repay an already recorded tenure. -/
theorem raw_payment (b q : Bank) (v : Event) (ok : b.repayments.Nodup)
    (run : propose b v = some q) : q.repayments.Nodup := by
  unfold propose at run
  cases cell : b.cells[v.cell]? with
  | none =>
    cases ep : b.endpoints[v.endpoint.endpoint]? <;>
      simp only [cell,ep,Option.orElse_none,guard,Bind.bind,Option.bind,pure] at run
    all_goals repeat' first | contradiction | (cases run; exact ok) | split at run | dsimp at run
  | some c =>
    cases localRun : localStep b v c with
    | some x =>
      have eq : x = q := by simpa [cell,localRun,Option.orElse] using run
      subst x
      exact local_payments _ _ _ _ ok localRun
    | none =>
      cases ep : b.endpoints[v.endpoint.endpoint]? with
      | none => simp [cell,localRun,Option.orElse,ep] at run
      | some e =>
        simp only [cell,localRun,ep,Option.orElse_none,guard,Bind.bind,Option.bind,pure] at run
        repeat' first | contradiction | (cases run; exact ok) | split at run | dsimp at run
        rw [remote_payments b q v c e run]
        exact ok

/-- Even without the ledger guard, arbitrarily interleaved proposals pay at most once. -/
theorem raw_repayments (h s : Nat) (es : List Event) :
    (es.foldl (fun b v => (propose b v).getD b) (initial h s)).repayments.Nodup := by
  suffices ∀ b : Bank, b.repayments.Nodup →
      (es.foldl (fun a v => (propose a v).getD a) b).repayments.Nodup from
    this (initial h s) (by simp [initial,provision])
  induction es with
  | nil => exact fun _ ok => ok
  | cons e es ih =>
    intro b ok
    rw [List.foldl_cons]
    apply ih
    cases r : propose b e with
    | none => exact ok
    | some q => exact raw_payment b q e ok r

/-! ## Operating queue bounds before ledger validation -/

private theorem local_queues (b q : Bank) (v : Event) (c : Owner)
    (run : localStep b v c = some q) :
    q.endpoints = b.endpoints ∧ q.bounds = b.bounds := by
  simp only [localStep,guard,Bind.bind,Option.bind,pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> exact ⟨rfl,rfl⟩

private theorem membership_queues (b : Bank) (v : Event) (e a : Endpoint)
    (ok : within b.bounds e) (run : lifecycle b v e = some a) : within b.bounds a := by
  simp only [lifecycle,guard,Bind.bind,Option.bind,pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> first | exact ok | simp [within]

private theorem transfer_queues (b q : Bank) (v : Event) (c : Owner) (e : Endpoint)
    (ok : b.endpoints.all (within b.bounds)) (ep : b.endpoints[v.endpoint.endpoint]? = some e)
    (run : (acquireSample b v c e).orElse (fun _ => workerStep b v c e) = some q) :
    q.endpoints.all (within q.bounds) := by
  have inside := List.all_eq_true.mp ok e (List.mem_iff_getElem?.mpr ⟨_,ep⟩)
  have put := fun a room => queue_update _ _ _ e a ep room ok
  cases pop : acquireSample b v c e with
  | some a =>
    simp only [pop,Option.orElse_some,Option.some.injEq] at run
    subst a
    simp only [acquireSample,guard,Bind.bind,Option.bind,pure] at pop
    repeat' first | contradiction | (cases pop; try exact ok) | split at pop | dsimp at pop
    apply put
    simp [within] at inside ⊢
    grind
  | none =>
    simp only [pop,Option.orElse_none,workerStep,guard,Bind.bind,Option.bind,pure] at run
    repeat' first | contradiction | (cases run; try exact ok) | split at run | dsimp at run
    all_goals apply put
    all_goals first | exact inside | (simp [within] at inside ⊢; simp only [failure] at *; grind)

/-- Raw proposals preserve both operating queue bounds, including collection and replacement. -/
theorem raw_queues (b q : Bank) (v : Event) (ok : b.endpoints.all (within b.bounds))
    (run : propose b v = some q) : q.endpoints.all (within q.bounds) := by
  unfold propose at run
  cases localRun : b.cells[v.cell]?.bind (localStep b v) with
  | some a =>
    simp only [localRun,Option.orElse_some,Option.some.injEq] at run
    subst a
    obtain ⟨c,_,update⟩ := Option.bind_eq_some_iff.mp localRun
    obtain ⟨same,cap⟩ := local_queues b q v c update
    rwa [same,cap]
  | none =>
    cases ep : b.endpoints[v.endpoint.endpoint]? with
    | none => simp [ep,localRun,Option.orElse] at run
    | some e =>
      have inside := List.all_eq_true.mp ok e (List.mem_iff_getElem?.mpr ⟨_,ep⟩)
      have put := fun a room => queue_update _ _ _ e a ep room ok
      simp only [localRun,Option.orElse_none] at run
      simp only [ep,guard,Bind.bind,Option.bind,pure] at run
      repeat' first | contradiction | (cases run; apply put) | split at run | dsimp at run
      all_goals first
        | exact transfer_queues _ _ _ _ _ ok ep run
        | exact membership_queues _ _ _ _ inside (by assumption)
        | (simp [within] at inside ⊢; simp only [failure] at *; grind)

/-- Dropping the final ledger guard still bounds every queue in every finite trace. -/
theorem raw_queue_history (b : Bank) (es : List Event) (ok : b.endpoints.all (within b.bounds)) :
    let q := es.foldl (fun a v => (propose a v).getD a) b
    q.endpoints.all (within q.bounds) := by
  induction es generalizing b with
  | nil => exact ok
  | cons v es ih =>
    apply ih
    dsimp only
    cases run : propose b v with
    | none => exact ok
    | some q => exact raw_queues _ _ _ ok run

end UPProtocol.Transport.Iceoryx2
