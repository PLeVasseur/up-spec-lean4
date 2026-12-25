import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Zero-Copy closure, tenure safety and cooperative cleanup

## Main definitions

* `Pool`, `grant`, `edit`, `submit`, `readHeld`, `encode`, `advance`, `drain`.

## Main theorems

* `ticket_pins`, `history_consistent`, `never_publish`, `cooperative_schedule`.
* `step_consistent`, `step_evolves`, `outcome_not_rejected`, `advance_consistent`.
* `set_length_over_capacity_refused`, `set_length_after_consume_refused`,
  `clear_after_consume_preserved`, `close_waits_outside`.

## up-spec References

* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-loan-at-least-requested~1`
  * `req~utransport-zerocopy-loan-set-length-refusal-no-change~1`
  * `req~utransport-zerocopy-loan-set-length-over-capacity-refused~1`
  * `req~utransport-zerocopy-loan-set-length-after-consume-refused~1`
  * `req~utransport-zerocopy-loan-clear-after-consume-preserved~1`
* `up-l1/utransport-zerocopy/receive-and-teardown.adoc`
  * `req~utransport-zerocopy-teardown-held-loan-send-not-found~1`
  * `req~utransport-zerocopy-teardown-waits-running~3`
  * `req~utransport-zerocopy-teardown-repeat-noop~3`
* `up-l1/bindings/zerocopy.adoc`
  * `req~binding-zerocopy-fixed-slot-present-length~1`
  * `def~p1-deferred-return~1`
  * `req~binding-lending-loan-surrendered-zeroed~1`
* `up-l1/utransport-zerocopy/wire-formats-and-library-duties.adoc`
  * `req~sdk-lending-wire-encodes-in-loan~1`
-/

namespace UPProtocol.Transport.ZeroCopy

/-- The checked observer never changes the legacy state transition. -/
theorem stepChecked_state (h : Handle) (p : Pool) (e : Event) :
    (stepChecked h p e).2 = step h p e := by
  by_cases bound : p.bound = (h.route, h.capability)
  case neg => simp [stepChecked, step, bound]
  simp only [stepChecked, step, ite_eq_right (not_not_intro bound)]
  cases e with
  | grant n m =>
    cases hg : grant h p n m <;> simp [hg, Except.toOption, Option.getD]
  | edit k op =>
    cases he : edit h p k op <;> simp [he]
  | send k route event =>
    rfl
  | giveBack k =>
    cases hb : giveBack h p k <;> simp [hb]
  | receive i push event =>
    cases hr : takeNextChecked h p.port i push event <;>
      simp [hr, Except.toOption, Option.getD]
  | drop t =>
    cases hd : drop h p.port t <;> simp [hd]
  | complete t =>
    cases hc : cleanup p.port t <;> simp [hc]
  | control cmd caller =>
    cases hc : control h p.port .library cmd caller with
    | mk code port =>
      cases code <;> simp [hc]
  | returned =>
    rfl

/-- The refusal precedes every port transition, including cleanup and callback return. -/
theorem step_mismatch (h : Handle) (p : Pool) (e : Event)
    (bad : p.bound ≠ (h.route, h.capability)) :
    stepChecked h p e = (.code .notFound, p) ∧ step h p e = p := by
  simp [stepChecked, step, bad]

/-- No ticket can be emitted or dequeued through an unrelated route or capability. -/
theorem receive_mismatch (h : Handle) (p : Pool) (i : Nat) (push : Bool) (ev : Signal)
    (bad : p.bound ≠ (h.route, h.capability)) :
    stepChecked h p (.receive i push ev) = (.code .notFound, p) ∧
      step h p (.receive i push ev) = p :=
  step_mismatch h p _ bad

/-- An unrelated close cannot initiate a sweep or charge a physical return. -/
theorem close_mismatch (h : Handle) (p : Pool) (caller : Option Callback)
    (bad : p.bound ≠ (h.route, h.capability)) :
    stepChecked h p (.control .close caller) = (.code .notFound, p) ∧
      step h p (.control .close caller) = p ∧
      (stepChecked h p (.control .close caller)).2.returns = p.returns := by
  obtain ⟨checked, raw⟩ := step_mismatch h p (.control .close caller) bad
  exact ⟨checked, raw, by rw [checked]⟩

#guard let r : Route := { number := 91, source := ⟨"",1,1,1,32769⟩, storage := .zeroCopy,
                           delivery := .borrowed, slots := 1 }
       let c : Capability := { storage := .zeroCopy }
       let m : Message := { id := ⟨0,0⟩, kind := .publish, source := r.source }
       let t : Ticket := ⟨⟨91,0,1⟩,0⟩
       let p : Pool := { bound := (r,c), cells := [⟨1,.shared m⟩],
                         port := { queued := [t], active := true, sink := some 5 } }
       (admitRoute r c).any fun owner =>
         (admitRoute { r with number := 92, delivery := .pull } c).any fun other =>
           let take := Event.receive 0 false .normal
           let stop := Event.control .close none
           consistent owner p && stepChecked other p take == (.code .notFound,p) &&
             step other p take == p && stepChecked other p stop == (.code .notFound,p) &&
             step other p stop == p && (stepChecked owner p stop).2.returns == 1 &&
             (step owner p (.receive 0 true .normal)).port.running == some ⟨5,t⟩

/-- Even a send which consumes a grant on error exposes its exact status and successor. -/
theorem stepChecked_send (h : Handle) (p : Pool) (k : Key) (r : Nat) (ev : Signal) :
    stepChecked h p (.send k r ev) =
      (.code (submit h p k r ev).1, (submit h p k r ev).2) := by
  by_cases bound : p.bound = (h.route, h.capability)
  · simp [stepChecked, bound]
  · cases closed : p.port.closed <;>
      simp [stepChecked, bound, submit, closed, giveBack, lookup, guard, Alternative.failure]

/-- A successful receive returns the precise ticket selected by the port. -/
theorem stepChecked_receive (h : Handle) (p : Pool) (i : Nat) (push : Bool) (ev : Signal)
    (bound : p.bound = (h.route, h.capability))
    (t : Option Ticket) (q : Port) (ok : takeNextChecked h p.port i push ev = .ok (t, q)) :
    stepChecked h p (.receive i push ev) = (.received t, { p with port := q }) := by
  simp [stepChecked, bound, ok]

/-- Grant failure retains the original pool and reports the cause. -/
theorem stepChecked_grant_refused (h : Handle) (p : Pool) (n : Nat) (m : Message) (c : UCode)
    (bad : grant h p n m = .error c) : stepChecked h p (.grant n m) = (.code c, p) := by
  by_cases bound : p.bound = (h.route, h.capability)
  · simp [stepChecked, bound, bad]
  · have refused : grant h p n m = .error .notFound := by simp [grant, bound]; rfl
    rw [refused] at bad
    simp [stepChecked, bound, Except.error.inj bad]

/-- An outstanding barrier returns its operation and caller, even on an unchanged port. -/
theorem stepChecked_wait (h : Handle) (p : Pool) (cmd : Control) (caller : Option Callback)
    (bound : p.bound = (h.route, h.capability))
    (q : Port) (wait : control h p.port .library cmd caller = (none, q)) :
    stepChecked h p (.control cmd caller) = (.waiting cmd caller, reconcile p q) := by
  simp [stepChecked, bound, wait]

/-- The grant observation and its pool refer to the very same allocation. -/
theorem stepChecked_grant (h : Handle) (p q : Pool) (n : Nat) (m : Message) (k : Key)
    (ok : grant h p n m = .ok (k, q)) : stepChecked h p (.grant n m) = (.granted k, q) := by
  by_cases bound : p.bound = (h.route, h.capability)
  · simp [stepChecked, bound, ok]
  · have refused : grant h p n m = .error .notFound := by simp [grant, bound]; rfl
    rw [refused] at ok
    contradiction

/-- Distinct slots cannot alias when their rounded stride is positive. -/
theorem regions_separate (r : Route) (i j : Nat) (lt : i < j) (pos : 0 < r.stride) :
    0 < offset r i ∧ offset r i + r.stride ≤ offset r j := by
  unfold offset
  constructor
  · exact Nat.mul_pos (by omega) pos
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

/-- No two distinct route arenas share a byte, including through a held frame view. -/
theorem arenas_separate (r s : Route) (i j x y : Nat) (ne : r.number ≠ s.number) :
    address r i ≠ address s j ∧ location r i x ≠ location s j y := by
  simp [address, location, ne]

/-- Any admissible publication discharges the whole current grant before exposure. -/
theorem send_initialized (h : Handle) (w : Slot) (s : Sample)
    (accepted : consume h (physical w) .send = some s) (i : Nat) (inside : i < w.extent) :
    initialized w.sample i = true := by
  unfold consume at accepted
  split at accepted <;> try contradiction
  rename_i ok
  simp [ready,physical,List.all_eq_true] at ok
  exact ok.1.1 i (by omega)

/-- A stale generation cannot obtain even the custody descriptor. -/
theorem stale_rejected (h : Handle) (p : Pool) (k : Key) (c : Cell)
    (atIndex : p.cells[k.index]? = some c) (stale : c.generation ≠ k.generation) :
    lookup h p k = none := by
  by_cases route : k.route = h.route.number <;> simp [lookup, guard, atIndex, stale, route]

/-- An oversized setter is atomic, including on a frozen sample. -/
theorem length_atomic (w : Slot) (n : Nat) (big : n > w.extent) :
    record w (some n) = (.invalidArgument,w) := by simp [record,big]

/-- A 64-byte grant can accommodate a request and recording of 48 bytes. -/
theorem rounded_grant (r : Route) (m : Message) (bound : r.maxBytes = 64)
    (bytes : m.bytes.length = 48) :
    exactSize { r with fixed := true }
      { requested := 48, extent := 64, length := some 48, sample := { message := m } } = true := by
  simp [exactSize, bound, bytes]

/-- A successful present fixed frame records the request, even with rounding. -/
theorem fixed_exact (r : Route) (w : Slot) (n : Nat) (fixed : r.fixed)
    (present : w.length = some n) (ok : exactSize r w) : n = w.requested := by
  simp [exactSize, fixed, present] at ok
  exact ok.2.2

/-- Closing admission rules out another grant at every size. -/
theorem closed_grant (h : Handle) (p : Pool) (n : Nat) (m : Message)
    (closed : p.port.closed) : grant h p n m = .error .notFound := by
  unfold grant
  rw [closed]
  rfl

/-- Every signal, including a reported handover, fails after closure and creates no leases. -/
theorem closed_submit (h : Handle) (p : Pool) (k : Key) (route : Nat) (event : Signal)
    (closed : p.port.closed) :
    submit h p k route event = (.notFound,(giveBack h p k).getD p) := by
  simp [submit, closed]

/-- A writer surviving teardown can still be consumed exactly once. -/
theorem give_back_once (h : Handle) (p q : Pool) (k : Key)
    (ok : giveBack h p k = some q) :
    q.returns = p.returns + 1 ∧ giveBack h q k = none := by
  unfold giveBack at ok
  split at ok <;> try contradiction
  rename_i w owner
  have lt : k.index < p.cells.length := by
    apply Decidable.byContradiction
    intro absent
    have empty := List.getElem?_eq_none (l := p.cells) (i := k.index) (by omega)
    by_cases eq : k.route = h.route.number <;> simp [lookup,guard,eq,empty] at owner
  simp at ok
  subst q
  by_cases bound : p.bound = (h.route,h.capability) <;> by_cases eq : k.route = h.route.number <;>
    simp [giveBack,lookup,guard,bound,eq,List.getElem?_set_self lt] <;> rfl

/-- A free index suffices for an actual grant in any open correctly bound pool. -/
theorem vacancy_grants (h : Handle) (p : Pool) (i gen n : Nat) (m : Message)
    (bound : p.bound = (h.route,h.capability)) (openRoute : p.port.closed = false)
    (zc : h.route.storage = .zeroCopy) (fits : n ≤ h.route.maxBytes)
    (free : p.cells[i]? = some ⟨gen,.free⟩) : (grant h p n m).toOption.isSome := by
  have mem : (⟨gen,.free⟩,i) ∈ p.cells.zipIdx :=
    List.mem_iff_getElem?.mpr ⟨i,by simp [free]⟩
  cases found : p.cells.zipIdx.find? (fun x => available x.1) with
  | none => exact False.elim ((List.find?_eq_none.mp found _ mem) rfl)
  | some x =>
    obtain ⟨c,j⟩ := x
    simp [grant,openRoute,zc,bound,Nat.not_lt.mpr fits,found]
    rfl

/-- Link failure before any exposure returns the writer and permits an immediate new grant. -/
theorem link_failure_reusable (h : Handle) (p : Pool) (k : Key) (w : Slot)
    (bound : p.bound = (h.route,h.capability)) (openRoute : p.port.closed = false)
    (zc : h.route.storage = .zeroCopy) (route : k.route = h.route.number)
    (cell : p.cells[k.index]? = some ⟨k.generation,.writer w⟩)
    (size : exactSize h.route w) (valid : h.route.accepts (materialize w))
    (ready : (consume h (physical w) .send).isSome) :
    let failed := submit h p k k.route .linkDown
    failed.1 = .unavailable ∧ (grant h failed.2 w.requested w.sample.message).toOption.isSome := by
  have lt := (List.getElem?_eq_some_iff.mp cell).choose
  have small : w.requested ≤ h.route.maxBytes := by
    simp [exactSize] at size
    exact size.1.1.1.1.1
  have owner : lookup h p k = some (.writer w) := by simp [lookup,guard,bound,route,cell]
  have miss : (consume h (physical w) .send).isNone = false := by
    cases eq : consume h (physical w) .send <;> simp_all
  simp only [submit,openRoute,bound,owner,size,valid,miss,publish,route]
  simp [giveBack,owner,Signal.code]
  exact vacancy_grants h _ k.index k.generation _ _ bound openRoute zc small
    (List.getElem?_set_self lt)

/-- Size known to exceed the bound on a known open route leaves every slot untouched. -/
theorem exact_oversize (h : Handle) (p : Pool) (m : Message) (n : Nat)
    (codec : Encoder) (known : routeKnown h p)
    (big : h.route.maxBytes < n) : encode h p m n codec = (.outOfRange,p) := by
  simp [encode, known, big]

/-- A stale or foreign pool is reported as NotFound before any size check or codec
call, whatever the requested size. -/
theorem encode_route_first (h : Handle) (p : Pool) (m : Message) (n : Nat) (codec : Encoder)
    (unknown : routeKnown h p = false) : encode h p m n codec = (.notFound,p) := by
  simp [encode, unknown]

/-- No tickets exist initially and each declared physical cell starts free. -/
theorem initial_consistent (h : Handle) (p : Pool) (ok : initial h = some p) :
    consistent h p = true := by
  unfold initial at ok
  split at ok <;> simp at ok
  subst p
  have idle : callbacks h.route {} = true := by
    unfold callbacks
    cases h.route.delivery <;> rfl
  simp [consistent, idle, Port.tickets, Port.queue, List.all_eq_true]
  intro c i mem
  have m := List.mem_zipIdx mem
  have cell : c ∈ List.replicate h.route.slots ({} : Cell) := m.2.2 ▸ List.getElem_mem _
  have eq := (List.mem_replicate.mp cell).2
  subst c
  simp

private theorem consistent_bound (h : Handle) (p : Pool) (ok : consistent h p) :
    p.bound = (h.route, h.capability) := by
  simp only [consistent, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.1.1.1.1.1.1

/-- A raw borrowed return transfers its unique ticket to pending, preserving all charges. -/
theorem raw_callback_return (h : Handle) (p : Pool) (c : Callback)
    (borrowed : h.route.delivery = .borrowed) (running : p.port.running = some c)
    (ok : consistent h p) :
    let q := step h p .returned
    q.port.pending = c.ticket :: p.port.pending ∧ q.port.running = none ∧
      q.port.tickets = p.port.tickets ∧ consistent h q = true := by
  have held : p.port.held = [c.ticket] := by
    simp [consistent, callbacks, borrowed, running] at ok
    exact ok.1.1.1.1.2
  simp only [step, ite_eq_right (not_not_intro (consistent_bound h p ok)), finishCall,
    running, borrowed, beq_self_eq_true, ite_true]
  simp [consistent,callbacks,Port.tickets,Port.queue,lookup,borrowed,running,held] at ok ⊢
  exact ok

private theorem unchanged_evolves (p q : Pool) (cells : q.cells = p.cells)
    (closed : q.port.closed = p.port.closed) : evolves p q = true := by
  simp [evolves,cells,closed,List.all_eq_true]
  intro x y mem
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_zip] at eq
  have same : x = y := (congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)
  subst y
  cases x.owner <;> simp

/-- Every enabled borrowed return commits, with no rejected successor or silent stutter. -/
theorem callback_progress (h : Handle) (p : Pool) (c : Callback)
    (borrowed : h.route.delivery = .borrowed) (running : p.port.running = some c)
    (ok : consistent h p) :
    outcome h p .returned = .applied ∧
      (advance h p .returned).port.pending = c.ticket :: p.port.pending := by
  obtain ⟨moved,idle,_,pass⟩ := raw_callback_return h p c borrowed running ok
  have ev : evolves p (step h p .returned) := by
    apply unchanged_evolves <;> simp [step, consistent_bound h p ok, finishCall, running, borrowed]
  have changed : step h p .returned ≠ p := by
    intro eq
    rw [eq,running] at idle
    contradiction
  simp [advance,outcome,pass,ev,changed,moved]

/-- Every outstanding ticket, pending ones included, pins a specific shared message. -/
theorem ticket_pins (h : Handle) (p : Pool) (t : Ticket) (ok : consistent h p)
    (mem : t ∈ p.port.tickets) : ∃ m, lookup h p t.key = some (.shared m) := by
  simp only [consistent, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨_, all⟩, _⟩ := ok
  have shared := (all t mem).2
  split at shared
  · rename_i m eq
    exact ⟨m,eq⟩
  · contradiction

/-- Ticket work in the explicit cooperative schedule excludes scheduling latency. -/
theorem drain_cost (p : Pool) :
    (drain p).length = 2 * p.port.held.length + p.port.pending.length := by
  simp [drain, List.length_flatMap, Nat.mul_comm]
  generalize p.port.held = xs
  induction xs <;> simp_all [Nat.add_mul, Nat.add_comm]

/-- One cooperative client action and cleanup remove the head without touching its peers. -/
theorem drain_head (h : Handle) (s : Port) (t : Ticket) (ts : List Ticket)
    (idle : s.running = none) (held : s.held = t :: ts) :
    (drop h s t).bind (fun x => cleanup x t) = some { s with held := ts } := by
  simp [drop, cleanup, idle, held]

/-- Pending tickets need only cleanup steps, one per ticket, even across different slots. -/
theorem pending_drain (h : Handle) (ts : List Ticket) (p : Pool)
    (bound : p.bound = (h.route, h.capability)) (pending : p.port.pending = ts) :
    ((ts.map Event.complete).foldl (step h) p).port = { p.port with pending := [] } := by
  induction ts generalizing p with
  | nil => change p.port = { p.port with pending := [] }; rw [← pending]
  | cons t ts ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (by simp [step, bound, reconcile])
      (by simp [step, bound, cleanup, pending, reconcile])]
    simp [step, bound, cleanup, pending, reconcile]

/-- Under cooperative release, each held head can actually be dropped and serviced. -/
theorem held_drain (h : Handle) (ts : List Ticket) (p : Pool)
    (bound : p.bound = (h.route, h.capability))
    (idle : p.port.running = none) (held : p.port.held = ts) :
    ((ts.flatMap (fun t => [Event.drop t,.complete t])).foldl (step h) p).port =
      { p.port with held := [] } ∧
    ((ts.flatMap (fun t => [Event.drop t,.complete t])).foldl (step h) p).bound = p.bound := by
  induction ts generalizing p with
  | nil =>
    refine ⟨?_, rfl⟩
    change p.port = { p.port with held := [] }
    rw [← held]
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    let q := step h (step h p (.drop t)) (.complete t)
    have port : q.port = { p.port with held := ts } := by
      simp [q, step, bound, drop, cleanup, held, idle, reconcile]
    have own : q.bound = (h.route, h.capability) := by simp [q, step, bound, reconcile]
    obtain ⟨drained, kept⟩ := ih q own (by simp [port,idle]) (by simp [port])
    exact ⟨drained.trans (by simp [port]), kept.trans (own.trans bound.symm)⟩

/-- Existential ticket cleanup bound with an empty queue and quiescent callbacks. -/
theorem cooperative_schedule (h : Handle) (p : Pool) (idle : p.port.running = none)
    (swept : p.port.queued = []) (bound : p.bound = (h.route, h.capability)) :
    ∃ es : List Event, es.length ≤ 2 * p.port.tickets.length ∧
      (es.foldl (step h) p).port.tickets = [] := by
  refine ⟨drain p, ?_, ?_⟩
  · rw [drain_cost]
    simp [Port.tickets,swept]
    omega
  · unfold drain
    rw [List.foldl_append]
    obtain ⟨first, kept⟩ := held_drain h _ p bound idle rfl
    rw [pending_drain h _ _ (kept.trans bound) (by rw [first])]
    simp [first, Port.tickets, swept]

/-- A fresh grant is recoverable without another allocation or any publication. -/
theorem grant_has_return (h : Handle) (p q : Pool) (n : Nat) (m : Message) (k : Key)
    (granted : grant h p n m = .ok (k,q)) :
    ∃ after, giveBack h q k = some after ∧ after.returns = p.returns + 1 := by
  by_cases closed : p.port.closed || h.route.storage != .zeroCopy ||
      p.bound != (h.route,h.capability)
  · simp [grant, closed] at granted
    contradiction
  by_cases big : n > h.route.maxBytes
  · simp [grant, closed, big] at granted
    contradiction
  cases found : p.cells.zipIdx.find? (fun x => available x.1) with
  | none =>
    simp [grant, closed, big, found] at granted
  | some x =>
    obtain ⟨c,i⟩ := x
    have lt := (List.mem_zipIdx (List.mem_of_find?_eq_some found)).2.1
    simp at lt
    simp [grant, closed, big, found] at granted
    cases granted
    have bound : p.bound = (h.route,h.capability) := by simp at closed; exact closed.2
    simp [giveBack, lookup, guard, bound, List.getElem?_set_self lt]

/-- Any failing encoder after a successful grant returns the writer once, still
unexposed, and reports the exact status of its typed failure reason. -/
theorem failed_encode_returns (h : Handle) (p q : Pool) (k : Key) (n : Nat) (m : Message)
    (f : CodecFailure)
    (granted : grant h p n { m with encoding := some h.route.encoding } = .ok (k,q))
    (known : routeKnown h p) (ok : n ≤ h.route.maxBytes) :
    let result := encode h p m n (fun _ => .error f)
    result.1 = f.status ∧ result.2.returns = p.returns + 1 ∧
      giveBack h result.2 k = none := by
  obtain ⟨a,back,amount⟩ := grant_has_return _ _ _ _ _ _ granted
  have spent := (give_back_once h q a k back).2
  simp [encode, known, Nat.not_lt.mpr ok, granted, back, amount, spent]

/-- A ticket outside the held set cannot cause a decoder call. -/
theorem unheld_no_decode (h : Handle) (p : Pool) (t : Ticket)
    (gone : t ∉ p.port.held) (codec : Decoder) :
    (readHeld h p t true codec).calls = 0 := by
  simp [readHeld, read, gone, guard]
  rfl

/-- Every slot starts on an alignment multiple, including an empty payload's slot. -/
theorem aligned_address (r : Route) (i : Nat) : offset r i % r.alignment = 0 := by
  simp [offset, Route.stride, ← Nat.mul_assoc]

/-- The translation subtracts exactly the leading stride. -/
theorem physical_formula (base : Nat) (r : Route) (i byte : Nat) :
    physicalByte base r i byte = base + i * r.stride + byte := by
  simp [physicalByte, offset, Nat.succ_mul]

/-- Every mapped byte of every admitted slot lies inside the admitted backing
`[base, base + backing)`, whenever setup admitted `stride * slots ≤ backing`. -/
theorem physical_in_backing (base backing : Nat) (r : Route) (i byte : Nat)
    (slot : i < r.slots) (inSlot : byte < r.stride) (fits : r.stride * r.slots ≤ backing) :
    base ≤ physicalByte base r i byte ∧ physicalByte base r i byte < base + backing := by
  rw [physical_formula]
  have step : (i + 1) * r.stride ≤ r.slots * r.stride := Nat.mul_le_mul_right _ slot
  rw [Nat.succ_mul] at step
  rw [Nat.mul_comm r.stride] at fits
  omega

/-- With an aligned base, the first byte of every slot is aligned. -/
theorem physical_aligned (base : Nat) (r : Route) (i : Nat) (aligned : base % r.alignment = 0) :
    physicalByte base r i 0 % r.alignment = 0 := by
  rw [physical_formula, Nat.add_zero, Nat.add_mod, aligned, Nat.zero_add, Nat.mod_mod]
  simp [Route.stride, ← Nat.mul_assoc]

/-- Shrinking never grows the loan. Each surrendered byte is initialized before reuse. -/
theorem shortened_tail (r : Route) (w v : Slot) (n : Nat)
    (ok : shorten r w n = some v) :
    v.extent = n ∧ n ≤ w.extent ∧
    v.surrendered = List.replicate (w.extent - n) 0 ++ w.surrendered := by
  unfold shorten at ok
  split at ok <;> simp_all
  subst v
  exact ⟨rfl,rfl⟩

/-! ## Callback custody across raw event histories -/
private theorem back_port (h : Handle) (p : Pool) (k : Key) :
    ((giveBack h p k).getD p).port = p.port := by
  unfold giveBack
  split <;> rfl

private theorem publication_callbacks (r : Route) (s : Port) (k : Key) (e : Signal) :
    callbacks r (publish r s k e).port = callbacks r s := by
  unfold publish
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem submit_callbacks (h : Handle) (p : Pool) (k : Key) (r : Nat) (e : Signal) :
    callbacks h.route (submit h p k r e).2.port = callbacks h.route p.port := by
  simp only [submit]
  repeat' first | rfl | rw [back_port] | exact publication_callbacks _ _ _ _ | split

private theorem receive_callbacks (h : Handle) (s : Port) (i : Nat) (push : Bool) (ev : Signal)
    (ok : callbacks h.route s) :
    callbacks h.route ((takeNextChecked h s i push ev).toOption.map Prod.snd |>.getD s) := by
  unfold takeNextChecked
  split
  case isFalse => repeat' first | exact ok | split
  cases mode : h.route.delivery <;> cases push <;>
    simp [takeNext,mode,callbacks] at ok ⊢
  all_goals
    repeat' first | exact ok | rfl | split
  all_goals simp_all
  cases eq : s.sink <;> simp_all [Except.toOption]

/-- The raw event function preserves the callback pin without consulting the ledger checker. -/
theorem raw_pins (h : Handle) (p : Pool) (e : Event) (ok : callbacks h.route p.port) :
    callbacks h.route (step h p e).port := by
  by_cases bound : p.bound = (h.route, h.capability)
  case neg => simpa only [(step_mismatch h p e bound).2] using ok
  simp only [step, bound, ne_eq, not_true_eq_false, ite_false]
  cases e with
  | returned =>
    cases mode : h.route.delivery <;> cases active : p.port.running <;>
      simp_all [callbacks,finishCall]
  | control cmd caller =>
    simp only [reconcile,control]
    repeat' first | exact ok | split
  | complete t =>
    simp only [reconcile,cleanup]
    split <;> exact ok
  | drop t =>
    cases mode : h.route.delivery <;> cases active : p.port.running <;>
      simp_all [callbacks,drop]
    all_goals split <;> simp_all <;> grind
  | receive i push ev => exact receive_callbacks _ _ _ _ _ ok
  | giveBack k => simpa only [back_port] using ok
  | send k r ev => simpa only [submit_callbacks] using ok
  | grant n m =>
    simp only [grant,Bind.bind,Except.bind]
    repeat' first | exact ok | split
  | edit k op =>
    simp only [edit,Bind.bind,Option.bind,guard]
    repeat' first | exact ok | split

/-- Raw histories cannot manufacture an unpinned borrowed invocation. -/
theorem raw_history_pins (h : Handle) (p : Pool) (es : List Event)
    (ok : callbacks h.route p.port) : callbacks h.route (es.foldl (step h) p).port := by
  induction es generalizing p with
  | nil => exact ok
  | cons e es ih => exact ih _ (raw_pins h p e ok)

/-! ## Direct preservation by the raw step

`advance` commits a successor only if it passes `consistent` and `evolves`, so a claim about
`advance` alone would also hold for a faulty event function. The results below prove both
predicates for the raw `step` itself, for each of the nine events, from the handle's setup
evidence and the ledger of the current pool. -/

private def cellEvolves (a b : Cell) : Bool :=
  a.generation < b.generation || (a.generation == b.generation &&
    match a.owner, b.owner with
    | .free, .free | .shared _, .free => true
    | .writer w₁, .writer w₂ => !w₁.nativeWritten || w₂.nativeWritten
    | .writer _, _ => true
    | .shared x, .shared y => x == y
    | _, _ => false)

section RawStep

variable {h : Handle} {p q : Pool} {i : Nat} {c : Cell} {k : Key}

private def Backed (r : Route) (xs : List Cell) (t : Ticket) : Prop :=
  t.receiver ∈ r.receivers ∧ t.key.route = r.number ∧
    ∃ m, xs[t.key.index]? = some ⟨t.key.generation, .shared m⟩

private def Positive (c : Cell) : Prop := c.owner = .free ∨ 0 < c.generation

private def Pins (ts : List Ticket) (j : Nat) : Prop := ∃ t ∈ ts, t.key.index = j

private def Progress (xs ys : List Cell) : Prop :=
  ∀ (j : Nat) a b, xs[j]? = some a → ys[j]? = some b → cellEvolves a b

private structure StepBase (h : Handle) (p : Pool) : Prop where
  bound : p.bound = (h.route,h.capability)
  size : p.cells.length = h.route.slots
  unique : p.port.tickets.Nodup
  depth : ∀ j ∈ h.route.receivers, (p.port.queue j).length ≤ h.route.depth
  supports : ∀ t ∈ p.port.tickets, Backed h.route p.cells t
  pos : ∀ (j : Nat) a, p.cells[j]? = some a → Positive a

private structure StepLedger (h : Handle) (p : Pool) : Prop extends StepBase h p where
  reverse : ∀ (j : Nat) g m, p.cells[j]? = some ⟨g,.shared m⟩ → Pins p.port.tickets j

private def RawStep (h : Handle) (p q : Pool) : Prop :=
  StepLedger h q ∧ (p.port.closed → q.port.closed) ∧ Progress p.cells q.cells

private theorem cellEvolves_self (a : Cell) : cellEvolves a a := by
  cases e : a.owner <;> simp [cellEvolves,e]

private theorem same (ok : StepLedger h p) : RawStep h p p := by
  refine ⟨ok, id, fun _ a _ x y => ?_⟩
  cases Option.some.inj (x.symm.trans y)
  exact cellEvolves_self a

private theorem at_zip {xs : List Cell} (mem : (c,i) ∈ xs.zipIdx) : xs[i]? = some c := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  simp only [List.getElem?_zipIdx,Nat.zero_add] at hj
  cases e : xs[j]? <;> simp [e] at hj
  obtain ⟨rfl,rfl⟩ := hj
  exact e

private theorem lookup_at {o : Custody} (bd : p.bound = (h.route,h.capability)) :
    lookup h p k = some o ↔ k.route = h.route.number ∧
      p.cells[k.index]? = some ⟨k.generation,o⟩ := by
  cases e : p.cells[k.index]? with
  | none => simp [lookup,guard,bd,e]
  | some a =>
    cases a with | mk g v =>
     by_cases r : k.route = h.route.number <;> by_cases f : g = k.generation <;>
       simp [lookup,guard,bd,r,e,f,Alternative.failure]

private theorem unpack (ok : consistent h p) : StepLedger h p ∧ callbacks h.route p.port := by
  have orig := ok
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨bd,len⟩,cb⟩,nd⟩,dep⟩,ts⟩,cs⟩ := ok
  refine ⟨⟨⟨bd,len,nd,dep,?_,?_⟩,?_⟩,cb⟩
  · intro t ht
    obtain ⟨m,hm⟩ := ticket_pins h p t orig ht
    obtain ⟨r,a⟩ := (lookup_at bd).mp hm
    exact ⟨(ts t ht).1,r,m,a⟩
  · intro j a ha
    have e := (cs (a,j) (List.mem_iff_getElem?.mpr ⟨j,by simp [ha]⟩)).1
    simpa [Positive] using e
  · intro j g m ha
    have e := (cs (⟨g,.shared m⟩,j) (List.mem_iff_getElem?.mpr ⟨j,by simp [ha]⟩)).2
    simpa [Pins,List.any_eq_true] using e

private theorem pack (ok : RawStep h p q) (cb : callbacks h.route q.port) :
    consistent h q ∧ evolves p q := by
  obtain ⟨u,cl,move⟩ := ok
  constructor
  · simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true,List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨⟨u.bound,u.size⟩,cb⟩,u.unique⟩,u.depth⟩,?_⟩,?_⟩
    · intro t ht
      obtain ⟨r,n,m,a⟩ := u.supports t ht
      exact ⟨r, by rw [(lookup_at u.bound).mpr ⟨n,a⟩]⟩
    · rintro ⟨⟨g,o⟩,j⟩ mem
      have e := at_zip mem
      refine ⟨by simpa [Positive] using u.pos _ _ e,?_⟩
      cases o with
      | shared m => simpa [Pins,List.any_eq_true] using u.reverse j g m e
      | _ => rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨by cases e : p.port.closed <;> simp [cl,e],List.all_eq_true.mpr ?_⟩
    rintro ⟨a,b⟩ mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_zip] at eq
    cases eq
    exact move j _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

private theorem replace_progress {d : Cell} (atC : p.cells[i]? = some c)
    (ed : cellEvolves c d) : Progress p.cells (p.cells.set i d) := by
  intro j a b x y
  by_cases he : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atC).choose] at y
    cases Option.some.inj (atC.symm.trans x)
    cases y
    exact ed
  rw [List.getElem?_set_ne he] at y
  cases Option.some.inj (x.symm.trans y)
  exact cellEvolves_self a

private theorem replace_pos {d : Cell} (ok : StepLedger h p) (atC : p.cells[i]? = some c)
    (pos : Positive d) : ∀ (j : Nat) a, (p.cells.set i d)[j]? = some a → Positive a := by
  intro j a e
  by_cases he : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atC).choose] at e
    cases e
    exact pos
  rw [List.getElem?_set_ne he] at e
  exact ok.pos _ _ e

private theorem unpinned (ok : StepLedger h p) (atC : p.cells[i]? = some c)
    (priv : ∀ m, c.owner ≠ .shared m) (t : Ticket) (ht : t ∈ p.port.tickets) :
    i ≠ t.key.index := by
  obtain ⟨_,_,m,e⟩ := ok.supports t ht
  intro eq
  rw [← eq,atC] at e
  exact priv m (congrArg Cell.owner (Option.some.inj e))

private theorem replace_private (ok : StepLedger h p) (atC : p.cells[i]? = some c)
    (d : Cell) (n : Nat) (priv : ∀ m, c.owner ≠ .shared m)
    (priv' : ∀ m, d.owner ≠ .shared m) (pos : Positive d) (ed : cellEvolves c d) :
    RawStep h p {p with cells := p.cells.set i d, returns := n} := by
  refine ⟨⟨⟨ok.bound,by simpa using ok.size,ok.unique,ok.depth,?_,
    replace_pos ok atC pos⟩,?_⟩,id,replace_progress atC ed⟩
  · intro t ht
    obtain ⟨r,s,m,e⟩ := ok.supports t ht
    exact ⟨r,s,m,(List.getElem?_set_ne (unpinned ok atC priv t ht)).trans e⟩
  · intro j g m e
    change (p.cells.set i d)[j]? = _ at e
    by_cases he : i = j
    · subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atC).choose] at e
      exact (priv' m (congrArg Cell.owner (Option.some.inj e))).elim
    rw [List.getElem?_set_ne he] at e
    exact ok.reverse _ _ _ e

private theorem raw_grant (ok : StepLedger h p) (n : Nat) (m : Message) :
    RawStep h p (step h p (.grant n m)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), grant,Bind.bind,Except.bind]
  split
  · exact same ok
  split
  · exact same ok
  split
  · rename_i a j found
    have ac := at_zip (List.mem_of_find?_eq_some found)
    have av := List.find?_some found
    simp [available] at av
    apply replace_private ok ac
    · simp [av]
    · simp
    · exact Or.inr (Nat.succ_pos _)
    · simp [cellEvolves]
  · exact same ok

private theorem edit_bit (h : Handle) (a b : Slot) (op : Edit) (run : editSlot h a op = some b) :
    (!a.nativeWritten || b.nativeWritten) = true := by
  cases op <;>
    simp only [editSlot,shorten,record,guard,Bind.bind,Option.bind,Alternative.failure,
      pure,Pure.pure] at run
  all_goals
    repeat' first | split at run | contradiction | cases run <;> simp <;> grind

private theorem raw_edit (ok : StepLedger h p) (key : Key) (op : Edit) :
    RawStep h p (step h p (.edit key op)) := by
  simp [step,edit,guard,ok.bound]
  split
  · rename_i w hw
    cases a : editSlot h w op with
    | none => exact same ok
    | some b =>
      have ac := ((lookup_at ok.bound).mp hw).2
      rw [← ok.bound]
      apply replace_private ok ac
      · simp
      · simp
      · simpa [Positive] using ok.pos _ _ ac
      · simpa [cellEvolves] using edit_bit h w b op a
  · exact same ok

private theorem raw_give (ok : StepLedger h p) (key : Key) :
    RawStep h p ((giveBack h p key).getD p) := by
  unfold giveBack
  split
  · rename_i w hw
    have ac := ((lookup_at ok.bound).mp hw).2
    apply replace_private ok ac <;> simp [Positive,cellEvolves]
  · exact same ok

private theorem reclaim_at (s : Port) (a : Cell) (j : Nat) (e : p.cells[j]? = some a) :
    (reconcile p s).cells[j]? = some (reclaim s (a,j)) := by simp [reconcile,e]

private theorem sweep (s : Port) (base : StepBase h {q with port := s})
    (cl : p.port.closed → s.closed) (prog : Progress p.cells q.cells) :
    RawStep h p (reconcile q s) := by
  have rc : ∀ (j : Nat) b, (reconcile q s).cells[j]? = some b →
      ∃ a, q.cells[j]? = some a ∧ reclaim s (a,j) = b := by
    intro j b e
    cases a : q.cells[j]? with
    | none => simp [reconcile,a] at e
    | some x => exact ⟨x,rfl,Option.some.inj ((reclaim_at s x j a).symm.trans e)⟩
  refine ⟨⟨⟨base.bound,?_,base.unique,base.depth,?_,?_⟩,?_⟩,cl,?_⟩
  · simpa [reconcile] using base.size
  · intro t ht
    obtain ⟨r,d,m,em⟩ := base.supports t ht
    refine ⟨r,d,m,?_⟩
    have pin : s.tickets.any (·.key.index == t.key.index) :=
      List.any_eq_true.mpr ⟨t,ht,beq_self_eq_true _⟩
    rw [reclaim_at (p := q) s _ _ em]
    simp [reclaim,pin]
  · intro j a e
    obtain ⟨⟨g,o⟩,hb,rfl⟩ := rc j a e
    have pos := base.pos _ _ hb
    cases o <;> simp [reclaim,Positive] at pos ⊢
    · exact pos
    · split <;> simp [pos]
  · intro j g m e
    obtain ⟨⟨f,o⟩,_,e'⟩ := rc j _ e
    cases o <;> simp [reclaim] at e'
    split at e'
    · rename_i pin
      simpa [reconcile,Pins,List.any_eq_true] using pin
    · cases e'
  · intro j a b x y
    obtain ⟨⟨g,o⟩,hb,rfl⟩ := rc j _ y
    have ed := prog j _ _ x hb
    cases o with
    | free | writer => exact ed
    | shared m =>
      simp only [reclaim]
      split
      · exact ed
      · cases z : a.owner <;> simp [cellEvolves,z] at ed ⊢ <;> grind

private theorem settings (h : Handle) : 0 < h.route.depth ∧ h.route.receivers.Nodup := by
  have adm := h.admitted
  have prep : prepare h.route h.capability = none := by
    cases e : prepare h.route h.capability with
    | none => rfl
    | some d => simp [setup,e] at adm
  have u : unsupported h.route h.capability = none := by
    cases e : unsupported h.route h.capability with
    | none => rfl
    | some d => simp [prepare,e] at prep
  unfold unsupported at u
  repeat' first | split at u | contradiction
  simp at *
  grind

private theorem planned (r : Route) (s : Port) :
    (plan r s).Sublist r.receivers ∧
    ∀ j ∈ plan r s, r.policy = .evict ∨ (s.queue j).length < r.depth := by
  cases pol : r.policy <;> simp only [plan,pol]
  all_goals
    try split
  all_goals first
    | exact ⟨List.filter_sublist,fun _ m => Or.inr (of_decide_eq_true (List.mem_filter.mp m).2)⟩
    | simp

private theorem enqueued_depth (ok : StepLedger h p) (key : Key) (j : Nat)
    (hj : j ∈ h.route.receivers) :
    ((enqueue h.route p.port key (plan h.route p.port)).queue j).length ≤ h.route.depth := by
  let r := h.route
  let s := p.port
  let targets := plan r s
  let ds := droppedOnEnqueue r s targets
  let keep := fun t : Ticket => !ds.contains t
  have count : ((enqueue r s key targets).queue j).length =
      ((s.queue j).filter keep).length + targets.count j := by
    simp only [Port.queue,enqueue,List.filter_append,List.filter_map,List.length_append,
      List.length_map,List.count_eq_length_filter,List.filter_filter]
    simp [Function.comp_def,keep,ds,Bool.and_comm]
  rw [count]
  have nd : targets.Nodup := (planned r s).1.nodup (settings h).2
  rw [nd.count]
  have le : ((s.queue j).filter keep).length ≤ (s.queue j).length := List.length_filter_le _ _
  have cap : (s.queue j).length ≤ r.depth := ok.depth j hj
  split
  · rename_i m
    by_cases room : (s.queue j).length < r.depth
    · change _ ≤ r.depth
      omega
    have ev := ((planned r s).2 j m).resolve_right room
    have pos : 0 < r.depth := (settings h).1
    have lt : ((s.queue j).filter keep).length < (s.queue j).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      cases eq : s.queue j with
      | nil => simp [eq] at room; omega
      | cons t tail =>
        have lost : t ∈ ds := by
          apply List.mem_filterMap.mpr
          refine ⟨j,m,?_⟩
          have full : r.depth ≤ (s.queue j).length := by omega
          simp [ev,eq]
          simpa [eq] using full
        exact ⟨t,by simp,by simp [keep,lost]⟩
    exact Nat.le_trans lt cap
  · simpa using Nat.le_trans le cap

private theorem new_unique (key : Key) (js : List Nat) (nd : js.Nodup) :
    (js.map (fun j => Ticket.mk key j)).Nodup := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨ne,nn⟩ := List.nodup_cons.mp nd
    simp [ih nn,ne]

private theorem enqueue_raw (ok : StepLedger h p) (key : Key) (w : Slot) (m : Message)
    (rnum : key.route = h.route.number)
    (cell : p.cells[key.index]? = some ⟨key.generation,.writer w⟩) :
    RawStep h p (reconcile {p with cells := p.cells.set key.index ⟨key.generation,.shared m⟩}
      (enqueue h.route p.port key (plan h.route p.port))) := by
  let js := plan h.route p.port
  let fresh := js.map (fun j => Ticket.mk key j)
  let kept := p.port.queued.filter (!(droppedOnEnqueue h.route p.port js).contains ·)
  let tail := p.port.held ++ p.port.pending
  let s := enqueue h.route p.port key js
  have old : (kept ++ tail).Sublist p.port.tickets := by
    unfold Port.tickets
    rw [List.append_assoc]
    exact List.filter_sublist.append_right _
  have perm : s.tickets.Perm (fresh ++ (kept ++ tail)) := by
    change (kept ++ fresh ++ p.port.held ++ p.port.pending).Perm _
    rw [List.append_assoc,List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have dis := unpinned ok cell (by simp)
  have planSub : js.Sublist h.route.receivers := (planned _ _).1
  apply sweep
  · refine ⟨ok.bound,by simpa using ok.size,?_,enqueued_depth ok key,?_,
      replace_pos ok cell (by simpa [Positive] using ok.pos _ _ cell)⟩
    · apply perm.nodup_iff.mpr
      refine List.nodup_append.mpr ⟨new_unique key js (planSub.nodup (settings h).2),
        old.nodup ok.unique,?_⟩
      intro a ha b hb eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact dis _ (old.subset hb) rfl
    · intro t ht
      rcases List.mem_append.mp (perm.subset ht) with x | x
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp x
        exact ⟨planSub.subset hj,rnum,m,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp cell).choose⟩
      · have mem := old.subset x
        obtain ⟨hr,hn,u,a⟩ := ok.supports t mem
        exact ⟨hr,hn,u,(List.getElem?_set_ne (dis _ mem)).trans a⟩
  · exact id
  · exact replace_progress cell (by simp [cellEvolves])

private theorem raw_send (ok : StepLedger h p) (key : Key) (r : Nat) (sig : Signal) :
    RawStep h p (step h p (.send key r sig)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), submit]
  split
  · exact raw_give ok _
  split
  · exact same ok
  split
  · rename_i w hw
    obtain ⟨rnum,cell⟩ := (lookup_at ok.bound).mp hw
    split
    · exact raw_give ok _
    simp only [publish]
    repeat' first | exact raw_give ok key | exact enqueue_raw ok key w _ rnum cell | split
  · exact same ok

private theorem transfer (ok : StepLedger h p) (s : Port) (cl : p.port.closed → s.closed)
    (queues : s.queued.Sublist p.port.queued) (perm : p.port.tickets.Perm s.tickets) :
    RawStep h p {p with port := s} := by
  refine ⟨⟨⟨ok.bound,ok.size,perm.nodup_iff.mp ok.unique,?_,?_,ok.pos⟩,?_⟩,cl,(same ok).2.2⟩
  · exact fun j hj => Nat.le_trans (queues.filter (·.receiver == j)).length_le (ok.depth j hj)
  · exact fun t ht => ok.supports t (perm.symm.subset ht)
  · intro j g m e
    obtain ⟨t,ht,r⟩ := ok.reverse j g m e
    exact ⟨t,perm.subset ht,r⟩

private theorem prune (ok : StepLedger h p) (s : Port) (cl : p.port.closed → s.closed)
    (queues : s.queued.Sublist p.port.queued) (sub : s.tickets.Sublist p.port.tickets) :
    RawStep h p (reconcile p s) := by
  refine sweep s ⟨ok.bound,ok.size,sub.nodup ok.unique,?_,?_,ok.pos⟩ cl (same ok).2.2
  · exact fun j hj => Nat.le_trans (queues.filter (·.receiver == j)).length_le (ok.depth j hj)
  · exact fun t ht => ok.supports t (sub.subset ht)

private theorem move_one (xs ys : List Ticket) (t : Ticket) (mem : t ∈ xs) :
    (xs ++ ys).Perm (xs.erase t ++ t :: ys) := by
  exact ((List.perm_cons_erase mem).append_right ys).trans List.perm_middle.symm

private theorem raw_receive (ok : StepLedger h p) (j : Nat) (push : Bool) (sig : Signal) :
    RawStep h p (step h p (.receive j push sig)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), takeNextChecked,takeNext]
  repeat' first | exact same ok | split
  all_goals
    rename_i t hd _
    refine transfer ok _ (by exact id) (by exact List.erase_sublist) ?_
    change p.port.tickets.Perm (p.port.queued.erase t ++ (t :: p.port.held) ++ p.port.pending)
    obtain ⟨_,e⟩ := List.head?_eq_some_iff.mp hd
    have mem : t ∈ p.port.queue j := by simp [e]
    exact (move_one _ _ t (List.mem_filter.mp mem).1).append_right _

private theorem raw_drop (ok : StepLedger h p) (t : Ticket) :
    RawStep h p (step h p (.drop t)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), drop]
  split
  · exact same ok
  · rename_i allowed
    have mem : t ∈ p.port.held := by simp at allowed; exact allowed.1
    refine transfer ok _ (by exact id) (by exact List.Sublist.refl _) ?_
    simp only [Port.tickets,Option.getD_some,List.append_assoc]
    exact (move_one _ _ t mem).append_left _

private theorem raw_returned (ok : StepLedger h p) (cb : callbacks h.route p.port) :
    RawStep h p (step h p .returned) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), finishCall]
  split
  · exact same ok
  · rename_i c run
    split
    · rename_i bor
      have mode := beq_iff_eq.mp bor
      have held : p.port.held = [c.ticket] := by simp [callbacks,mode,run] at cb; exact cb
      refine transfer ok _ (by exact id) (by exact List.Sublist.refl _) ?_
      simp [Port.tickets,held]
    · exact transfer ok _ (by exact id) (List.Sublist.refl _) (List.Perm.refl _)

private theorem raw_complete (ok : StepLedger h p) (t : Ticket) :
    RawStep h p (step h p (.complete t)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), cleanup]
  split
  · exact prune ok _ (by exact id) (List.Sublist.refl _) (List.erase_sublist.append_left _)
  · exact prune ok _ (by exact id) (List.Sublist.refl _) (List.Sublist.refl _)

private theorem raw_control (ok : StepLedger h p) (cmd : Control) (caller : Option Callback) :
    RawStep h p (step h p (.control cmd caller)) := by
  simp only [step, ite_eq_right (not_not_intro ok.bound), UPProtocol.Transport.control]
  repeat' first
    | exact prune ok _ (by exact id) (List.Sublist.refl _) (List.Sublist.refl _)
    | exact prune ok _ (fun _ => rfl) (List.nil_sublist _)
        (((List.nil_sublist _).append_right _).append_right _)
    | exact prune ok _ (by exact id) (List.nil_sublist _)
        (((List.nil_sublist _).append_right _).append_right _)
    | split

private theorem step_raw (h : Handle) (p : Pool) (e : Event) (pre : consistent h p) :
    consistent h (step h p e) ∧ evolves p (step h p e) := by
  obtain ⟨u,cb⟩ := unpack pre
  refine pack ?_ (raw_pins h p e cb)
  cases e with
  | grant n m => exact raw_grant u n m
  | edit key op => exact raw_edit u key op
  | send key r sig => exact raw_send u key r sig
  | giveBack key =>
    simpa only [step, ite_eq_right (not_not_intro u.bound)] using raw_give u key
  | receive j push sig => exact raw_receive u j push sig
  | drop t => exact raw_drop u t
  | complete t => exact raw_complete u t
  | control cmd caller => exact raw_control u cmd caller
  | returned => exact raw_returned u cb

end RawStep

/-- The raw event function preserves the whole custody ledger by itself: each of the nine events
takes a consistent pool to a consistent pool, without consulting the commit test of `advance`. -/
theorem step_consistent (h : Handle) (p : Pool) (e : Event) (ok : consistent h p) :
    consistent h (step h p e) = true := (step_raw h p e ok).1

/-- From a consistent pool every raw event is a legal linearization step: no generation
regresses, no closed route reopens and no tenure is rewritten in place. -/
theorem step_evolves (h : Handle) (p : Pool) (e : Event) (ok : consistent h p) :
    evolves p (step h p e) = true := (step_raw h p e ok).2

/-- From a consistent pool the commit boundary never discards a raw successor. -/
theorem outcome_not_rejected (h : Handle) (p : Pool) (e : Event) (ok : consistent h p) :
    outcome h p e ≠ .rejected := by
  simp [outcome, step_consistent h p e ok, step_evolves h p e ok]
  split <;> decide

/-- From a consistent pool `advance` applies the raw successor unchanged, and that successor
preserves unique custody, pinned generations and pool size (`step_consistent`). -/
theorem advance_consistent (h : Handle) (p : Pool) (e : Event) (ok : consistent h p) :
    advance h p e = step h p e ∧ consistent h (advance h p e) = true := by
  have applied : advance h p e = step h p e := by
    simp [advance, step_consistent h p e ok, step_evolves h p e ok]
  exact ⟨applied, applied ▸ step_consistent h p e ok⟩

/-- Checked and raw histories coincide from a consistent pool, and the custody invariant holds
after arbitrary edits, sends, returns and teardown. -/
theorem history_consistent (h : Handle) (p : Pool) (es : List Event) (ok : consistent h p) :
    es.foldl (advance h) p = es.foldl (step h) p ∧
      consistent h (es.foldl (advance h) p) = true := by
  induction es generalizing p with
  | nil => exact ⟨rfl, ok⟩
  | cons e es ih =>
    obtain ⟨applied, next⟩ := advance_consistent h p e ok
    simp only [List.foldl_cons]
    rw [← applied]
    exact ih _ next

/-- No event can reopen a closed route. The checked machine never does, and from a consistent
pool neither does the raw event function (`step_evolves`). -/
theorem closed_absorbing (h : Handle) (p : Pool) (e : Event) (closed : p.port.closed) :
    (advance h p e).port.closed = true ∧
      (consistent h p → (step h p e).port.closed = true) := by
  constructor
  · dsimp only [advance]
    split
    · rename_i checks
      have ev := (Bool.and_eq_true_iff.mp checks).2
      simp [evolves,closed] at ev
      exact ev.1
    · exact closed
  · intro ok
    have ev := step_evolves h p e ok
    simp [evolves,closed] at ev
    exact ev.1

/-- No suffix of a closed route history can report successful publication, whether the history
is checked or, from a consistent pool, raw. -/
theorem never_publish (h : Handle) (p : Pool) (es : List Event) (k : Key) (r : Nat)
    (ev : Signal) (closed : p.port.closed) :
    (submit h (es.foldl (advance h) p) k r ev).1 = .notFound ∧
      (consistent h p → (submit h (es.foldl (step h) p) k r ev).1 = .notFound) := by
  have checked : (submit h (es.foldl (advance h) p) k r ev).1 = .notFound := by
    induction es generalizing p with
    | nil => simp [submit,closed]
    | cons e es ih => exact ih _ (closed_absorbing h p e closed).1
  refine ⟨checked, fun ok => ?_⟩
  rw [← (history_consistent h p es ok).1]
  exact checked

/-- Closure prevents callback entry even after later edits, cancellations or cleanup, whether
the history is checked or, from a consistent pool, raw. -/
theorem never_callback (h : Handle) (p : Pool) (es : List Event) (i : Nat)
    (closed : p.port.closed) :
    takeNext h (es.foldl (advance h) p).port i true = .error .notFound ∧
      (consistent h p → takeNext h (es.foldl (step h) p).port i true = .error .notFound) := by
  have checked : takeNext h (es.foldl (advance h) p).port i true = .error .notFound := by
    induction es generalizing p with
    | nil =>
      simp only [List.foldl_nil, takeNext, closed]
      rfl
    | cons e es ih => exact ih _ (closed_absorbing h p e closed).1
  refine ⟨checked, fun ok => ?_⟩
  rw [← (history_consistent h p es ok).1]
  exact checked

/-- The bounded-attempt encoder only ever sees the requested span: two encoders that
agree at `requested` give the same outcome, whatever the physical grant. -/
theorem attempt_span (h : Handle) (p : Pool) (m : Message) (n : Nat) (c₁ c₂ : Encoder)
    (same : c₁ n = c₂ n) : encodeAttempt h p m n c₁ = encodeAttempt h p m n c₂ := by
  simp only [encodeAttempt, same]

/-- An encoding longer than the requested span is refused with OutOfRange; the granted
slot is returned exactly once and nothing is published. -/
theorem attempt_overflow (h : Handle) (p q : Pool) (m : Message) (n : Nat) (codec : Encoder)
    (k : Key) (bs : Bytes) (known : routeKnown h p) (serial : h.route.wire = .serialized)
    (unfixed : h.route.fixed = false) (fits : n ≤ h.route.maxBytes)
    (granted : grant h p n { m with encoding := some h.route.encoding } = .ok (k,q))
    (out : codec n = .ok bs) (long : n < bs.length) :
    encodeAttempt h p m n codec = (.outOfRange,(giveBack h q k).getD q) := by
  simp [encodeAttempt, known, serial, unfixed, Nat.not_lt.mpr fits, granted, out, long]

/-- A payload length beyond the writable region is refused with InvalidArgument and leaves the
slot unchanged (`req~utransport-zerocopy-loan-set-length-over-capacity-refused~1`). -/
theorem set_length_over_capacity_refused (w : Slot) (n : Nat) (over : w.extent < n) :
    record w (some n) = (.invalidArgument, w) := by
  simp [record, over]

/-- After the earliest consuming operation an in-range length update is refused with
FailedPrecondition and leaves the slot unchanged
(`req~utransport-zerocopy-loan-set-length-after-consume-refused~1`), including the case where a
still-held writer could otherwise be submitted. -/
theorem set_length_after_consume_refused (w : Slot) (n : Nat) (inRange : n ≤ w.extent)
    (consumed : w.sample.consumed ≠ []) :
    record w (some n) = (.failedPrecondition, w) := by
  have hc : w.sample.consumed.isEmpty = false := by
    cases h : w.sample.consumed <;> simp_all
  simp [record, Nat.not_lt.mpr inRange, hc]

/-- A clear after the earliest consuming operation preserves the frozen logical payload state
(`req~utransport-zerocopy-loan-clear-after-consume-preserved~1`). -/
theorem clear_after_consume_preserved (w : Slot) (consumed : w.sample.consumed ≠ []) :
    (record w none).2 = w ∧ (record w none).2.length = w.length := by
  have hc : w.sample.consumed.isEmpty = false := by
    cases h : w.sample.consumed <;> simp_all
  simp [record, hc]

/-- An outside sweep waits while a callback other than the caller runs, even on a pool whose
port is already closed (`req~utransport-zerocopy-teardown-repeat-noop~3`). -/
theorem close_waits_outside (p : Pool) (c : Callback) (running : p.port.running = some c) :
    close p none = none := by
  simp [close, running]

private theorem map_fst_zipIdx {α : Type} (xs : List α) (k : Nat) :
    (xs.zipIdx k).map Prod.fst = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]

/-- On any consistent pool, every shared cell is pinned by at least one ticket, so
`reconcile p p.port` reclaims nothing and is the exact identity. -/
theorem reconcile_self_of_consistent (h : Handle) (p : Pool) (ok : consistent h p = true) :
    reconcile p p.port = p := by
  simp only [consistent, Bool.and_eq_true, List.all_eq_true] at ok
  have hPin := ok.2
  have hMap : p.cells.zipIdx.map (reclaim p.port) = p.cells := by
    have hEq : p.cells.zipIdx.map (reclaim p.port) = p.cells.zipIdx.map Prod.fst := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨c, i⟩ := x
      have hci := (hPin (c, i) hx).2
      cases ho : c.owner with
      | free => simp [reclaim, ho]
      | writer w => simp [reclaim, ho]
      | shared m =>
        simp only [ho] at hci
        simp [reclaim, ho, hci]
    rw [hEq, map_fst_zipIdx]
  cases p
  simp [reconcile, hMap]

/-- On a consistent pool with a running callback (including after self-close), an outside
repeat-close `step` changes nothing at all (`req~utransport-zerocopy-teardown-repeat-noop~3`). -/
theorem step_close_waits_outside_unchanged (h : Handle) (p : Pool) (c : Callback)
    (ok : consistent h p = true) (running : p.port.running = some c) :
    step h p (.control .close none) = p := by
  have hb : p.port.barrier none = true := by simp [Port.barrier, running]
  have hCtrl : control h p.port .library .close none = (none, p.port) := by
    simp [control, hb]
  simp [step, hCtrl, reconcile_self_of_consistent h p ok]

/-- On a native route, once a writer tenure has performed its single in-place field
initialization, any second `.write` edit is refused without losing provenance
(`req~wire-native-in-place~1`, `req~binding-lending-producer-fields-by-in-place-write~1`). -/
theorem native_write_once_edit (h : Handle) (w : Slot) (bs : Bytes)
    (hNat : h.route.wire ≠ .serialized) (hDone : w.nativeWritten = true) :
    editSlot h w (.write bs) = none := by
  have hNe : (h.route.wire != .serialized) = true := by simpa using hNat
  simp [editSlot, hNe, hDone, guard]

/-- A checked `advance` step refuses any second native `.write` on an already-initialized
writer tenure, reporting `.unchanged` and preserving the pool verbatim. -/
theorem native_write_once_advance (h : Handle) (p : Pool) (k : Key) (w : Slot) (bs : Bytes)
    (hCons : consistent h p = true) (hNat : h.route.wire ≠ .serialized)
    (hOwn : lookup h p k = some (.writer w)) (hDone : w.nativeWritten = true) :
    edit h p k (.write bs) = none ∧
    outcome h p (.edit k (.write bs)) = .unchanged ∧
    advance h p (.edit k (.write bs)) = p := by
  have hSlot := native_write_once_edit h w bs hNat hDone
  have hEdit : edit h p k (.write bs) = none := by
    by_cases hb : p.bound = (h.route, h.capability)
    · simp [edit, guard, hb, hOwn, hSlot]
    · simp [edit, guard, hb]
  have hStep : step h p (.edit k (.write bs)) = p := by simp [step, hEdit]
  exact ⟨hEdit, by simp [outcome, hStep, hCons, unchanged_evolves p p rfl rfl],
    by simp [advance, hStep]⟩

private theorem consistent_cells_len (h : Handle) (p : Pool) (ok : consistent h p = true) :
    p.cells.length = h.route.slots := by
  simp only [consistent, Bool.and_eq_true] at ok
  exact beq_iff_eq.mp ok.1.1.1.1.1.2

private theorem advance_cell_evolves (h : Handle) (p : Pool) (e : Event) (i : Nat) (c : Cell)
    (hCons : consistent h p = true) (hAt : p.cells[i]? = some c) :
    ∃ c', (step h p e).cells[i]? = some c' ∧ (advance h p e).cells[i]? = some c' ∧
      cellEvolves c c' = true := by
  have hSame := (advance_consistent h p e hCons).1
  have hL := consistent_cells_len h p hCons
  have hL1 := consistent_cells_len h (step h p e) (step_consistent h p e hCons)
  have hlt : i < p.cells.length := (List.getElem?_eq_some_iff.mp hAt).choose
  have hlt1 : i < (step h p e).cells.length := by omega
  have hEv := step_evolves h p e hCons
  have hZip : (p.cells[i], (step h p e).cells[i]) ∈ p.cells.zip (step h p e).cells := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]
  simp only [evolves, Bool.and_eq_true, List.all_eq_true] at hEv
  have hPair := hEv.2 _ hZip
  have hEq : p.cells[i] = c := Option.some.inj (by simpa [hlt] using hAt)
  rw [hEq] at hPair
  exact ⟨(step h p e).cells[i], by simp [hlt1], by rw [hSame]; simp [hlt1], hPair⟩

private theorem cellEvolves_trans {a b c : Cell} (h1 : cellEvolves a b = true)
    (h2 : cellEvolves b c = true) : cellEvolves a c = true := by
  simp only [cellEvolves, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h1 h2 ⊢
  rcases h1 with hLt1 | ⟨hEq1, hO1⟩
  · rcases h2 with hLt2 | ⟨hEq2, _⟩
    · left; omega
    · left; omega
  · rcases h2 with hLt2 | ⟨hEq2, hO2⟩
    · left; omega
    · right
      refine ⟨hEq1.trans hEq2, ?_⟩
      cases ha : a.owner <;> cases hb : b.owner <;> cases hc : c.owner <;>
        simp_all <;> grind

/-- Across any raw `step` history from a consistent pool, which `history_consistent` equates
with the `advance` history, every cell evolves monotonically: generations never decrease, no
released/shared cell reverts to a writer in the same generation, and `nativeWritten` stays
`true` throughout a writer tenure, resetting only on a fresh grant. -/
theorem native_written_monotone_history (h : Handle) (p : Pool) (es : List Event)
    (i g : Nat) (w₁ w₂ : Slot) (hCons : consistent h p = true)
    (h1 : p.cells[i]? = some ⟨g, .writer w₁⟩)
    (h2 : (es.foldl (step h) p).cells[i]? = some ⟨g, .writer w₂⟩)
    (hDone : w₁.nativeWritten = true) : w₂.nativeWritten = true := by
  have hChain : ∀ (q : Pool) (xs : List Event) (cA cB : Cell),
      consistent h q = true → q.cells[i]? = some cA →
      (xs.foldl (step h) q).cells[i]? = some cB → cellEvolves cA cB = true := by
    intro q xs
    induction xs generalizing q with
    | nil =>
      intro cA cB _ hA hB
      simp only [List.foldl_nil] at hB
      rw [hA] at hB; cases hB
      cases hc : cA.owner <;> simp [cellEvolves, hc]
    | cons x xs ih =>
      intro cA cB hCq hA hB
      simp only [List.foldl_cons] at hB
      obtain ⟨cM, hM, _, hEv⟩ := advance_cell_evolves h q x i cA hCq hA
      exact cellEvolves_trans hEv (ih _ cM cB (step_consistent h q x hCq) hM hB)
  have hRel := hChain p es ⟨g, .writer w₁⟩ ⟨g, .writer w₂⟩ hCons h1 h2
  simp [cellEvolves, hDone] at hRel
  exact hRel

/-- Regression (`req~wire-native-in-place~1`): on a fixed 4-byte native Zero-Copy
grant (layout 3, alignment 4), `advance` commits the first `.write [1,2,3,4]`, refuses a second
`.write [5,6,7,8]` in the same tenure as `.unchanged`, still permits tail/complement/length
updates, and publishes `[1,2,3,4]`; a fresh grant in generation 2 accepts `[5,6,7,8]`; and a
serialized route retains multi-write edits before consumption. -/
theorem native_write_once_history_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m0 : Message := { id := id, kind := .publish, source := src, encoding := some 0 }
    let nRt : Route :=
      { number := 31, source := src, storage := .zeroCopy, wire := .native 3 4 4,
        maxBytes := 4, alignment := 4, slots := 1, fixed := true, encoding := 0 }
    let nCap : Capability :=
      { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1, layouts := [3] }
    let nh : Handle := ⟨nRt, nCap, by decide⟩
    let p0 : Pool := (initial nh).getD { bound := (nRt, nCap), cells := [] }
    let k1 : Key := ⟨31, 0, 1⟩
    let p1 := advance nh p0 (.grant 4 m0)
    let p2 := advance nh p1 (.edit k1 (.write [1, 2, 3, 4]))
    let p3 := advance nh p2 (.edit k1 (.write [5, 6, 7, 8]))
    let p4 := ([.edit k1 .initializeTail, .edit k1 (.fill []),
      .edit k1 (.length (some 4)), .send k1 31 .normal] : List Event).foldl (advance nh) p3
    let t1 : Ticket := ⟨k1, 0⟩
    let pDrained := ([.receive 0 false .normal, .drop t1, .complete t1] : List Event).foldl
      (advance nh) p4
    let k2 : Key := ⟨31, 0, 2⟩
    let pFresh := ([.grant 4 m0, .edit k2 (.write [5, 6, 7, 8])] : List Event).foldl
      (advance nh) pDrained
    let sRt : Route :=
      { number := 32, source := src, storage := .zeroCopy, wire := .serialized,
        maxBytes := 4, alignment := 4, slots := 1, encoding := 9 }
    let sCap : Capability := { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1 }
    let sh : Handle := ⟨sRt, sCap, by decide⟩
    let sm0 : Message := { id := id, kind := .publish, source := src, encoding := some 9 }
    let sp0 : Pool := (initial sh).getD { bound := (sRt, sCap), cells := [] }
    let sk : Key := ⟨32, 0, 1⟩
    let sp2 := ([.grant 4 sm0, .edit sk (.write [1, 2]),
      .edit sk (.write [3, 4, 5])] : List Event).foldl (advance sh) sp0
    outcome nh p2 (.edit k1 (.write [5, 6, 7, 8])) = .unchanged ∧
    p3 = p2 ∧
    lookup nh p4 k1 = some (.shared { m0 with payload := some [1, 2, 3, 4] }) ∧
    (match lookup nh pFresh k2 with
      | some (.writer w) => w.nativeWritten && w.sample.message.payload == some [5, 6, 7, 8]
      | _ => false) = true ∧
    (match lookup sh sp2 sk with
      | some (.writer w) => !w.nativeWritten && w.sample.message.payload == some [3, 4, 5]
      | _ => false) = true := by
  decide +kernel

/-- Grant status distinguishes a fresh tenure, over-size refusal and a depleted pool.
A failed send consumes its writer and a stale retry reports a different failure. -/
theorem checked_step_regression :
    let src : Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
    let r : Route := { number := 32, source := src, storage := .zeroCopy, maxBytes := 4,
                       alignment := 4, slots := 1, encoding := 9 }
    let c : Capability := { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1 }
    let h : Handle := ⟨r, c, by decide⟩
    let m : Message := { id := ⟨0x03E87000,0x8000000000000001⟩, source := src, kind := .publish }
    let p : Pool := { bound := (r, c), cells := [{}] }
    let k : Key := ⟨32, 0, 1⟩
    let grantOne := stepChecked h p (.grant 4 m)
    let failed := stepChecked h grantOne.2 (.send k 33 .normal)
    grantOne.1 = .granted k ∧
      stepChecked h p (.grant 5 m) = (.code .invalidArgument, p) ∧
      (stepChecked h grantOne.2 (.grant 4 m)).1 = .code .resourceExhausted ∧
      failed.1 = .code .invalidArgument ∧ failed.2.returns = 1 ∧
      stepChecked h failed.2 (.send k 32 .normal) = (.code .failedPrecondition, failed.2) := by
  decide +kernel

end UPProtocol.Transport.ZeroCopy
