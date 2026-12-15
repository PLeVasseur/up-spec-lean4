import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Zero-Copy closure, tenure safety and cooperative cleanup

## Main definitions

* `Pool`, `grant`, `edit`, `submit`, `readHeld`, `encode`, `advance`, `drain`.

## Main theorems

* `ticket_pins`, `history_consistent`, `never_publish`, `cooperative_schedule`.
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
  simp only [step,finishCall,running,borrowed,beq_self_eq_true,ite_true]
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
    refine unchanged_evolves p (step h p .returned) rfl ?_
    simp [step,finishCall,running,borrowed]
  have changed : step h p .returned ≠ p := by
    intro eq
    rw [eq,running] at idle
    contradiction
  simp [advance,outcome,pass,ev,changed,moved]

/-- Every accepted transaction preserves unique custody, pinned generations and pool size. -/
theorem advance_consistent (h : Handle) (p : Pool) (e : Event) (ok : consistent h p) :
    consistent h (advance h p e) = true := by
  dsimp only [advance]
  split
  · rename_i test
    exact (Bool.and_eq_true_iff.mp test).1
  · exact ok

/-- The custody invariant holds after arbitrary edits, sends, returns and teardown. -/
theorem history_consistent (h : Handle) (p : Pool) (es : List Event) (ok : consistent h p) :
    consistent h (es.foldl (advance h) p) = true := by
  induction es generalizing p with
  | nil => exact ok
  | cons e es ih => exact ih _ (advance_consistent h p e ok)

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

/-- No event in the checked machine can reopen a closed route. -/
theorem closed_absorbing (h : Handle) (p : Pool) (e : Event) (closed : p.port.closed) :
    (advance h p e).port.closed = true := by
  dsimp only [advance]
  split
  · rename_i checks
    have ev := (Bool.and_eq_true_iff.mp checks).2
    simp [evolves,closed] at ev
    exact ev.1
  · exact closed

/-- No suffix of a closed route history can report successful publication. -/
theorem never_publish (h : Handle) (p : Pool) (es : List Event) (k : Key) (r : Nat)
    (ev : Signal) (closed : p.port.closed) :
    (submit h (es.foldl (advance h) p) k r ev).1 = .notFound := by
  induction es generalizing p with
  | nil => simp [submit,closed]
  | cons e es ih => exact ih _ (closed_absorbing h p e closed)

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
    (pending : p.port.pending = ts) :
    ((ts.map Event.complete).foldl (step h) p).port = { p.port with pending := [] } := by
  induction ts generalizing p with
  | nil => change p.port = { p.port with pending := [] }; rw [← pending]
  | cons t ts ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (by simp [step, cleanup, pending, reconcile])]
    simp [step, cleanup, pending, reconcile]

/-- Under cooperative release, each held head can actually be dropped and serviced. -/
theorem held_drain (h : Handle) (ts : List Ticket) (p : Pool)
    (idle : p.port.running = none) (held : p.port.held = ts) :
    ((ts.flatMap (fun t => [Event.drop t,.complete t])).foldl (step h) p).port =
      { p.port with held := [] } := by
  induction ts generalizing p with
  | nil => change p.port = { p.port with held := [] }; rw [← held]
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    let q := step h (step h p (.drop t)) (.complete t)
    have port : q.port = { p.port with held := ts } := by
      simp [q, step, drop, cleanup, held, idle, reconcile]
    exact (ih q (by simp [port,idle]) (by simp [port])).trans (by simp [port])

/-- Existential ticket cleanup bound with an empty queue and quiescent callbacks. -/
theorem cooperative_schedule (h : Handle) (p : Pool) (idle : p.port.running = none)
    (swept : p.port.queued = []) :
    ∃ es : List Event, es.length ≤ 2 * p.port.tickets.length ∧
      (es.foldl (step h) p).port.tickets = [] := by
  refine ⟨drain p, ?_, ?_⟩
  · rw [drain_cost]
    simp [Port.tickets,swept]
    omega
  · unfold drain
    rw [List.foldl_append]
    have first := held_drain h _ p idle rfl
    rw [pending_drain h _ _ (by rw [first])]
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

/-- Closure prevents callback entry even after later edits, cancellations or cleanup. -/
theorem never_callback (h : Handle) (p : Pool) (es : List Event) (i : Nat)
    (closed : p.port.closed) :
    takeNext h (es.foldl (advance h) p).port i true = .error .notFound := by
  induction es generalizing p with
  | nil =>
    simp only [List.foldl_nil, takeNext, closed]
    rfl
  | cons e es ih => exact ih _ (closed_absorbing h p e closed)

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
    callbacks h.route ((takeNext h s i push ev).toOption.map Prod.snd |>.getD s) := by
  cases mode : h.route.delivery <;> cases push <;>
    simp [takeNext,mode,callbacks] at ok ⊢
  all_goals
    repeat' first | exact ok | rfl | split
  all_goals simp_all
  cases eq : s.sink <;> simp_all [Except.toOption]

/-- The raw event function preserves the callback pin without consulting the ledger checker. -/
theorem raw_pins (h : Handle) (p : Pool) (e : Event) (ok : callbacks h.route p.port) :
    callbacks h.route (step h p e).port := by
  cases e with
  | returned =>
    cases mode : h.route.delivery <;> cases active : p.port.running <;>
      simp_all [callbacks,step,finishCall]
  | control cmd caller =>
    simp only [step,reconcile,control]
    repeat' first | exact ok | split
  | complete t =>
    simp only [step,reconcile,cleanup]
    split <;> exact ok
  | drop t =>
    cases mode : h.route.delivery <;> cases active : p.port.running <;>
      simp_all [callbacks,step,drop]
    all_goals split <;> simp_all <;> grind
  | receive i push ev => exact receive_callbacks _ _ _ _ _ ok
  | giveBack k => simpa only [step,back_port] using ok
  | send k r ev => simpa only [step,submit_callbacks] using ok
  | grant n m =>
    simp only [step,grant,Bind.bind,Except.bind]
    repeat' first | exact ok | split
  | edit k op =>
    simp only [step,edit,Bind.bind,Option.bind,guard]
    repeat' first | exact ok | split

/-- Raw histories cannot manufacture an unpinned borrowed invocation. -/
theorem raw_history_pins (h : Handle) (p : Pool) (es : List Event)
    (ok : callbacks h.route p.port) : callbacks h.route (es.foldl (step h) p).port := by
  induction es generalizing p with
  | nil => exact ok
  | cons e es ih => exact ih _ (raw_pins h p e ok)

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

private def cellEvolves (a b : Cell) : Bool :=
  a.generation < b.generation || (a.generation == b.generation &&
    match a.owner, b.owner with
    | .free, .free | .shared _, .free => true
    | .writer w₁, .writer w₂ => !w₁.nativeWritten || w₂.nativeWritten
    | .writer _, _ => true
    | .shared x, .shared y => x == y
    | _, _ => false)

private theorem advance_cell_evolves (h : Handle) (p : Pool) (e : Event) (i : Nat) (c : Cell)
    (hCons : consistent h p = true) (hAt : p.cells[i]? = some c) :
    ∃ c', (advance h p e).cells[i]? = some c' ∧ cellEvolves c c' = true := by
  have hCons1 := advance_consistent h p e hCons
  have hL := consistent_cells_len h p hCons
  have hL1 := consistent_cells_len h (advance h p e) hCons1
  have hlt : i < p.cells.length := (List.getElem?_eq_some_iff.mp hAt).choose
  have hlt1 : i < (advance h p e).cells.length := by omega
  have hEv : evolves p (advance h p e) = true := by
    dsimp only [advance]
    split
    · rename_i hCh; exact (Bool.and_eq_true_iff.mp hCh).2
    · exact unchanged_evolves p p rfl rfl
  have hZip : (p.cells[i], (advance h p e).cells[i]) ∈ p.cells.zip (advance h p e).cells := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]
  simp only [evolves, Bool.and_eq_true, List.all_eq_true] at hEv
  have hPair := hEv.2 _ hZip
  have hEq : p.cells[i] = c := Option.some.inj (by simpa [hlt] using hAt)
  rw [hEq] at hPair
  exact ⟨(advance h p e).cells[i], by simp [hlt1], hPair⟩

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

/-- Across any `advance` history from a consistent pool, every cell evolves monotonically:
generations never decrease, no released/shared cell reverts to a writer in the same generation,
and `nativeWritten` stays `true` throughout a writer tenure, resetting only on a fresh grant. -/
theorem native_written_monotone_history (h : Handle) (p : Pool) (es : List Event)
    (i g : Nat) (w₁ w₂ : Slot) (hCons : consistent h p = true)
    (h1 : p.cells[i]? = some ⟨g, .writer w₁⟩)
    (h2 : (es.foldl (advance h) p).cells[i]? = some ⟨g, .writer w₂⟩)
    (hDone : w₁.nativeWritten = true) : w₂.nativeWritten = true := by
  have hChain : ∀ (q : Pool) (xs : List Event) (cA cB : Cell),
      consistent h q = true → q.cells[i]? = some cA →
      (xs.foldl (advance h) q).cells[i]? = some cB → cellEvolves cA cB = true := by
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
      obtain ⟨cM, hM, hEv⟩ := advance_cell_evolves h q x i cA hCq hA
      exact cellEvolves_trans hEv (ih _ cM cB (advance_consistent h q x hCq) hM hB)
  have hRel := hChain p es ⟨g, .writer w₁⟩ ⟨g, .writer w₂⟩ hCons h1 h2
  simp [cellEvolves, hDone] at hRel
  exact hRel

/-- Regression (`CA-04-B09`, `req~wire-native-in-place~1`): on a fixed 4-byte native Zero-Copy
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

end UPProtocol.Transport.ZeroCopy
