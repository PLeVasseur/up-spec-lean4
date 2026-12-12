import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Zero-Copy closure, tenure safety and cooperative cleanup

## Main definitions

* `Pool`, `grant`, `edit`, `submit`, `readHeld`, `encode`, `advance`, `drain`.

## Main theorems

* `ticket_pins`, `history_consistent`, `never_publish`, `cooperative_schedule`.

## up-spec References

* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-loan-at-least-requested~1`
  * `req~utransport-zerocopy-loan-set-length-refusal-no-change~1`
* `up-l1/utransport-zerocopy/receive-and-teardown.adoc`
  * `req~utransport-zerocopy-teardown-held-loan-send-not-found~1`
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
    0 < address r i ∧ address r i + r.stride ≤ address r j := by
  unfold address
  constructor
  · exact Nat.mul_pos (by omega) pos
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A stale generation cannot obtain even the custody descriptor. -/
theorem stale_rejected (h : Handle) (p : Pool) (k : Key) (c : Cell)
    (atIndex : p.cells[k.index]? = some c) (stale : c.generation ≠ k.generation) :
    lookup h p k = none := by
  by_cases route : k.route = h.route.number <;> simp [lookup, guard, atIndex, stale, route]

/-- An oversized setter is atomic, including on a frozen sample. -/
theorem length_atomic (w : Slot) (n : Nat) (big : n > w.extent) :
    record w (some n) = (.invalidArgument,w) := by simp [record,big]

/-- U08. A 64-byte grant can accommodate a request and recording of 48 bytes. -/
theorem rounding_counterexample (r : Route) (m : Message) (bound : r.maxBytes = 64)
    (bytes : m.bytes.length = 48) :
    exactSize { r with fixed := true } ⟨48,64,some 48,{ message := m },[]⟩ = true := by
  simp [exactSize, bound, bytes]

/-- U08. A successful present fixed frame records the request, even with rounding. -/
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
  by_cases bound : p.bound = h.route <;> by_cases eq : k.route = h.route.number <;>
    simp [giveBack,lookup,guard,bound,eq,List.getElem?_set_self lt] <;> rfl

/-- Size known to exceed the bound leaves every slot untouched. -/
theorem exact_oversize (h : Handle) (p : Pool) (m : Message) (n : Nat)
    (codec : Nat → Option Bytes) (openRoute : p.port.closed = false)
    (big : h.route.maxBytes < n) : encode h p m n codec = (.outOfRange,p) := by
  simp [encode, openRoute, big]

/-- No tickets exist initially and each declared physical cell starts free. -/
theorem initial_consistent (h : Handle) (p : Pool) (ok : initial h = some p) :
    consistent h p = true := by
  unfold initial at ok
  split at ok <;> simp at ok
  subst p
  simp [consistent, Port.tickets, List.all_eq_true]
  intro c i mem
  have m := List.mem_zipIdx mem
  have cell : c ∈ List.replicate h.route.slots ({} : Cell) := m.2.2 ▸ List.getElem_mem _
  have eq := (List.mem_replicate.mp cell).2
  subst c
  simp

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
  by_cases closed : p.port.closed || h.route.storage != .zeroCopy || p.bound != h.route
  · simp [grant, closed] at granted
    contradiction
  by_cases big : n > h.route.maxBytes
  · simp [grant, closed, big] at granted
    contradiction
  cases found : p.cells.zipIdx.find? (fun x => available h x.1) with
  | none =>
    simp [grant, closed, big, found] at granted
  | some x =>
    obtain ⟨c,i⟩ := x
    have lt := (List.mem_zipIdx (List.mem_of_find?_eq_some found)).2.1
    simp at lt
    simp [grant, closed, big, found] at granted
    cases granted
    have bound : p.bound = h.route := by simp at closed; exact closed.2
    simp [giveBack, lookup, guard, bound, List.getElem?_set_self lt]

/-- Any failing encoder after a successful grant returns the writer once, still unexposed. -/
theorem failed_encode_returns (h : Handle) (p q : Pool) (k : Key) (n : Nat) (m : Message)
    (granted : grant h p n { m with encoding := some h.route.encoding } = .ok (k,q))
    (openRoute : p.port.closed = false) (ok : n ≤ h.route.maxBytes) :
    let result := encode h p m n (fun _ => none)
    result.1 = .invalidArgument ∧ result.2.returns = p.returns + 1 ∧
      giveBack h result.2 k = none := by
  obtain ⟨a,back,amount⟩ := grant_has_return _ _ _ _ _ _ granted
  have spent := (give_back_once h q a k back).2
  simp [encode, openRoute, Nat.not_lt.mpr ok, granted, back, amount, spent]

/-- A ticket outside the held set cannot cause a decoder call. -/
theorem unheld_no_decode (h : Handle) (p : Pool) (t : Ticket)
    (gone : t ∉ p.port.held) (codec : Bytes → Option Bytes) :
    (readHeld h p t true codec).calls = 0 := by
  simp [readHeld, read, gone, guard]
  rfl

/-- Every slot starts on an alignment multiple, including an empty payload's slot. -/
theorem aligned_address (r : Route) (i : Nat) : address r i % r.alignment = 0 := by
  simp [address, Route.stride, ← Nat.mul_assoc]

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

end UPProtocol.Transport.ZeroCopy
