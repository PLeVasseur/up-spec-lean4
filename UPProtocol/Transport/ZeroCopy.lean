import UPProtocol.Transport.PayloadPaths

/-!
# Zero-Copy storage, reader credits and teardown

Each slot counts once across all readers. Iceoryx2.hBeforeReserved treats the distinct receive-side H debit.

* up-l1/utransport-zerocopy/wire-formats-and-library-duties.adoc
  req~sdk-lending-loan-no-free-slot~1, req~sdk-lending-loan-too-large~1
  req~sdk-lending-unknown-route-loan~1, req~sdk-lending-encode-failure-loan-released~1
  req~sdk-lending-send-failure-loan-ended~1
* up-l1/utransport-zerocopy/overview-slots-and-send.adoc
  req~utransport-zerocopy-loan-payload-initially-absent~1, req~utransport-zerocopy-loan-set-length-present~1
  req~utransport-zerocopy-loan-set-length-over-capacity-refused~1, req~utransport-zerocopy-loan-set-length-refusal-no-change~1
  req~utransport-zerocopy-loan-clear-payload-absent~1, req~utransport-zerocopy-loan-no-free-slot~1
  req~utransport-zerocopy-loan-too-large~1, req~utransport-zerocopy-send-no-copy~1
  req~utransport-zerocopy-send-published~1, req~utransport-zerocopy-send-failure-slot-back~1
  req~utransport-zerocopy-send-no-receivers-published~1, req~utransport-zerocopy-send-failure-reported~1
  req~utransport-zerocopy-send-full-refused~1, req~utransport-zerocopy-loan-from-route-storage~1
  req~utransport-zerocopy-send-error-cause~1, req~utransport-zerocopy-send-multi-receiver-overflow~1
* up-l1/utransport-zerocopy/receive-and-teardown.adoc
  req~utransport-zerocopy-unknown-route-grant-not-found~1, req~utransport-zerocopy-receive-in-arrival-slot~1
  req~utransport-zerocopy-receive-read-only~1, req~utransport-zerocopy-teardown-held-frames-valid~1
  req~utransport-zerocopy-teardown-held-loans-valid~1, req~utransport-zerocopy-teardown-held-loan-send-not-found~1
  req~utransport-zerocopy-teardown-no-sink-call~1, req~utransport-zerocopy-teardown-waits-running~1
  req~utransport-zerocopy-teardown-queued-returned~1, req~utransport-zerocopy-teardown-repeat-noop~1
* up-l1/bindings/zerocopy.adoc
  def~p1-deferred-return~1, req~binding-lending-send-consumes~1
  req~binding-lending-send-no-safe-write-after~1, req~binding-lending-frame-drop-returns~1
  req~binding-lending-frame-drop-returns-once~1, req~binding-lending-frame-drop-return-channel~1
  req~binding-lending-send-ends-once~1, req~binding-lending-unsent-loan-given-back~1
  req~binding-lending-unsent-loan-given-back-once~1, req~binding-lending-frame-readable~1
  req~binding-lending-frame-unwritten~1, req~binding-lending-lent-storage~1
  req~binding-lending-loan-apart-from-frames~1
* up-l1/bindings/common.adoc
  req~binding-lending-initialized-extent~1, req~binding-lending-handoff-waits-binding-fact~1
-/

namespace UPProtocol.Transport.ZeroCopy

/-- A raw grant checks the route and size before checking available slots. -/
def grantCode (known : Bool) (requested limit free : Nat) : UCode :=
  if !known then .notFound
  else if requested > limit then .invalidArgument
  else if free = 0 then .resourceExhausted
  else .ok

/-- A permanent size failure wins over transient exhaustion. -/
theorem oversized (n limit free : Nat) (h : limit < n) :
    grantCode true n limit free = .invalidArgument := by simp [grantCode, h]

/-- Logical presence and length are independent of the physical extent. -/
def recordLength (extent : Nat) (old requested : Option Nat) : UCode × Option Nat :=
  if requested.getD 0 > extent then (.invalidArgument, old) else (.ok, requested)

/-- An oversized setter is atomic. It cannot toggle presence or truncate. -/
theorem lengthAtomic (extent n old) (h : extent < n) :
    recordLength extent old (some n) = (.invalidArgument, old) := by
  simp [recordLength, h]

#guard grantCode true 0 0 1 = .ok
#guard grantCode false 9 8 0 = .notFound
#guard grantCode true 9 8 0 = .invalidArgument
#guard grantCode true 8 8 0 = .resourceExhausted
#guard recordLength 0 none (some 0) = (.ok, some 0)
#guard recordLength 1 (some 0) (some 2) = (.invalidArgument, some 0)

/-- Observable storage phases. Retired means reclaimable, before the next grant. -/
inductive Phase where
  | free | reserved | inFlight | leased | retired
  deriving DecidableEq

/-- One receiver credit. Pending has lost read access but still pins the slot. -/
inductive Ticket where
  | queued | held | pending | returned
  deriving DecidableEq

-- SPEC-GAP [L02-GAP-02]: Use a finite, reserved fan-out before exposing a slot.
-- These delivery tickets are distinct from iceoryx2's receive-side H charges.
/-- The private writer may reserve a publication plan once. Publishing consumes
    that plan and replaces all write access with one ticket per admitted reader. -/
inductive State where
  | free
  | writer (plan : Option Nat)
  | shared (tickets : List Ticket)
  deriving DecidableEq

/-- Retire only after all deliveries and deferred returns have completed. -/
def phase : State → Phase
  | .free => .free
  | .writer _ => .reserved
  | .shared tickets =>
    if tickets.all (· == .returned) then .retired
    else if tickets.any (fun t => t == .held || t == .pending) then .leased else .inFlight

-- SPEC-GAP [L02-GAP-03]: Use non-wrapping generations local to a fixed pool index.
/-- The pool index identifies storage. Each subsequent use gets a fresh generation. -/
structure Slot where
  generation : Nat
  state : State
  deriving DecidableEq

/-- State changes on one published ticket, including deferred cleanup. -/
inductive Action where
  | lease | release | finish | cancelQueued
  deriving DecidableEq

/-- The binding may cancel only unhanded deliveries. -/
def change : Action → Ticket → Option Ticket
  | .lease, .queued => some .held
  | .release, .held => some .pending
  | .finish, .pending | .cancelQueued, .queued => some .returned
  | _, _ => none

/-- Each update validates one existing ticket and leaves adjacent readers alone. -/
def update (ts : List Ticket) (i : Nat) (a : Action) : Option (List Ticket) := do
  let old ← ts[i]?
  let next ← change a old
  return ts.set i next

/-- Internal operations. Abort gives back an unsent loan. Publication requires
    both initialization facts. Before-exposure failure consumes the writer too. -/
inductive Event where
  | grant
  | credit (receivers : Nat)
  | publish (libraryInitialized bindingInitialized : Bool)
  | abort
  | useTicket (index : Nat) (action : Action)
  | reclaim
  deriving DecidableEq

/-- A checked state transition. None denotes a rejected internal operation.
    A slot with outstanding returns is never eligible for reclamation. -/
def advance (s : Slot) (e : Event) : Option Slot :=
  match s.state, e with
  | .free, .grant => some ⟨s.generation, .writer none⟩
  | .writer none, .credit n => some ⟨s.generation, .writer (some n)⟩
  | .writer (some n), .publish true true =>
    some ⟨s.generation, .shared (List.replicate n .queued)⟩
  | .writer _, .abort => some ⟨s.generation + 1, .free⟩
  | .shared ts, .useTicket i a =>
    (update ts i a).map (fun next => ⟨s.generation, .shared next⟩)
  | .shared ts, .reclaim =>
    if ts.all (· == .returned) then some ⟨s.generation + 1, .free⟩ else none
  | _, _ => none

/-- A capability scoped to this index must match the current generation. -/
def step (s : Slot) (g : Nat) (e : Event) : Option Slot :=
  if g = s.generation then advance s e else none

/-- A mismatched generation cannot operate, even if the phase matches again. -/
theorem staleRejected (s : Slot) (g : Nat) (e : Event) (h : g ≠ s.generation) :
    step s g e = none := by simp [step, h]

/-- Publishing is possible only from a credited writer with both extents ready. -/
theorem creditBeforePublish (s t : Slot) (g : Nat) (l b : Bool)
    (h : step s g (.publish l b) = some t) :
    l ∧ b ∧ ∃ n, s.state = .writer (some n) ∧
      t.state = .shared (List.replicate n .queued) := by
  unfold step at h
  split at h <;> try contradiction
  unfold advance at h
  split at h <;> simp_all
  rw [← h]

/-- Sending a held slot on a torn-down route still consumes it. -/
def sendClosed (s : Slot) (g : Nat) : Option (UCode × Slot) :=
  (step s g .abort).map (fun next => (.notFound, next))

/-- A failed post-teardown send cannot leave the old handle writable. -/
theorem closedConsumed (g plan) :
    sendClosed ⟨g, .writer plan⟩ g = some (.notFound, ⟨g+1, .free⟩) ∧
    step ⟨g+1, .free⟩ g .grant = none := by
  simp [sendClosed, step, advance]

/-- A read requires both a current generation and an outstanding lease. -/
def readable (s : Slot) (g i : Nat) : Bool :=
  match s.state with
  | .shared ts => decide (s.generation = g ∧ ts[i]? = some .held)
  | _ => false

/-- A successful ticket operation touches only the addressed reader. -/
theorem otherReader (ts us : List Ticket) (i j : Nat) (a : Action) (ne : i ≠ j)
    (h : update ts i a = some us) : us[j]? = ts[j]? := by
  simp [update, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact List.getElem?_set_ne ne

/-- Every handed-out lease is unique for this receiver and tenure. -/
theorem noDoubleLease (ts us : List Ticket) (i : Nat) (h : update ts i .lease = some us) :
    us[i]? = some .held ∧ update us i .lease = none := by
  simp [update, Option.bind_eq_some_iff] at h
  obtain ⟨old, atIndex, next, ok, rfl⟩ := h
  have bound : i < ts.length := by grind
  cases old <;> simp [change] at ok
  subst next
  simp [update, List.getElem?_set_self bound, change]

/-- A released lease is neither readable nor releasable again, even before cleanup. -/
theorem noUseAfterRelease (ts us : List Ticket) (g i : Nat)
    (h : update ts i .release = some us) :
    readable ⟨g, .shared us⟩ g i = false ∧ update us i .release = none ∧
    us[i]? = some .pending := by
  simp [update, Option.bind_eq_some_iff] at h
  obtain ⟨old, atIndex, next, ok, rfl⟩ := h
  have bound : i < ts.length := by grind
  cases old <;> simp [change] at ok
  subst next
  simp [readable, update, List.getElem?_set_self bound, change]

/-- Deferred or completed leases cannot be revived by any later ticket change. -/
theorem staysReleased (ts us : List Ticket) (i j : Nat) (a : Action)
    (ended : ts[i]? = some .pending ∨ ts[i]? = some .returned)
    (h : update ts j a = some us) :
    us[i]? = some .pending ∨ us[i]? = some .returned := by
  by_cases same : j = i
  · subst j
    rcases ended with p | p <;> cases a <;> simp [update, p, change] at h
    subst us
    have bound : i < ts.length := by grind
    simp [List.getElem?_set_self bound]
  · rw [otherReader ts us j i a same h]
    exact ended

/-- Even a single live or pending reader prevents recycling the backing slot. -/
theorem pinned (ts : List Ticket) (g : Nat) (x : Ticket) (hx : x ∈ ts)
    (busy : x ≠ .returned) : step ⟨g, .shared ts⟩ g .reclaim = none := by
  have blocked : ¬ ts.all (· == Ticket.returned) = true := by
    intro h
    have eq := List.all_eq_true.mp h x hx
    cases x <;> simp_all
  simp [step, advance, blocked]

/-- Reclaim once, never twice. Even a new grant at the same index cannot
    resurrect an old ticket or permit a stale operation. -/
theorem noDoubleFree (s t : Slot) (g : Nat) (h : step s g .reclaim = some t) :
    t = ⟨g+1, .free⟩ ∧ step t t.generation .reclaim = none ∧
    ∀ e, step ⟨t.generation, .writer none⟩ g e = none := by
  unfold step at h
  split at h <;> try contradiction
  unfold advance at h
  split at h <;> simp_all [step, advance]
  simp [← h.2]

/-- Count physical slots by phase, independently of the number of readers. -/
def count (p : Phase) (slots : List Slot) : Nat :=
  slots.countP (fun s => decide (phase s.state = p))

/-- Updating a fixed pool index cannot add or remove storage. -/
def poolStep (pool : List Slot) (i g : Nat) (e : Event) : Option (List Slot) := do
  let s ← pool[i]?
  let t ← step s g e
  return pool.set i t

/-- Every physical slot belongs to exactly one of the five capacity buckets. -/
theorem partition (pool : List Slot) :
    count .free pool + count .reserved pool + count .inFlight pool +
    count .leased pool + count .retired pool = pool.length := by
  induction pool with
  | nil => rfl
  | cons s rest ih =>
    cases h : phase s.state <;> simp [count, h] at * <;> omega

/-- Each successful transition preserves the original declared capacity. -/
theorem conserved (pool after : List Slot) (i g : Nat) (e : Event)
    (h : poolStep pool i g e = some after) :
    count .free after + count .reserved after + count .inFlight after +
    count .leased after + count .retired after = pool.length := by
  rw [partition]
  simp [poolStep, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact List.length_set

-- SPEC-GAP [L02-GAP-04]: Bound the local teardown sweep after callbacks quiesce.
-- Draining owners additionally requires client release and scheduled cleanup.
/-- After admission closes, cancel queued deliveries only. A caller's writer
    and every handed-out lease and pending cleanup remain pinned. -/
def closeSlot (s : Slot) : Slot :=
  match s.state with
  | .shared ts =>
    ⟨s.generation, .shared (ts.map (fun t => if t = .queued then .returned else t))⟩
  | _ => s

/-- A closed route still permits every previously authorized read. -/
theorem heldSurvives (s : Slot) (g i : Nat) :
    readable (closeSlot s) g i = readable s g i := by
  cases s with
  | mk gen st =>
    cases st with
    | shared ts =>
      cases h : ts[i]? with
      | none => simp [closeSlot, readable, h]
      | some t => cases t <;> simp [closeSlot, readable, h]
    | _ => rfl

/-- One scheduling quantum processes one slot of the finite route inventory. -/
def sweep : Nat → List Slot → Option (List Slot)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, s :: rest => (sweep fuel rest).map (closeSlot s :: ·)

/-- A complete local teardown scan needs at most capacity quanta, even with leaks. -/
theorem boundedTeardown (pool : List Slot) :
    sweep pool.length pool = some (pool.map closeSlot) := by
  induction pool with
  | nil => rfl
  | cons s rest ih => simp [sweep, ih]

/-- A second teardown scan has no effect. -/
theorem closeIdempotent (s : Slot) : closeSlot (closeSlot s) = closeSlot s := by
  cases s with
  | mk gen st =>
    cases st with
    | shared ts =>
      simp only [closeSlot, List.map_map, Slot.mk.injEq, State.shared.injEq, true_and]
      apply List.map_congr_left
      intro x _
      cases x <;> rfl
    | _ => rfl

/-- Replay a sequence of events on one capability. The first invalid step stops it. -/
def run (s : Slot) (g : Nat) : List Event → Option Slot
  | [] => some s
  | e :: rest => (step s g e).bind (fun next => run next g rest)

private def initial : Slot := ⟨0, .free⟩
private def publishTwo : List Event := [.grant, .credit 2, .publish true true]
private def readers := publishTwo ++ [.useTicket 0 .lease, .useTicket 1 .lease]
private def releaseOne := readers ++ [.useTicket 0 .release, .useTicket 0 .finish]
private def retired := releaseOne ++ [.useTicket 1 .release, .useTicket 1 .finish]

#guard run initial 0 [.grant] = some ⟨0, .writer none⟩
#guard run initial 0 [.grant, .publish true true] = none
#guard run initial 0 [.grant, .credit 1, .publish true false] = none
#guard run initial 0 [.grant, .abort, .abort] = none
#guard (run initial 0 publishTwo).map (phase ·.state) = some .inFlight
#guard (run initial 0 readers).map (phase ·.state) = some .leased
#guard run initial 0 (readers ++ [.useTicket 0 .lease]) = none
#guard run initial 0 (releaseOne ++ [.reclaim]) = none
#guard run initial 0 (releaseOne ++ [.useTicket 0 .lease]) = none
#guard run initial 0 (releaseOne ++ [.useTicket 1 .release, .reclaim]) = none
#guard (run initial 0 retired).map (phase ·.state) = some .retired
#guard run initial 0 (retired ++ [.reclaim]) = some ⟨1, .free⟩
#guard run ⟨1, .free⟩ 0 [.grant] = none
#guard run ⟨1, .free⟩ 1 [.grant, .credit 0, .publish true true, .reclaim] = some ⟨2, .free⟩
#guard poolStep [initial, initial] 1 0 .grant = some [initial, ⟨0, .writer none⟩]
#guard poolStep [initial] 1 0 .grant = none
#guard sweep 1 [⟨0, .shared [.queued, .held]⟩] = some [⟨0, .shared [.returned, .held]⟩]
#guard sweep 0 [initial] = none

/-- A cooperative schedule, with one client release per held ticket and one
    binding completion per pending return. No event forces a client release. -/
def drain (i : Nat) : List Ticket → List Event
  | [] => [.reclaim]
  | .queued :: rest => .useTicket i .cancelQueued :: drain (i+1) rest
  | .held :: rest => .useTicket i .release :: .useTicket i .finish :: drain (i+1) rest
  | .pending :: rest => .useTicket i .finish :: drain (i+1) rest
  | .returned :: rest => drain (i+1) rest

/-- Each receiver costs at most two events, followed by a single reclaim. -/
theorem drainBound (i : Nat) (ts : List Ticket) :
    (drain i ts).length ≤ 2 * ts.length + 1 := by
  induction ts generalizing i with
  | nil => simp [drain]
  | cons t rest ih =>
    specialize ih (i+1)
    cases t <;> simp [drain] <;> omega

/-- One cleanup event addresses the first outstanding position after a finished prefix. -/
theorem updateAtCursor (i : Nat) (x : Ticket) (rest : List Ticket) (a : Action) :
    update (List.replicate i .returned ++ x :: rest) i a =
      (change a x).map (fun t => List.replicate i .returned ++ t :: rest) := by
  have bound : (List.replicate i Ticket.returned).length ≤ i := by simp
  simp [update, List.set_append_right _ _ bound]
  cases change a x <;> rfl

/-- With the first i returns complete, the remaining schedule really executes
    through the normal transition function and produces the next generation. -/
theorem drainFrom (g i : Nat) (ts : List Ticket) :
    run ⟨g, .shared (List.replicate i .returned ++ ts)⟩ g (drain i ts) =
      some ⟨g+1, .free⟩ := by
  induction ts generalizing i with
  | nil => simp [run, drain, step, advance]
  | cons t rest ih =>
    specialize ih (i+1)
    rw [List.replicate_succ', List.append_assoc, List.singleton_append] at ih
    cases t <;> simp [run, drain, step, advance, updateAtCursor, change, ih]

/-- Conditional progress through all releases, including clients and middleware.
    Forgetting a lease violates the schedule premise and preserves the pin. -/
theorem boundedReclamation (g : Nat) (ts : List Ticket) :
    ∃ events, events.length ≤ 2 * ts.length + 1 ∧
      run ⟨g, .shared ts⟩ g events = some ⟨g+1, .free⟩ := by
  exact ⟨drain 0 ts, drainBound 0 ts, by simpa using drainFrom g 0 ts⟩

#guard run ⟨7, .shared [.held, .queued, .pending, .returned]⟩ 7
  (drain 0 [.held, .queued, .pending, .returned]) = some ⟨8, .free⟩
#guard run ⟨7, .shared [.held]⟩ 7 [.useTicket 0 .finish, .reclaim] = none

/-- Fault-free refuse-newest policy on an already prepared route. Each true
    capacity bit reserves one reader. The zero-receiver case publishes too. -/
def planReaders (capacity : List Bool) : Option Nat :=
  if capacity.isEmpty || capacity.any id then some (capacity.count true) else none

/-- A single full receiver cannot prevent service to a ready neighbor. -/
theorem partialCapacity (capacity : List Bool) (room : true ∈ capacity) :
    planReaders capacity = some (capacity.count true) := by
  simp [planReaders, List.any_eq_true, room]

/-- Result observed by the binding. Even a failed publication may have exposed
    the slot to readers. Both publication paths require initialized extents. -/
inductive Send where
  | published | failedAfterExposure | full | closed
  deriving DecidableEq

/-- A representative post-exposure fault uses Unavailable. A route-full
    refusal and a closed route consume the writer without exposing bytes. -/
def submit (s : Slot) (g : Nat) (result : Send) : Option (UCode × Slot) :=
  match result with
  | .closed => sendClosed s g
  | .full => (step s g .abort).map (fun t => (.resourceExhausted, t))
  | .published | .failedAfterExposure =>
    let code := if result = .published then UCode.ok else .unavailable
    (step s g (.publish true true)).map (fun t => (code, t))

/-- No completed send permits a second send, including a closed or failed send. -/
theorem consumedOnce (g n : Nat) (first again : Send) (code t)
    (h : submit ⟨g, .writer (some n)⟩ g first = some (code, t)) :
    submit t g again = none := by
  cases first <;> simp [submit, sendClosed, step, advance] at h <;>
    obtain ⟨_, rfl⟩ := h <;> cases again <;> simp [submit, sendClosed, step, advance]

/-- Credit and publication preserve the exact planned fan-out. -/
theorem exposurePins (g n : Nat) :
    submit ⟨g, .writer (some n)⟩ g .failedAfterExposure =
      some (.unavailable, ⟨g, .shared (List.replicate n .queued)⟩) := by
  simp [submit, step, advance]

#guard planReaders [] = some 0
#guard planReaders [false, true, true] = some 2
#guard planReaders [false, false] = none
#guard submit ⟨3, .writer none⟩ 3 .published = none
#guard submit ⟨3, .writer (some 1)⟩ 3 .published = some (.ok, ⟨3, .shared [.queued]⟩)
#guard submit ⟨3, .writer (some 1)⟩ 3 .failedAfterExposure =
  some (.unavailable, ⟨3, .shared [.queued]⟩)
#guard submit ⟨3, .writer none⟩ 3 .closed = some (.notFound, ⟨4, .free⟩)
#guard submit ⟨3, .writer none⟩ 3 .full = some (.resourceExhausted, ⟨4, .free⟩)


/-- A stale tenure or a pending/completed return makes a reader permanently spent. -/
def spent (s : Slot) (g i : Nat) : Prop :=
  g < s.generation ∨
    (g = s.generation ∧ ∃ ts, s.state = .shared ts ∧
      (ts[i]? = some .pending ∨ ts[i]? = some .returned))

/-- Every legal storage operation preserves or advances its tenure. -/
theorem monotoneGeneration (s t : Slot) (token : Nat) (e : Event)
    (h : step s token e = some t) : s.generation ≤ t.generation := by
  unfold step at h
  split at h <;> try contradiction
  unfold advance at h
  split at h <;> simp at h <;> grind

/-- A spent handle remains spent through every legal step, even when a different
    generation operates on the same pool index. -/
theorem spentStep (s t : Slot) (g i token : Nat) (e : Event)
    (old : spent s g i) (h : step s token e = some t) : spent t g i := by
  rcases old with earlier | ⟨rfl, ts, shared, ended⟩
  · exact Or.inl (Nat.lt_of_lt_of_le earlier (monotoneGeneration s t token e h))
  unfold step at h
  split at h <;> try contradiction
  cases e <;> simp [advance, shared] at h
  · obtain ⟨us, changed, rfl⟩ := h
    exact Or.inr ⟨rfl, us, rfl, staysReleased _ _ _ _ _ ended changed⟩
  · obtain ⟨_, rfl⟩ := h
    exact Or.inl (Nat.lt_succ_self _)

/-- Any finite successful history, including recycling and new grants. -/
inductive History : Slot → Slot → Prop where
  | start (s) : History s s
  | more {s mid t token e} : History s mid → step mid token e = some t → History s t

/-- After a release, no later history can revive the old reader's access. -/
theorem neverReadableAgain (ts us : List Ticket) (g i : Nat) (later : Slot)
    (release : update ts i .release = some us)
    (history : History ⟨g, .shared us⟩ later) : readable later g i = false := by
  have preserve : ∀ s t, History s t → spent s g i → spent t g i := by
    intro s t steps
    induction steps with
    | start => exact id
    | more _ h ih => exact fun old => spentStep _ _ _ _ _ _ (ih old) h
  have pending := (noUseAfterRelease ts us g i release).2.2
  have stopped := preserve _ _ history (.inr ⟨rfl, us, rfl, .inl pending⟩)
  rcases stopped with earlier | ⟨_, tickets, shared, ended⟩
  · cases st : later.state <;> simp [readable, st, Nat.ne_of_gt earlier]
  · rcases ended with h | h <;> simp [readable, shared, h]

#guard !readable ⟨0, .shared [.pending, .held]⟩ 0 0
#guard readable ⟨0, .shared [.pending, .held]⟩ 0 1
#guard !readable ⟨1, .shared [.held]⟩ 0 0

/-- Recycling followed by another grant is an actual history of this slot. -/
theorem recycleWitness : History ⟨0, .shared [.pending]⟩ ⟨1, .writer none⟩ := by
  have returned : History ⟨0, .shared [.pending]⟩ ⟨0, .shared [.returned]⟩ :=
    History.more (token := 0) (e := .useTicket 0 .finish) (.start _) (by decide)
  have free : History ⟨0, .shared [.pending]⟩ ⟨1, .free⟩ :=
    History.more (token := 0) (e := .reclaim) returned (by decide)
  exact History.more (token := 1) (e := .grant) free (by decide)

end UPProtocol.Transport.ZeroCopy
