import UPProtocol.Prelude

/-!
# uStreamer forwarding on one activated transport pair

* up-l2/streamer/workers-and-route-gates.adoc —
  req~up-streamer-gated-frames-dropped~1, req~up-streamer-gate-no-reenable~1,
  req~up-streamer-gated-rpc-unavailable~1.
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc —
  req~up-streamer-dispatch-obligations~1, req~up-streamer-discard-only-listed~1,
  req~up-streamer-retry-parked-only~1, req~up-streamer-gated-parked-dropped~1,
  req~up-streamer-rpc-error-permission-denied~1, req~up-streamer-rpc-error-other-cause-code~1.
* up-l2/streamer/per-frame-checks-and-filters.adoc —
  req~up-streamer-limit-refusal-counted-at-most-once~1.
* up-l2/streamer/forwarding-and-payloads.adoc — req~up-streamer-byte-identity~1.
* up-l2/dispatchers/README.adoc — dsn~dispatcher-retry-bounded~1,
  dsn~dispatcher-rpc-error-commstatus-deadline-exceeded~1.

Lists of admissions, commits and losses are proof histories. Only parked work
consumes retained slots. The gate event includes the subsequent worker sweep.
-/

namespace UPProtocol.Execution.Streamer

/-- A locked directional route. Distinct transports can have independent capacities. -/
structure Route where
  ingress : Nat
  egress : Nat
  slots : Nat
  retryLimit : Nat
  deriving DecidableEq, Repr

/-- Trigger of the first gate closure or a later recorded cause. -/
inductive Closure where
  | disabled
  | tripped
  deriving DecidableEq, Repr

/-- No cause means enabled. The first cause is latched. -/
abbrev Gate := Option Closure

/-- Opaque frame. A missing payload differs from a present zero-length payload. -/
structure Frame where
  id : Nat
  kind : UMessageType
  payload : Option (List UInt8)
  encoding : Nat
  created : Nat
  ttl : Nat
  deriving DecidableEq, Repr

/-- Closed discard taxonomy, splitting the egress limit into its three named checks. -/
inductive Cause where
  | expired | unreadableClock | full | sendFailure
  | unnamedNative | metadata | malformed
  | gated | payloadLimit | tokenLimit | envelopeLimit | unreserved | encodingFilter
  deriving DecidableEq, Repr

/-- Independent check results on the locked route. True means that check failed. -/
structure Checks where
  malformed : Bool := false
  unreserved : Bool := false
  unnamedNative : Bool := false
  metadata : Bool := false
  encodingFilter : Bool := false
  payloadLimit : Bool := false
  tokenLimit : Bool := false
  envelopeLimit : Bool := false
  deriving DecidableEq, Repr

/-- Positive TTL uses wall-clock milliseconds. Zero bypasses the clock entirely. -/
def ttlFailure (f : Frame) (wall : Option Nat) : Option Cause :=
  if f.ttl = 0 then none
  else match wall with
    | none => some .unreadableClock
    | some t => if t > f.created + f.ttl then some .expired else none

-- SPEC-GAP [L04-GAP-03]: Expiry controls competing RPC failures in the dispatcher.
-- Use it before the gate on arrival. A gate sweep does not sample a new clock.
/-- The documented check order selects exactly one responsible cause.
Malformed frames have no usable message. Known expiry outranks all message refusals. -/
def refusal (g : Gate) (f : Frame) (wall : Option Nat) (c : Checks) : Option Cause :=
  if c.malformed then some .malformed
  else if ttlFailure f wall = some .expired then some .expired
  else if g.isSome then some .gated
  else if c.unreserved then some .unreserved
  else if c.unnamedNative then some .unnamedNative
  else if c.metadata then some .metadata
  else if c.encodingFilter then some .encodingFilter
  else if c.payloadLimit then some .payloadLimit
  else if c.tokenLimit then some .tokenLimit
  else if c.envelopeLimit then some .envelopeLimit
  else ttlFailure f wall

/-- An unreserved address has no reverse path. No authentication conclusion follows. -/
def errorCode : Cause → Option UCode
  | .expired => some .deadlineExceeded
  | .unreadableClock => some .internal
  | .gated | .sendFailure => some .unavailable
  | .encodingFilter => some .permissionDenied
  | .full => some .resourceExhausted
  | .unreserved => none
  | .unnamedNative | .metadata | .malformed
  | .payloadLimit | .tokenLimit | .envelopeLimit => some .invalidArgument

/-- A discernible expiry wins even if the gate, capacity and filter also fail. -/
theorem expiry_precedence (g : Gate) (f : Frame) (wall : Option Nat) (c : Checks)
    (valid : c.malformed = false) (expired : ttlFailure f wall = some .expired) :
    (refusal g f wall c).bind errorCode = some .deadlineExceeded := by
  simp [refusal, valid, expired, errorCode]

/-- Without known expiry, a closed route wins over the encoding filter. -/
theorem gate_precedence (reason : Closure) (f : Frame) (wall : Option Nat) (c : Checks)
    (valid : c.malformed = false) (live : ttlFailure f wall ≠ some .expired) :
    (refusal (some reason) f wall c).bind errorCode = some .unavailable := by
  simp [refusal, valid, live, errorCode]

/-- With other checks clear, the encoding filter wins over any egress size limit. -/
theorem filter_precedence (f : Frame) (wall : Option Nat) (payload token envelope : Bool)
    (live : ttlFailure f wall = none) :
    (refusal none f wall {
      encodingFilter := true, payloadLimit := payload,
      tokenLimit := token, envelopeLimit := envelope}).bind errorCode = some .permissionDenied := by
  simp [refusal, live, errorCode]

/-- Reverse-route facts and the outcome of at most one attempted error transfer. -/
structure Reverse where
  reservedFree : Bool
  gate : Gate
  hasCapacity : Bool
  submitOK : Bool
  deriving DecidableEq, Repr

/-- Exactly one error-accounting bucket for a lost RPC request. -/
inductive ErrorReport where
  | sent (code : UCode)
  | unsent (code : Option UCode)
  deriving DecidableEq, Repr

/-- Ordinary free slots never substitute for the setup reservation. -/
def report (cause : Cause) (r : Reverse) : ErrorReport :=
  match errorCode cause with
  | none => .unsent none
  | some code =>
    if r.reservedFree && r.gate.isNone && r.hasCapacity && r.submitOK then .sent code
    else .unsent (some code)

/-- Sending proves all three reverse-route preconditions and a successful submit. -/
theorem sent_iff (cause : Cause) (r : Reverse) (code : UCode) :
    report cause r = .sent code ↔ errorCode cause = some code ∧
      r.reservedFree = true ∧ r.gate = none ∧ r.hasCapacity = true ∧ r.submitOK = true := by
  unfold report
  split <;> simp_all
  split <;> simp_all [and_assoc] <;> grind

/-- Transfer outcomes supplied only if all checks allowed the attempt. -/
inductive Submit where
  | success | full | transient | permanent
  deriving DecidableEq, Repr

/-- The checks, clock and prospective result at one forwarding opportunity. -/
structure Observation where
  wall : Option Nat
  checks : Checks
  result : Submit
  deriving DecidableEq, Repr

/-- Only a successful egress submit commits. A parked frame is still in flight. -/
inductive Decision where
  | commit
  | discard (cause : Cause)
  | park
  deriving DecidableEq, Repr

-- SPEC-GAP [L04-GAP-04]: The Streamer list omits transient retry exhaustion.
-- Charge the last failed transfer as sendFailure, with no new discard cause.
/-- Recheck before every attempt. Full egress uses drop-newest once parking is unavailable. -/
def attempt (g : Gate) (f : Frame) (o : Observation) (space : Bool) (retries : Nat) : Decision :=
  match refusal g f o.wall o.checks with
  | some cause => .discard cause
  | none =>
    let canPark := space && retries > 0
    match o.result with
    | .success => .commit
    | .permanent => .discard .sendFailure
    | .full => if canPark then .park else .discard .full
    | .transient => if canPark then .park else .discard .sendFailure

/-- A closed gate prevents a successful submit result from being used. -/
theorem no_commit_after_close (why : Closure) (f : Frame) (o : Observation)
    (space : Bool) (budget : Nat) :
    attempt (some why) f o space budget ≠ .commit := by
  simp only [attempt, refusal, Option.isSome_some, ↓reduceIte]
  split
  · simp
  · grind

/-- A reserved queue slot carries a frame and its remaining retry allowance. -/
structure Ticket where
  frame : Frame
  remaining : Nat
  deriving DecidableEq, Repr

/-- Proof record of a successful transfer between the configured legs. -/
structure Transfer where
  fromLeg : Nat
  toLeg : Nat
  frame : Frame
  deriving DecidableEq, Repr

/-- All fixed counters can be read by counting occurrences of their cause in this history. -/
structure Loss where
  frame : Frame
  cause : Cause
  deriving DecidableEq, Repr

-- SPEC-GAP [L04-GAP-14]: The RPC table lists malformed frames, but the loss
-- rule says they carry no message. Do not fabricate a return address.
/-- A loss record triggers one accounting decision for a recognizable RPC request.
A malformed frame carries no identifiable request. Other message kinds get no response. -/
def rpcReport (loss : Loss) (r : Reverse) : Option ErrorReport :=
  if loss.frame.kind = .request ∧ loss.cause ≠ .malformed then some (report loss.cause r)
  else none

/-- Each lost request contributes one sent or unsent entry, regardless of reverse capacity. -/
theorem rpc_accounted (loss : Loss) (r : Reverse) :
    (rpcReport loss r).isSome = true ↔ loss.frame.kind = .request ∧ loss.cause ≠ .malformed := by
  unfold rpcReport
  split <;> simp_all

/-- Activated state, initially enabled with no traffic or pending work. -/
structure State where
  gate : Gate := none
  causes : List Closure := []
  admitted : List Frame := []
  forwarded : List Transfer := []
  discarded : List Loss := []
  inFlight : List Ticket := []
  deriving DecidableEq, Repr

/-- Only the worker consumes parked slots. A gate change includes accounting for the sweep. -/
inductive Event where
  | arrive (f : Frame) (o : Observation)
  | retry (o : Observation)
  | close (reason : Closure)

/-- Account for a frame just taken from ingress or popped from a reserved slot. -/
def record (route : Route) (s : State) (f : Frame) (remaining : Nat) : Decision → State
  | .commit => {s with forwarded := ⟨route.ingress, route.egress, f⟩ :: s.forwarded}
  | .discard c => {s with discarded := ⟨f, c⟩ :: s.discarded}
  | .park => {s with inFlight := s.inFlight ++ [⟨f, remaining⟩]}

/-- Decide and record a single frame without blocking. -/
def forward (route : Route) (s : State) (f : Frame) (o : Observation) (remaining : Nat) : State :=
  record route s f remaining
    (attempt s.gate f o (decide (s.inFlight.length < route.slots)) remaining)

/-- Latch the first cause, count subsequent triggers and drain only the uncommitted queue. -/
def closeGate (s : State) (why : Closure) : State :=
  {s with
    gate := s.gate.or (some why), causes := why :: s.causes, inFlight := [],
    discarded := s.inFlight.map (fun t => ⟨t.frame, .gated⟩) ++ s.discarded}

-- SPEC-GAP [L04-GAP-15]: The gate text orders events but does not specify
-- an overlapping submit. Model a linearization point at successful return.
/-- One serialized arrival, retry opportunity or closure on the same route. -/
def step (route : Route) (s : State) : Event → State
  | .arrive f o => forward route {s with admitted := f :: s.admitted} f o route.retryLimit
  | .retry o =>
    match s.inFlight with
    | [] => s
    | t :: rest => forward route {s with inFlight := rest} t.frame o (t.remaining - 1)
  | .close why => closeGate s why

/-- A successful submit survives closure, with identical bytes and both leg identities.
The only new losses are frames that were still parked. -/
theorem commit_atomicity (route : Route) (s : State) (f : Frame) (o : Observation)
    (n : Nat) (why : Closure) (allowed : refusal s.gate f o.wall o.checks = none)
    (ok : o.result = .success) :
    let after := closeGate (forward route s f o n) why
    after.forwarded = ⟨route.ingress, route.egress, f⟩ :: s.forwarded ∧
    after.discarded = s.inFlight.map (fun t => ⟨t.frame, .gated⟩) ++ s.discarded := by
  simp [closeGate, forward, attempt, allowed, ok, record]

/-- Count just one frame ID or all frames by choosing the weight function. -/
def total {α : Type} (weight : α → Nat) (items : List α) : Nat :=
  (items.map weight).sum

/-- Balance the route history, counting even admission refusals at the ingress boundary. -/
def Balanced (w : Frame → Nat) (s : State) : Prop :=
  total w s.admitted = total (fun x => w x.frame) s.forwarded +
    total (fun x => w x.frame) s.discarded + total (fun x => w x.frame) s.inFlight

/-- A decision places the one outstanding frame into exactly one accounting bucket. -/
theorem forward_balanced (route : Route) (s : State) (f : Frame) (o : Observation)
    (n : Nat) (w : Frame → Nat)
    (due : total w s.admitted = total (fun x => w x.frame) s.forwarded +
      total (fun x => w x.frame) s.discarded + total (fun x => w x.frame) s.inFlight + w f) :
    Balanced w (forward route s f o n) := by
  unfold forward
  generalize attempt _ _ _ _ _ = decision
  cases decision <;> simp [Balanced, record, total] at * <;> omega

/-- Arrival, retry and closing the gate all preserve the weighted balance. -/
theorem step_balanced (route : Route) (s : State) (e : Event) (w : Frame → Nat)
    (h : Balanced w s) : Balanced w (step route s e) := by
  cases e with
  | arrive f o =>
    apply forward_balanced
    simp [Balanced, total] at *
    omega
  | retry o =>
    simp only [step]
    split
    · exact h
    · rename_i t rest queue
      apply forward_balanced
      simp [Balanced, total, queue] at *
      omega
  | close why =>
    simp [step, closeGate, Balanced, total, Function.comp_def] at *
    omega

/-- Conservation holds for any finite interleaving and every frame selector. -/
theorem trace_balanced (route : Route) (events : List Event) (w : Frame → Nat) :
    Balanced w (events.foldl (step route) {}) := by
  suffices ∀ s, Balanced w s → Balanced w (events.foldl (step route) s) from
    this {} (by simp [Balanced, total])
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (step_balanced route s e w h)

/-- Each ingress frame is committed, counted under one closed cause, or still parked. -/
theorem loss_conservation (route : Route) (events : List Event) :
    let s := events.foldl (step route) {}
    s.admitted.length = s.forwarded.length + s.discarded.length + s.inFlight.length := by
  have counts {α : Type} (xs : List α) : total (fun _ => 1) xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [total] at *; omega
  simpa only [Balanced, counts] using trace_balanced route events (fun _ => 1)

/-- Read a fixed per-cause counter from the proof history. -/
def countCause (losses : List Loss) (cause : Cause) : Nat :=
  (losses.filter (fun loss => decide (loss.cause = cause))).length

/-- One refusal increments its own counter exactly once and leaves every other counter intact. -/
theorem distinct_counters (losses : List Loss) (f : Frame) (cause other : Cause) :
    countCause (⟨f, cause⟩ :: losses) other =
      countCause losses other + (if cause = other then 1 else 0) := by
  by_cases same : cause = other <;> simp [countCause, same]

/-- Only a free reserved slot and a positive retry allowance can justify parking. -/
theorem parking_requires_budget (g : Gate) (f : Frame) (o : Observation) (room : Bool)
    (n : Nat) (parked : attempt g f o room n = .park) :
    room = true ∧ 0 < n := by
  unfold attempt at parked
  split at parked
  · contradiction
  · cases h : o.result <;> simp [h] at parked <;> grind

/-- Every ticket in a legal queue uses one reserved slot and has useful retry fuel. -/
def Fits (route : Route) (s : State) : Prop :=
  s.inFlight.length ≤ route.slots ∧
    ∀ t ∈ s.inFlight, 0 < t.remaining ∧ t.remaining ≤ route.retryLimit

/-- Deciding one frame cannot create an unbudgeted ticket. -/
theorem forward_fits (route : Route) (s : State) (f : Frame) (o : Observation)
    (n : Nat) (bounded : n ≤ route.retryLimit) (fits : Fits route s) :
    Fits route (forward route s f o n) := by
  unfold forward
  generalize h : attempt _ _ _ _ _ = d
  cases d with
  | commit | discard _ => exact fits
  | park =>
    obtain ⟨room, positive⟩ := parking_requires_budget _ _ _ _ _ h
    simp [Fits, record] at *
    refine ⟨room, ?_⟩
    intro t member
    rcases member with mem | rfl
    · exact fits.2 _ mem
    · exact ⟨positive, bounded⟩

/-- The retained budget is invariant under arrivals, retries and gate closure. -/
theorem step_fits (route : Route) (s : State) (e : Event) (fits : Fits route s) :
    Fits route (step route s e) := by
  cases e with
  | arrive f o =>
    exact forward_fits route {s with admitted := f :: s.admitted} f o _
      (Nat.le_refl _) fits
  | close why => simp [step, closeGate, Fits]
  | retry o =>
    simp only [step]
    split
    · exact fits
    · rename_i t rest queue
      simp [Fits, queue] at fits
      apply forward_fits
      · omega
      · exact ⟨by simp; omega, fits.2.2⟩

/-- Total retry opportunities left, even if the clock stalls and every send fails. -/
def fuel (s : State) : Nat := total Ticket.remaining s.inFlight

/-- A nonempty queue spends at least one unit per retry, even on re-parking. -/
theorem retry_decreases (route : Route) (s : State) (o : Observation) (fits : Fits route s)
    (pending : s.inFlight ≠ []) : fuel (step route s (.retry o)) < fuel s := by
  cases h : s.inFlight with
  | nil => contradiction
  | cons t rest =>
    have positive := (fits.2 t (by simp [h])).1
    simp only [step, h, forward]
    generalize attempt _ _ _ _ _ = d
    cases d <;> simp [fuel, total, record, h] <;> omega

/-- Without new arrivals, at most the sum of the remaining allowances drains the queue.
This is an attempt bound, independent of scheduler latency. -/
theorem bounded_retry_termination (route : Route) (s : State) (ops : List Observation)
    (fits : Fits route s) (enough : fuel s ≤ ops.length) :
    (ops.foldl (fun current o => step route current (.retry o)) s).inFlight = [] := by
  induction ops generalizing s with
  | nil =>
    cases h : s.inFlight with
    | nil => exact h
    | cons t rest =>
      have positive := (fits.2 t (by simp [h])).1
      simp [fuel, total, h] at enough
      omega
  | cons o tail ih =>
    apply ih _ (step_fits route s (.retry o) fits)
    by_cases empty : s.inFlight = []
    · simp [step, empty, fuel, total]
    · have less := retry_decreases route s o fits empty
      simp only [List.length_cons] at enough
      omega

/-- All reachable queues fit, starting from activation with no reservations consumed. -/
theorem trace_fits (route : Route) (events : List Event) :
    Fits route (events.foldl (step route) {}) := by
  suffices ∀ s, Fits route s → Fits route (events.foldl (step route) s) from
    this {} (by simp [Fits])
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (step_fits route s e h)

/-- The declared capacity times the per-frame limit bounds total remaining retry work. -/
theorem fuel_limit (route : Route) (s : State) (fits : Fits route s) :
    fuel s ≤ route.slots * route.retryLimit := by
  have bound (q : List Ticket) (h : ∀ t ∈ q, t.remaining ≤ route.retryLimit) :
      total Ticket.remaining q ≤ q.length * route.retryLimit := by
    induction q with
    | nil => simp [total]
    | cons t tail ih =>
      obtain ⟨head, rest⟩ := List.forall_mem_cons.mp h
      rw [List.length_cons, Nat.succ_mul]
      simp only [total, List.map_cons, List.sum_cons, Nat.add_comm t.remaining]
      exact Nat.add_le_add (ih rest) head
  exact Nat.le_trans (bound s.inFlight (fun t member => (fits.2 t member).2))
    (Nat.mul_le_mul_right _ fits.1)

/-- From any reachable state a fixed number of retry opportunities suffices to drain. -/
theorem drain_after_trace (route : Route) (events : List Event) (ops : List Observation)
    (enough : route.slots * route.retryLimit ≤ ops.length) :
    let s := events.foldl (step route) {}
    (ops.foldl (fun current o => step route current (.retry o)) s).inFlight = [] := by
  have fits := trace_fits route events
  exact bounded_retry_termination route _ ops fits (Nat.le_trans (fuel_limit route _ fits) enough)

/-- A second cause is counted without replacing the original reason. -/
theorem first_close_latches (s : State) (first later : Closure) (enabled : s.gate = none) :
    (closeGate (closeGate s first) later).gate = some first ∧
    (closeGate (closeGate s first) later).causes = later :: first :: s.causes := by
  simp [closeGate, enabled]

/-- An arbitrary future trace cannot reopen a closed gate or forward another frame. -/
theorem closed_trace (route : Route) (s : State) (why : Closure) (events : List Event)
    (closed : s.gate = some why) :
    let final := events.foldl (step route) s
    final.gate = some why ∧ final.forwarded = s.forwarded := by
  have stopped (x : State) (f : Frame) (o : Observation) (n : Nat) (h : x.gate = some why) :
      (forward route x f o n).gate = some why ∧
      (forward route x f o n).forwarded = x.forwarded := by
    unfold forward
    rw [h]
    generalize eq : attempt _ _ _ _ _ = result
    cases result with
    | commit => exact False.elim (no_commit_after_close _ _ _ _ _ eq)
    | discard _ | park => exact ⟨h, rfl⟩
  induction events generalizing s with
  | nil => exact ⟨closed, rfl⟩
  | cons e tail ih =>
    have one : (step route s e).gate = some why ∧ (step route s e).forwarded = s.forwarded := by
      cases e with
      | arrive f o => exact stopped {s with admitted := f :: s.admitted} f o _ closed
      | close reason => simp [step, closeGate, closed]
      | retry o =>
        simp only [step]
        split
        · exact ⟨closed, rfl⟩
        · rename_i t rest _
          exact stopped {s with inFlight := rest} t.frame o _ closed
    exact ⟨(ih _ one.1).1, (ih _ one.1).2.trans one.2⟩

private def pair : Route := ⟨3, 9, 2, 2⟩
private def rpc : Frame := ⟨10, .request, some [7, 8], 42, 80, 20⟩
private def ok : Observation := ⟨some 100, {}, .success⟩
private def busy : Observation := {ok with result := .transient}
private def run (events : List Event) : State := events.foldl (step pair) {}
private def reverseOK : Reverse := ⟨true, none, true, true⟩

#guard (run [.arrive rpc ok, .close .disabled]).forwarded = [⟨3, 9, rpc⟩]
#guard (run [.arrive rpc ok, .close .tripped]).discarded = []
#guard (run [.close .tripped, .arrive rpc ok]).forwarded = []
#guard (run [.close .tripped, .close .disabled]).gate = some .tripped
#guard (run [.arrive rpc busy, .retry ok]).forwarded = [⟨3, 9, rpc⟩]
#guard (run [.arrive rpc busy, .close .disabled, .retry ok]).discarded = [⟨rpc, .gated⟩]
#guard (run [.arrive rpc busy, .retry busy, .retry busy, .retry ok]).discarded =
    [⟨rpc, .sendFailure⟩]
#guard (run [.arrive rpc busy, .retry {ok with wall := some 101}]).discarded =
    [⟨rpc, .expired⟩]
#guard (run [.arrive rpc busy, .arrive rpc busy, .arrive rpc {ok with result := .full}]).discarded =
    [⟨rpc, .full⟩]
#guard (run [.arrive rpc {ok with wall := none}]).discarded = [⟨rpc, .unreadableClock⟩]
#guard ttlFailure {rpc with ttl := 0} none = none
#guard refusal (some .disabled) rpc (some 101) {encodingFilter := true} = some .expired
#guard refusal none rpc (some 100) {encodingFilter := true, tokenLimit := true} = some .encodingFilter
#guard rpcReport ⟨rpc, .expired⟩ reverseOK = some (.sent .deadlineExceeded)
#guard rpcReport ⟨{rpc with kind := .response}, .expired⟩ reverseOK = none
#guard rpcReport ⟨rpc, .malformed⟩ reverseOK = none

#guard countCause (run [.arrive rpc busy, .close .disabled, .close .tripped]).discarded .gated = 1
#guard countCause (run [.arrive rpc {ok with wall := none}]).discarded .expired = 0
#guard report .unreadableClock reverseOK = .sent .internal
#guard report .unreserved reverseOK = .unsent none
#guard report .encodingFilter {reverseOK with reservedFree := false} = .unsent (some .permissionDenied)
#guard report .gated {reverseOK with gate := some .tripped} = .unsent (some .unavailable)
#guard report .full {reverseOK with submitOK := false} = .unsent (some .resourceExhausted)
#guard (run [.arrive rpc busy, .retry busy, .retry busy]).inFlight = []

end UPProtocol.Execution.Streamer
