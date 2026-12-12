import UPProtocol.Prelude

/-!
# One RPC invocation, including its server and deferred ownership release

* up-l2/api.adoc — dsn~communication-layer-rpc-server-send-response~1,
  dsn~communication-layer-rpc-server-response-correlation~1,
  dsn~communication-layer-rpc-client-invoke-result~1,
  dsn~communication-layer-rpc-client-invoke-error~1,
  dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1.
* up-l2/execution/notifications-abandonment-and-timers.adoc —
  req~sdk-owned-frame-async-kept-timer-step-only~1,
  req~sdk-owned-frame-async-kept-committed-result-stands~1,
  req~sdk-owned-frame-async-kept-late-completion-refused~1,
  req~sdk-owned-frame-async-kept-abandon-pending-cleanup~1,
  req~sdk-owned-frame-async-kept-stale-completion-earlier-tenure~1.
* up-l2/execution/scheduler-integration.adoc — req~sdk-owned-frame-scheduler-no-outcome~1.

Time is monotonic. Events are serialized at acceptance on the caller's clock,
not at later observation. Each machine represents one slot tenure.
-/

namespace UPProtocol.Execution.Rpc

/-- An RPC with a fresh request ID, opaque method and reply URIs, and a local slot tenure. -/
structure Request where
  id : Nat
  tenure : Nat
  method : Nat
  replyTo : Nat
  created : MonotonicMs
  ttl : Nat
  priority : UPriority
  deriving DecidableEq, Repr

/-- Timeout is already rounded up to whole milliseconds. An omitted priority defaults to CS4. -/
def prepare (id tenure method replyTo created ttl : Nat) (priority : Option UPriority) :
    Option Request :=
  let p := priority.getD .cs4
  if 0 < ttl ∧ ttl ≤ 0xFFFFFFFF ∧ p.isRpcEligible then
    some ⟨id, tenure, method, replyTo, created, ttl, p⟩
  else none

/-- Local timeout is measured from creation, even when the caller is descheduled. -/
def deadline (r : Request) : MonotonicMs := r.created + r.ttl

/-- Wire response projection. Payload bytes and their presence survive handler completion. -/
structure Response where
  reqid : Nat
  source : Nat
  sink : Nat
  ttl : Nat
  priority : UPriority
  code : UCode
  payload : Option (List UInt8)
  deriving DecidableEq, Repr

/-- Registration for one method. An admitted handler retains its request until it finishes. -/
inductive Server where
  | idle
  | listening (method : Nat)
  | handling (request : Request) (stillRegistered : Bool)
  deriving DecidableEq, Repr

/-- Inputs to a single handler slot, with one completion per dispatched invocation. -/
inductive ServerEvent where
  | register (method : Nat)
  | unregister
  | receive (request : Request)
  | finish (code : UCode) (payload : Option (List UInt8))

/-- Produce a correlated response, including for handler errors. -/
def answer (r : Request) (code : UCode) (payload : Option (List UInt8)) : Response :=
  ⟨r.id, r.method, r.replyTo, r.ttl, r.priority, code, payload⟩

/-- Dispatch only matching requests. Unregistration prevents new dispatches. -/
def serve (s : Server) (e : ServerEvent) : Server × Option Response :=
  match s, e with
  | .idle, .register m => (.listening m, none)
  | .listening _, .unregister => (.idle, none)
  | .listening m, .receive r =>
    if r.method = m then (.handling r true, none) else (s, none)
  | .handling r _, .unregister => (.handling r false, none)
  | .handling r active, .finish c bytes =>
    (if active then .listening r.method else .idle, some (answer r c bytes))
  | _, _ => (s, none)

/-- Unregistering the method blocks dispatch of even a matching request. -/
theorem unregister_blocks_dispatch (r : Request) :
    serve (serve (.listening r.method) .unregister).1 (.receive r) = (.idle, none) := rfl

/-- A completed handler responds to the caller with the original correlation and QoS. -/
theorem handler_response (r : Request) (active : Bool) (c : UCode) (p : Option (List UInt8)) :
    (serve (.handling r active) (.finish c p)).2 =
      some ⟨r.id, r.method, r.replyTo, r.ttl, r.priority, c, p⟩ := rfl

/-- One terminal decision. Abandonment records whether the traffic had already left. -/
inductive Outcome where
  | completed (response : Response)
  | cancelled
  | timedOut
  | abandoned (submitted : Bool)
  deriving DecidableEq, Repr

/-- One call, with at most one live deadline and one pending notification registration. -/
inductive Caller where
  | idle
  | pending (request : Request)
  | ended (result : Outcome)
  deriving DecidableEq, Repr

/-- Wire and protection checks precede this boundary. Tenure is local callback metadata. -/
inductive Event where
  | submit (prepared : Request)
  | response (acceptedAt : MonotonicMs) (tenure : Nat) (value : Response)
  | timer (now : MonotonicMs)
  | poll (now : MonotonicMs)
  | cancel (now : MonotonicMs)
  | abandon

/-- Recheck the authoritative deadline. A wake by itself supplies no response. -/
def progress (r : Request) (now : MonotonicMs) : Caller :=
  if isWithinDeadline now (deadline r) then .pending r else .ended .timedOut

/-- Validate local generation, request ID and endpoints before accepting an answer. -/
def matchesCall (r : Request) (generation : Nat) (a : Response) : Bool :=
  decide (generation = r.tenure ∧ a.reqid = r.id ∧ a.source = r.method ∧ a.sink = r.replyTo)

-- SPEC-GAP [L04-GAP-01]: Local cancellation has no race rule here. First terminal
-- acceptance wins, with an already passed deadline checked before cancellation.
/-- Linearize an input. A stale callback is inert, and submitted traffic is never recalled. -/
def step (s : Caller) (e : Event) : Caller :=
  match s, e with
  | .idle, .submit r => .pending r
  | .idle, .abandon => .ended (.abandoned false)
  | .pending _, .abandon => .ended (.abandoned true)
  | .pending r, .timer t | .pending r, .poll t => progress r t
  | .pending r, .cancel t =>
    if isWithinDeadline t (deadline r) then .ended .cancelled else .ended .timedOut
  | .pending r, .response t generation a =>
    if matchesCall r generation a then
      if isWithinDeadline t (deadline r) then .ended (.completed a) else .ended .timedOut
    else s
  | _, _ => s

/-- Successful payload or error observable by the caller. Abandonment has no listener. -/
structure Delivery where
  status : UCode
  payload : Option (List UInt8)
  deriving DecidableEq, Repr

/-- Convert a new terminal decision into zero or one delivery. -/
def notify : Outcome → List Delivery
  | .completed a => [⟨a.code, if a.code = .ok then a.payload else none⟩]
  | .cancelled => [⟨.cancelled, none⟩]
  | .timedOut => [⟨.deadlineExceeded, none⟩]
  | .abandoned _ => []

/-- Report only entry into a terminal state. Re-observation never emits another result. -/
def emitted : Caller → Caller → List Delivery
  | .ended _, _ => []
  | _, .ended result => notify result
  | _, _ => []

/-- Concatenate actual per-step outputs, including any duplicates if the machine permits them. -/
def deliveries (s : Caller) : List Event → List Delivery
  | [] => []
  | e :: es => emitted s (step s e) ++ deliveries (step s e) es

/-- No future event, including a second submit or a late error, alters an ended call. -/
theorem terminal_stable (o : Outcome) (events : List Event) :
    events.foldl step (.ended o) = .ended o := by
  induction events with
  | nil => rfl
  | cons e es ih => simpa [step] using ih

/-- Ended calls are silent on every suffix, including stale callbacks. -/
theorem terminal_silent (o : Outcome) (events : List Event) :
    deliveries (.ended o) events = [] := by
  induction events with
  | nil => rfl
  | cons e es ih => simp [deliveries, emitted, step, ih]

/-- Arbitrary finite races produce at most one delivery across the whole invocation. -/
theorem single_terminal_outcome (events : List Event) (s : Caller) :
    (deliveries s events).length ≤ 1 := by
  induction events generalizing s with
  | nil => simp [deliveries]
  | cons e es ih =>
    rw [deliveries, List.length_append]
    cases step s e with
    | idle => cases s <;> simpa [emitted] using ih .idle
    | pending r => cases s <;> simpa [emitted] using ih (.pending r)
    | ended o =>
      rw [terminal_silent]
      cases s <;> cases o <;> simp [emitted, notify]

/-- For a pending invocation, acceptance requires both a match and an on-time event. -/
theorem completion_iff (r : Request) (a : Response) (t g : Nat) :
    step (.pending r) (.response t g a) = .ended (.completed a) ↔
      matchesCall r g a = true ∧ t ≤ deadline r := by
  simp [step, isWithinDeadline]
  grind

/-- Once accepted, the handler outcome is the only caller-visible result of any extension. -/
theorem timely_delivery (r : Request) (a : Response) (t g : Nat) (later : List Event)
    (matched : matchesCall r g a = true) (timely : t ≤ deadline r) :
    deliveries (.pending r) (.response t g a :: later) =
      [⟨a.code, if a.code = .ok then a.payload else none⟩] := by
  rw [deliveries, (completion_iff r a t g).2 ⟨matched, timely⟩, terminal_silent]
  rfl

/-- Even at the exact deadline, a correlated success or error wins and persists. -/
theorem deadline_tie_commits (r : Request) (c : UCode) (p : Option (List UInt8))
    (later : List Event) :
    later.foldl step (step (.pending r) (.response (deadline r) r.tenure (answer r c p))) =
      .ended (.completed (answer r c p)) := by
  simp [step, matchesCall, answer, deadline_tie_accepted, terminal_stable]

/-- Any matched response strictly past the deadline is discarded in favor of timeout. -/
theorem late_response_discarded (r : Request) (a : Response) (t : MonotonicMs)
    (matched : matchesCall r r.tenure a = true) (late : deadline r < t) :
    step (.pending r) (.response t r.tenure a) = .ended .timedOut := by
  simp [step, matched, isWithinDeadline, Nat.not_le.mpr late]

/-- Even a matching wire ID cannot complete a different tenure of this slot. -/
theorem stale_tenure_ignored (r : Request) (a : Response) (g t : Nat) (old : g ≠ r.tenure) :
    step (.pending r) (.response t g a) = .pending r := by
  simp [step, matchesCall, old]

/-- A timer's only effect is to prompt exactly the ordinary progress check. -/
theorem timer_is_progress (s : Caller) (t : Nat) :
    step s (.timer t) = step s (.poll t) := by
  cases s <;> rfl

/-- The sole timer registration belongs to the pending tenure. -/
def timerDue : Caller → Option MonotonicMs
  | .pending r => some (deadline r)
  | _ => none

/-- One progress step after expiry ends the call and retires its timer. -/
theorem timer_cleanup (r : Request) (t : Nat) (late : deadline r < t) :
    step (.pending r) (.timer t) = .ended .timedOut ∧
    timerDue (step (.pending r) (.timer t)) = none := by
  simp [step, progress, isWithinDeadline, Nat.not_le.mpr late, timerDue]

/-- Abandonment disarms the timer immediately, preserving the submitted distinction. -/
theorem abandon_pending (r : Request) :
    step (.pending r) .abandon = .ended (.abandoned true) ∧
    timerDue (step (.pending r) .abandon) = none := by
  constructor <;> rfl

/-- Owner counts for a non-waiting release route. Each owner leaves its charge once. -/
structure Cleanup where
  charged : Nat
  released : Nat
  deriving DecidableEq, Repr

/-- On abandonment defer every potentially waiting release. Inline releases are complete. -/
def relinquish (owners : Nat) (mayWait : Bool) : Cleanup :=
  if mayWait then ⟨owners, 0⟩ else ⟨0, owners⟩

-- SPEC-GAP [L04-GAP-02]: No deadline for a release to become possible.
-- The cleanup bound counts ready owner releases, not unconditional elapsed time.
/-- Spend at most one ready release per unit of budget. Blocked releases stay charged. -/
def clean (s : Cleanup) (ready : Nat) : Cleanup :=
  let count := min ready s.charged
  ⟨s.charged - count, s.released + count⟩

/-- No owner vanishes or is released twice, even across repeated cleanup passes. -/
theorem cleanup_conservation (s : Cleanup) (passes : List Nat) :
    let final := passes.foldl clean s
    final.charged + final.released = s.charged + s.released := by
  dsimp only
  induction passes generalizing s with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons, ih]
    simp only [clean]
    omega

/-- Enough ready release opportunities drain all deferred owners within the initial bound. -/
theorem abandonment_cleanup_bounded (owners ready : Nat) (enough : owners ≤ ready) :
    clean (relinquish owners true) ready = ⟨0, owners⟩ := by
  simp [clean, relinquish, Nat.min_eq_right enough]

/-- A blocked release keeps every charge. An already drained batch stays drained. -/
theorem cleanup_stalls_safely (s : Cleanup) (budget : Nat) :
    clean s 0 = s ∧ clean ⟨0, s.released⟩ budget = ⟨0, s.released⟩ := by
  simp [clean]

/-- One abandoning step detaches a pending tenure, retaining the deferred work separately. -/
def detach (request : Request) (owners : Nat) (mayWait : Bool) : Caller × Cleanup :=
  (step (.pending request) .abandon, relinquish owners mayWait)

/-- No stale callback can deliver a result while non-waiting cleanup still owes releases. -/
theorem abandoned_while_charged (r : Request) (owners : Nat) (events : List Event) :
    let detached := detach r owners true
    deliveries detached.1 events = [] ∧ timerDue detached.1 = none ∧
      detached.2.charged = owners := by
  simp [detach, step, relinquish, timerDue, terminal_silent]

#guard (detach ⟨7, 2, 10, 4, 0, 5, .cs4⟩ 2 true).2 = ⟨2, 0⟩

private def call : Request := ⟨17, 3, 12, 40, 90, 10, .cs4⟩
private def success : Response := answer call .ok (some [42])

#guard prepare 17 3 12 40 90 10 none = some call
#guard prepare 17 3 12 40 90 0 none = none
#guard prepare 17 3 12 40 90 10 (some .cs3) = none
#guard serve (.listening 12) (.receive call) = (.handling call true, none)
#guard serve (.listening 11) (.receive call) = (.listening 11, none)
#guard serve (.handling call false) (.finish .ok (some [42])) = (.idle, some success)
#guard serve .idle (.finish .ok none) = (.idle, none)
#guard deliveries .idle [.submit call, .timer 100, .response 100 3 success,
    .cancel 100, .timer 101, .response 102 3 success] = [⟨.ok, some [42]⟩]
#guard deliveries .idle [.submit call, .response 99 3 (answer call .unavailable none),
    .response 100 3 success] = [⟨.unavailable, none⟩]
#guard deliveries .idle [.submit call, .response 101 3 success] = [⟨.deadlineExceeded, none⟩]
#guard deliveries .idle [.submit call, .response 92 2 success,
    .response 93 3 {success with reqid := 16}, .cancel 97] = [⟨.cancelled, none⟩]
#guard deliveries .idle [.abandon, .submit call, .timer 101] = []
#guard deliveries .idle [.submit call, .abandon, .response 99 3 success] = []
#guard clean (relinquish 3 true) 0 = ⟨3, 0⟩
#guard clean (clean (relinquish 3 true) 1) 9 = ⟨0, 3⟩
#guard clean (relinquish 3 false) 8 ≠ ⟨0, 6⟩

end UPProtocol.Execution.Rpc
