import UPProtocol.Spec.Execution.Wire

/-!
# RPC provider and caller in a two-slot runtime

## Main definitions
The caller creates an invocation, hands off, accepts once, then observes.
`drive` closes any pending tenure strictly past its logical deadline `D` before any other
transition, including abandonment or handle loss, preserves signed 32-bit wire status
codes verbatim including unrecognized numbers, distinguishes admitted terminal responses,
admitted final wire refusals, admitted non-terminal advisories, and refused arrivals via
`ArrivalClass`, and separates transport receipt (`receive`) with TTL admission from
handler `dispatch`. `step` closes all due tenures across both slots before advancing
any event.

## up-spec References
* up-l2/api.adoc:303-538,733,821 (`dsn~communication-layer-rpc-client-terminal-event~2`,
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`)
* basics/error_model.adoc:112-214
* basics/uattributes.adoc:511-582,644-792
* up-l1/utransport.adoc:491,675
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:734-742,832-848
* up-l2/execution/notifications-abandonment-and-timers.adoc:49-128,269-390,521-587,660-682
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:469-484
-/

namespace UPProtocol.Execution.Rpc

/-- Inputs before timeout rounding. -/
structure Invocation where
  /-- Service method address. -/
  method : Uri
  /-- Reply-to address. -/
  source : Uri
  /-- Signed microseconds. -/
  micros : Int
  /-- Omission selects CS4. -/
  priority : Option UPriority := none
  /-- Optional request body. -/
  payload : Option Bytes := none
  /-- Require an admitted protected response. -/
  protectedRoute : Bool := false
  /-- Whether the operation contract permits an absent OK response payload on a plain route. -/
  allowAbsentPayload : Bool := true
  deriving DecidableEq, Repr

/-- Immutable sent request. The slot trace is the source of fresh local IDs. -/
structure Request where
  /-- Abstract request identifier. -/
  id : Nat
  /-- Monotonic creation time. -/
  start : Nat
  /-- Destination. -/
  method : Uri
  /-- Reply address. -/
  source : Uri
  /-- Rounded ms. -/
  ttl : Nat
  /-- Effective priority. -/
  priority : UPriority
  /-- Original body. -/
  payload : Option Bytes
  /-- Client route mode. -/
  protectedRoute : Bool
  /-- Operation contract permits an absent OK response payload on a plain route. -/
  allowAbsentPayload : Bool := true
  deriving DecidableEq, Repr

/-- Validate before constructing a request. Even a positive microsecond gets a full ms. -/
def prepare (id now : Nat) (i : Invocation) : Except UCode Request :=
  let ttl := (i.micros.toNat + 999) / 1000
  let p := i.priority.getD .cs4
  if i.method.method && i.source.reply && p.isRpcEligible && 0 < ttl && ttl ≤ 0xffffffff then
    .ok ⟨id, now, i.method, i.source, ttl, p, i.payload, i.protectedRoute, i.allowAbsentPayload⟩
  else .error .invalidArgument

/-- Two example method result contracts, both requiring payload presence. -/
inductive ResultType where
  /-- Empty protobuf. -/
  | empty
  /-- Application bytes. -/
  | record
  deriving DecidableEq, Repr

/-- A handler returns a typed success or a non-OK status with optional diagnostics. -/
inductive Finish where
  /-- Empty methods serialize as zero bytes. -/
  | success (bytes : Bytes)
  /-- Rejected if the code is OK. -/
  | failure (error : Status) (includeDetails : Bool)
  deriving DecidableEq, Repr

/-- Neutral wire/admission classification supplied as input to the RPC client. -/
inductive ArrivalClass where
  /-- Admitted regular terminal response (success or ordinary error). -/
  | terminal
  /-- Admitted terminal final wire refusal (e.g., E2E result 2) carrying its named kind. -/
  | finalRefusal (kind : Nat)
  /-- Admitted non-terminal wire advisory (e.g., E2E result 3) carrying its named kind;
  keeps the call open and occupies the advisory priority slot. -/
  | advisory (kind : Nat)
  /-- Refused by applicable admission or wire checks (including unprotected arrivals on a
  protected route); keeps the call open and NEVER populates `advisory`. -/
  | refused (reason : UCode := .failedPrecondition)
  deriving DecidableEq, Repr

/-- Raw response and optional decoded UStatus candidate supplied by the protobuf layer.
Uses signed 32-bit `RawCode` so unrecognized wire statuses reach callers intact. -/
structure Response where
  /-- Abstract response identifier. -/
  id : Nat
  /-- Request correlation id. -/
  reqid : Nat
  /-- Original sink. -/
  source : Uri
  /-- Original source. -/
  sink : Uri
  /-- Copied request TTL. -/
  ttl : Nat
  /-- Copied priority. -/
  priority : UPriority
  /-- Absent normalizes to effective OK (`0`); unrecognized signed codes survive verbatim. -/
  code : Option RawCode
  /-- Raw bytes. -/
  body : Option Bytes
  /-- Trusted decode of body by the protobuf layer. Field order is immaterial. -/
  parsed : Option ReceivedStatus := none
  /-- Neutral wire/admission verdict separating terminal, final refusal, advisory and refusal. -/
  arrival : ArrivalClass := .terminal
  deriving DecidableEq, Repr

/-- Correlate and serialize canonical provider replies. Request IDs are even, provider IDs odd. -/
def answer (r : Request) (kind : ResultType) (f : Finish) : Option Response :=
  let base : Response :=
    ⟨2 * r.id + 1, r.id, r.method, r.source, r.ttl, r.priority, some (RawCode.ofUCode .ok), none,
      none, .terminal⟩
  match f with
  | .success data => some { base with body := some (if kind == .empty then [] else data) }
  | .failure err details =>
    if err.code = .ok then none
    else
      let diag := if details then some err.toReceived else none
      some { base with
        code := some (RawCode.ofUCode err.code)
        parsed := diag
        body := if details then some (Proto.status err) else none }

/-- Application outcome. Retains exact signed `RawCode`, optional matched diagnostics, optional
mismatched diagnostic candidate, and explicit tag for admitted final wire refusals. -/
structure Delivery where
  /-- Exact completion status (`0` = OK; nonzero includes unrecognized signed codes). -/
  code : RawCode
  /-- Success or diagnostic bytes. -/
  bytes : Option Bytes := none
  /-- Matched decoded diagnostics (`d.code = code`). -/
  details : Option ReceivedStatus := none
  /-- Mismatched decoded diagnostics exposed only as diagnostics (`d.code ≠ code`). -/
  mismatchedDetails : Option ReceivedStatus := none
  /-- Present iff this terminal error is an admitted final wire refusal (distinct from ordinary
  `Aborted` and non-terminal advisories). -/
  finalRefusalKind : Option Nat := none
  deriving DecidableEq, Repr

/-- Construct a delivery for a canonical `UCode`. -/
def Delivery.ofUCode (c : UCode) : Delivery := { code := RawCode.ofUCode c }

/-- Generic consumers tolerate absent successful payloads. Failure is governed by raw signed
commstatus; mismatched decoded details are exposed separately as diagnostics. -/
def consume (a : Response) : Delivery :=
  let code : RawCode := a.code.getD 0
  let matched := a.parsed.filter fun d => a.body.isSome && decide (d.code = code)
  let mismatched := a.parsed.filter fun d => a.body.isSome && decide (d.code ≠ code)
  if code == 0 then ⟨0, a.body, none, none, none⟩
  else ⟨code, a.body, matched, mismatched, none⟩

/-- Identity within a particular slot and tenure. -/
inductive Owner where
  /-- Request storage. -/
  | request
  /-- Result storage. -/
  | result
  /-- Notification storage. -/
  | callback
  deriving DecidableEq, Repr

/-- Per-owner eligibility for one release pass. -/
structure Pass where
  /-- Release can complete. -/
  ready : List Owner := []
  /-- Owners whose operation may wait. -/
  waiting : List Owner := []
  /-- Route prohibits waiting on abandonment. -/
  nonwaiting : Bool := true
  deriving DecidableEq, Repr

/-- Owners that must remain charged under this route policy. -/
def Pass.canFree (p : Pass) (o : Owner) : Bool :=
  p.ready.contains o && !(p.nonwaiting && p.waiting.contains o)

/-- Remove only eligible identities. Released owners never re-enter this tenure. -/
def clean (held : List Owner) (p : Pass) : List Owner :=
  held.filter fun o => !p.canFree o

/-- Callback storage belongs to the slot and carries a replacement generation. -/
structure Registration where
  /-- Replacement generation. -/
  serial : Nat
  /-- Scheduler callback identity. -/
  target : Nat
  /-- One timer is armed. -/
  armed : Bool
  deriving DecidableEq, Repr

/-- Terminal outcome, including a handle lost without abandonment cleanup. -/
inductive End where
  /-- Single accepted result. -/
  | delivered (d : Delivery)
  /-- Explicit abandonment. -/
  | abandoned
  /-- Lost handle, retained charges. -/
  | lost
  deriving DecidableEq, Repr

/-- Diagnostic reason attached to a logical deadline expiry. Computed identically whether expiry
occurred strictly past the deadline or on a failed required deadline-clock read (recorded
separately in `Slot.clockFailed`). -/
inductive TimeoutReason where
  /-- Last admitted non-terminal wire advisory kind (highest priority). -/
  | advisory (kind : Nat)
  /-- Last admission/wire refusal reason (never promoted to advisory). -/
  | refused (reason : UCode)
  /-- Pure deadline expiry with no prior refusal. -/
  | deadline
  deriving DecidableEq, Repr

/-- State for a single invocation. The timer never supplies a response. -/
structure Slot where
  /-- Local generation. -/
  tenure : Nat
  /-- Last monotonic sample. -/
  now : Nat
  /-- Absent only for validation failure. -/
  request : Option Request := none
  /-- Request entered transport. -/
  sent : Bool := false
  /-- At most one live registration. -/
  reg : Option Registration := none
  /-- Last assigned registration. -/
  serial : Nat := 0
  /-- Latched event, including during registration. -/
  ready : Bool := false
  /-- Callback deliveries. -/
  wakes : List Nat := []
  /-- Still charged. -/
  owned : List Owner := [.request, .result, .callback]
  /-- Release history. -/
  released : List Owner := []
  /-- Acceptance decision. -/
  outcome : Option End := none
  /-- Later caller observation. -/
  observed : Option Delivery := none
  /-- Explicit disposal is independent of the immutable decision. -/
  dropped : Bool := false
  /-- Admitted non-terminal wire advisory kind ONLY. -/
  advisory : Option Nat := none
  /-- Last ordinary admission/wire refusal reason (never populates `advisory`). -/
  lastRefusal : Option UCode := none
  /-- Count of refused arrivals on this slot. -/
  refused : Nat := 0
  /-- Whether expiry occurred due to a failed required deadline-clock read. -/
  clockFailed : Bool := false
  deriving DecidableEq, Repr

/-- Diagnostic for a deadline on a route. An admitted advisory takes precedence over ordinary
refusals; unprotected or refused arrivals NEVER populate `advisory`. A failed deadline-clock
read (recorded in `Slot.clockFailed`) never overwrites a prior advisory or refusal diagnostic. -/
def timeoutReason (s : Slot) : TimeoutReason :=
  match s.advisory with
  | some k => .advisory k
  | none =>
    match s.lastRefusal with
    | some c => .refused c
    | none => .deadline

/-- No action can install a caller-supplied request. -/
def beginCall (tenure id now : Nat) (i : Invocation) : Slot :=
  match prepare id now i with
  | .error code => { tenure, now, outcome := some (.delivered (Delivery.ofUCode code)) }
  | .ok r => { tenure, now, request := some r }

/-- Release eligible charges and append each released identity to the audit history. -/
def release (s : Slot) (p : Pass) : Slot :=
  { s with owned := clean s.owned p, released := s.released ++ s.owned.filter p.canFree }

/-- Completion retires callbacks but leaves results available for observation. -/
def finish (s : Slot) (e : End) : Slot :=
  { s with outcome := some e, reg := none, ready := false }

/-- Wake-before-retire: an asynchronous step that retires the registration delivers
the registered waiter its own wake in that step unless it was already woken in it. -/
def wakeRetired (before after : Slot) : Slot :=
  match before.reg with
  | some g =>
    if after.reg.isNone && !(after.wakes.drop before.wakes.length).contains g.target then
      { after with wakes := after.wakes ++ [g.target] }
    else after
  | none => after

/-- Close a pending tenure strictly past its logical deadline `D = r.start + r.ttl` before any
other transition, including abandonment or handle loss. Wakes any retired waiter. -/
def closeIfExpired (s : Slot) (now : Nat) : Slot :=
  match s.outcome, s.request with
  | none, some r =>
    if now > r.start + r.ttl then
      let closed := finish { s with now := max s.now now }
        (.delivered (Delivery.ofUCode .deadlineExceeded))
      wakeRetired s closed
    else { s with now := max s.now now }
  | _, _ => { s with now := max s.now now }

/-- Correlation is checked separately from carrier admission. -/
def correlated (r : Request) (a : Response) : Bool :=
  a.reqid == r.id && a.source == r.method && a.sink == r.source

/-- Timeout and accepted answer share the same sampled acceptance clock. -/
def progress (s : Slot) (r : Request) (a : Option Response) : Slot :=
  if s.now > r.start + r.ttl then finish s (.delivered (Delivery.ofUCode .deadlineExceeded))
  else match a with
    | none => s
    | some x =>
      if !s.sent || !correlated r x then s
      else match x.arrival with
        | .refused why =>
          { s with refused := s.refused + 1, lastRefusal := some why }
        | .advisory kind =>
          { s with advisory := some kind }
        | .finalRefusal kind =>
          finish s (.delivered {
            code := RawCode.ofUCode .aborted
            finalRefusalKind := some kind })
        | .terminal =>
          finish s (.delivered (consume x))

/-- Recheck the latched event after registration. Callback delivery consumes the latch. -/
def recheck (s : Slot) : Slot :=
  match s.reg with
  | none => s
  | some reg =>
    if s.ready then { s with ready := false, wakes := s.wakes ++ [reg.target] } else s

/-- Caller event. Tenure and monotone sample are supplied independently. -/
inductive Action where
  /-- Transport handoff or local send failure. -/
  | submit (code : UCode)
  /-- Incoming answer. -/
  | response (answer : Response)
  /-- Initial registration or own replacement. -/
  | register (target : Nat)
  /-- Arm this registration. -/
  | arm (serial : Nat)
  /-- Scheduler timer delivery. -/
  | fire (serial : Nat)
  /-- Event being awaited. -/
  | notify
  /-- Explicit progress. -/
  | poll
  /-- Runtime observes peer failure. -/
  | peerDeath
  /-- Required deadline-clock read failed while pending ( neutral parity). -/
  | clockFailed
  /-- Owner-specific cleanup on the abandoning step. -/
  | abandon (pass : Pass)
  /-- Handle lost without cleanup. -/
  | lose
  /-- Read committed outcome. -/
  | observe
  /-- Deferred owner release. -/
  | cleanup (pass : Pass)

/-- Install or replace the callback and its timer before returning pending.
Only poll and register are external wait operations. Other events are runtime inputs. -/
def waitStep (s : Slot) (r : Request) (target : Nat) : Slot :=
  let g := s.serial + 1
  progress (recheck { s with serial := g, reg := some ⟨g, target, true⟩ }) r none

/-- A valid wake causes another progress step, preserving the authoritative deadline. -/
def activeCore (s : Slot) (r : Request) : Action → Slot
  | .submit code =>
    if s.now > r.start + r.ttl then progress s r none
    else if s.sent then s
    else if code = .ok then { s with sent := true }
    else finish s (.delivered (Delivery.ofUCode code))
  | .response a =>
    if s.sent && correlated r a then progress (recheck { s with ready := true }) r (some a)
    else progress s r none
  | .poll => waitStep s r ((s.reg.map Registration.target).getD s.tenure)
  | .register target => waitStep s r target
  | .notify => progress (recheck { s with ready := true }) r none
  | .arm n => { s with reg := s.reg.map fun g => if g.serial == n then
      { g with armed := true } else g }
  | .fire n =>
    if s.reg.any (fun g => g.serial == n && g.armed) then
      progress (recheck { s with ready := true }) r none
    else s
  | .peerDeath =>
    let t := recheck { s with ready := true }
    if s.now > r.start + r.ttl then progress t r none
    else if s.sent then finish t (.delivered (Delivery.ofUCode .unavailable)) else s
  | .clockFailed =>
    finish { s with clockFailed := true } (.delivered (Delivery.ofUCode .deadlineExceeded))
  | .abandon pass => release (finish s .abandoned) pass
  | .lose => finish s .lost
  | _ => s

/-- Runtime events complete asynchronously; poll and register are the caller's own synchronous
progress, and abandonment, loss and observation are caller actions. -/
def Action.async : Action → Bool
  | .submit _ | .response _ | .notify | .fire _ | .peerDeath | .clockFailed => true
  | _ => false

/-- Caller and runtime transitions. Every asynchronous terminal edge goes through
`wakeRetired`, so a registered waiter is never left without a wake. -/
def active (s : Slot) (r : Request) (a : Action) : Slot :=
  if a.async then wakeRetired s (activeCore s r a) else activeCore s r a

/-- Terminal processing never changes the decision. A lost handle remains charged. -/
def retired (s : Slot) (e : End) (a : Action) : Slot :=
  match e, a with
  | .delivered d, .observe => if s.dropped then s else { s with observed := some d }
  | .delivered _, .abandon pass => release { s with dropped := true } pass
  | .abandoned, .cleanup pass => release s pass
  | .delivered _, .cleanup pass => if s.dropped || s.observed.isSome then release s pass else s
  | _, _ => s

/-- Refuse old samples and callback generations before touching the slot. Strictly past logical
deadline `D` (`r.start + r.ttl < now`), close the pending tenure as `DeadlineExceeded` FIRST
before running any transition — separating handle disposal from decision commitment. -/
def drive (s : Slot) (generation now : Nat) (a : Action) : Slot :=
  if generation != s.tenure || now < s.now then s
  else
    let t := closeIfExpired s now
    match t.outcome, t.request with
    | some e, _ => retired t e a
    | none, some r => active t r a
    | _, _ => t

/-- One method handler can run concurrently with two caller slots. Transport receipt (`received`)
is explicit and checked against TTL before handler `dispatch`. -/
structure System where
  /-- Runtime sample. -/
  now : Nat := 0
  /-- Fresh generation, also unique across slots. -/
  next : Nat := 0
  /-- Two independent registrations. -/
  slots : Bool → Option Slot := fun _ => none
  /-- Registered handler. -/
  method : Option (Uri × ResultType) := none
  /-- Already dispatched work. -/
  handler : Option (Request × ResultType) := none
  /-- Successful handoffs. -/
  traffic : List Request := []
  /-- Transport-admitted requests with verified receipt timestamp (`receivedAt ≤ start + ttl`). -/
  received : List (Request × Nat) := []
  /-- Peer effects, once per request. -/
  dispatched : List Nat := []
  /-- Successful response handoffs. -/
  replies : List Response := []
  /-- Capacity and transport failures. -/
  refusals : List UCode := []

/-- One runtime operation at a monotonic clock sample. -/
inductive Event where
  /-- Allocate an unused or released slot. -/
  | invoke (index : Bool) (i : Invocation)
  /-- Tagged caller event. -/
  | act (index : Bool) (generation : Nat) (a : Action)
  /-- Attach handler. -/
  | register (u : Uri) (kind : ResultType)
  /-- Block future dispatch. -/
  | unregister
  /-- Explicit transport receipt checking request TTL (`r.start ≤ now ≤ start + ttl`). -/
  | receive (id : Nat)
  /-- Peer handles a transport-admitted request. -/
  | dispatch (id : Nat)
  /-- Handler finishes and attempts send. -/
  | complete (result : Finish) (handoff : UCode)
  /-- Route a server answer to the caller. -/
  | deliver (index : Bool) (generation id : Nat)

/-- Close every pending slot strictly past its deadline across the whole system. -/
def closeAllDue (m : System) (now : Nat) : System :=
  { m with
    now
    slots := fun i => (m.slots i).map (fun s => closeIfExpired s now) }

/-- Update only the addressed slot. Append a handoff exactly on the unsent-to-sent edge. -/
def put (m : System) (i : Bool) (s : Slot) (transmit : Bool) : System :=
  { m with
    slots := fun k => if k == i then some s else m.slots k,
    traffic := m.traffic ++ (if transmit then s.request.toList else []) }

/-- Release and terminal retirement are both required for reuse. -/
def available (s : Slot) : Bool := s.outcome.isSome && s.owned.isEmpty

/-- A caller action cannot erase a request or reverse peer effects. -/
def act (m : System) (i : Bool) (n : Nat) (a : Action) : System :=
  match m.slots i with
  | none => m
  | some s =>
    let t := drive s n m.now a
    put m i t (!s.sent && t.sent)

/-- A capacity refusal is observable and does not overwrite admitted work. -/
def refuse (m : System) (c : UCode) : System := { m with refusals := m.refusals ++ [c] }

/-- Transport receipt verifies timely delivery (`r.start ≤ m.now ≤ r.start + r.ttl`) before a
request enters the server's admitted queue. -/
def receiveRequest (m : System) (id : Nat) : System :=
  match m.traffic.find? (·.id == id) with
  | none => refuse m .notFound
  | some r =>
    if m.received.any (fun p => p.1.id == id) then refuse m .failedPrecondition
    else if m.now < r.start || m.now > r.start + r.ttl then refuse m .deadlineExceeded
    else { m with received := m.received ++ [(r, m.now)] }

/-- Single-handler dispatch requires a matching request already admitted by transport receipt
-/
def dispatch (m : System) (id : Nat) : System :=
  if m.handler.isSome then refuse m .resourceExhausted
  else match m.method, m.received.find? (fun p => p.1.id == id) with
    | some (u, k), some (r, _) =>
      if r.method == u && !m.dispatched.contains id then
        { m with handler := some (r, k), dispatched := m.dispatched ++ [id] }
      else refuse m .failedPrecondition
    | _, _ => refuse m .notFound

/-- Couple registrations, requests, transport receipt, peer effects, handoff outcomes and
delivery. Closes every pending tenure strictly past `D` before any transition. -/
def step (m : System) (now : Nat) (e : Event) : System :=
  if now < m.now then m else
  let t := closeAllDue m now
  match e with
  | .invoke i args =>
    if (t.slots i).all available then
      put { t with next := t.next + 1 } i (beginCall t.next (2 * t.next) now args) false
    else refuse t .resourceExhausted
  | .act i n a => act t i n a
  | .register u k =>
    if !u.method then refuse t .invalidArgument
    else if t.handler.isSome || t.method.isSome then refuse t .resourceExhausted
    else { t with method := some (u, k) }
  | .unregister => { t with method := none }
  | .receive id => receiveRequest t id
  | .dispatch id => dispatch t id
  | .complete result code =>
    match t.handler with
    | none => refuse t .failedPrecondition
    | some (r, k) =>
      match answer r k result with
      | none => refuse t .invalidArgument
      | some a =>
        let done := { t with handler := none }
        if code = .ok then { done with replies := t.replies ++ [a] } else refuse done code
  | .deliver i n id =>
    match t.replies.find? (·.id == id) with
    | none => refuse t .notFound
    | some a => act t i n (.response a)

/-- Execute a finite runtime trace. -/
def run (es : List (Nat × Event)) : System := es.foldl (fun m e => step m e.1 e.2) {}

end UPProtocol.Execution.Rpc
