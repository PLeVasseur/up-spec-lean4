import UPProtocol.Spec.Execution.Wire

/-!
# RPC provider and caller in a two-slot runtime

## Main definitions
The caller creates an invocation, hands off, accepts once, then observes.
`drive` processes one tagged event. `step` connects two such slots to one server.

## up-spec References
* up-l2/api.adoc:303-483 and basics/error_model.adoc:112-183
* basics/uattributes.adoc:509-580,642-790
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
  deriving DecidableEq, Repr

/-- Validate before constructing a request. Even a positive microsecond gets a full ms. -/
def prepare (id now : Nat) (i : Invocation) : Except UCode Request :=
  let ttl := (i.micros.toNat + 999) / 1000
  let p := i.priority.getD .cs4
  if i.method.method && i.source.reply && p.isRpcEligible && 0 < ttl && ttl ≤ 0xffffffff then
    .ok ⟨id, now, i.method, i.source, ttl, p, i.payload, i.protectedRoute⟩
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

/-- Raw response and optional decoded UStatus candidate supplied by the protobuf layer. -/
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
  /-- Absent normalizes to OK. -/
  code : Option UCode
  /-- Raw bytes. -/
  body : Option Bytes
  /-- Trusted decode of body by the protobuf layer. Field order is immaterial. -/
  parsed : Option Status := none
  /-- Result of preceding protection checks. -/
  protectedReply : Bool := false
  deriving DecidableEq, Repr

/-- Correlate and serialize. Request IDs are even, provider IDs are odd. -/
def answer (r : Request) (kind : ResultType) (f : Finish) : Option Response :=
  let base : Response :=
    ⟨2 * r.id + 1, r.id, r.method, r.source, r.ttl, r.priority, some .ok, none,
      none, r.protectedRoute⟩
  match f with
  | .success data => some { base with body := some (if kind == .empty then [] else data) }
  | .failure err details =>
    if err.code = .ok then none
    else
      let diag := if details then some err else none
      some { base with code := some err.code, parsed := diag, body := diag.map Proto.status }

/-- Application outcome. An error retains available raw and matched decoded diagnostics. -/
structure Delivery where
  /-- Completion status. -/
  code : UCode
  /-- Success or diagnostic bytes. -/
  bytes : Option Bytes := none
  /-- Checked diagnostics. -/
  details : Option Status := none
  deriving DecidableEq, Repr

/-- Generic consumers tolerate absent successful payloads. Failure is governed by commstatus. -/
def consume (a : Response) : Delivery :=
  let code := a.code.getD .ok
  let diag := a.parsed.filter fun d => a.body.isSome && decide (d.code = code)
  ⟨code, a.body, if code = .ok then none else diag⟩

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
  /-- Advisory response status takes precedence over ordinary protection failures. -/
  advisory : Option UCode := none
  /-- Unprotected answers. -/
  refused : Nat := 0
  deriving DecidableEq, Repr

/-- Diagnostic for a deadline on a protected route. An advisory survives later ordinary
refusals. The invocation itself still ends with DeadlineExceeded. -/
def timeoutReason (s : Slot) : Option UCode :=
  s.advisory <|> if s.refused > 0 then some .failedPrecondition else none

/-- No action can install a caller-supplied request. -/
def beginCall (tenure id now : Nat) (i : Invocation) : Slot :=
  match prepare id now i with
  | .error code => { tenure, now, outcome := some (.delivered { code }) }
  | .ok r => { tenure, now, request := some r }

/-- Release eligible charges and append each released identity to the audit history. -/
def release (s : Slot) (p : Pass) : Slot :=
  { s with owned := clean s.owned p, released := s.released ++ s.owned.filter p.canFree }

/-- Completion retires callbacks but leaves results available for observation. -/
def finish (s : Slot) (e : End) : Slot :=
  { s with outcome := some e, reg := none, ready := false }

/-- Correlation is checked separately from carrier admission. -/
def correlated (r : Request) (a : Response) : Bool :=
  a.reqid == r.id && a.source == r.method && a.sink == r.source

/-- Timeout and accepted answer share the same sampled acceptance clock. -/
def progress (s : Slot) (r : Request) (a : Option Response) : Slot :=
  if s.now > r.start + r.ttl then finish s (.delivered { code := .deadlineExceeded })
  else match a with
    | none => s
    | some x =>
      if !s.sent || !correlated r x then s
      else if r.protectedRoute && !x.protectedReply then
        { s with refused := s.refused + 1
                 advisory := (x.code.filter (· != .ok)).orElse fun _ => s.advisory }
      else finish s (.delivered (consume x))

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
def active (s : Slot) (r : Request) : Action → Slot
  | .submit code =>
    if s.now > r.start + r.ttl then progress s r none
    else if s.sent then s
    else if code = .ok then { s with sent := true }
    else finish s (.delivered { code })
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
    else if s.sent then finish t (.delivered { code := .unavailable }) else s
  | .abandon pass => release (finish s .abandoned) pass
  | .lose => finish s .lost
  | _ => s

/-- Terminal processing never changes the decision. A lost handle remains charged. -/
def retired (s : Slot) (e : End) (a : Action) : Slot :=
  match e, a with
  | .delivered d, .observe => if s.dropped then s else { s with observed := some d }
  | .delivered _, .abandon pass => release { s with dropped := true } pass
  | .abandoned, .cleanup pass => release s pass
  | .delivered _, .cleanup pass => if s.dropped || s.observed.isSome then release s pass else s
  | _, _ => s

/-- Refuse old samples and callback generations before touching the slot. -/
def drive (s : Slot) (generation now : Nat) (a : Action) : Slot :=
  if generation != s.tenure || now < s.now then s
  else
    let t := { s with now }
    match s.outcome, s.request with
    | some e, _ => retired t e a
    | none, some r => active t r a
    | _, _ => s

/-- One method handler can run concurrently with two caller slots. -/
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
  /-- Peer handles a submitted request. -/
  | dispatch (id : Nat)
  /-- Handler finishes and attempts send. -/
  | complete (result : Finish) (handoff : UCode)
  /-- Route a server answer to the caller. -/
  | deliver (index : Bool) (generation id : Nat)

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

/-- Single-handler dispatch requires a matching, previously handed-off request. -/
def dispatch (m : System) (id : Nat) : System :=
  if m.handler.isSome then refuse m .resourceExhausted
  else match m.method, m.traffic.find? (·.id == id) with
    | some (u, k), some r =>
      if r.method == u && !m.dispatched.contains id then
        { m with handler := some (r, k), dispatched := m.dispatched ++ [id] }
      else refuse m .failedPrecondition
    | _, _ => refuse m .notFound

/-- Couple registrations, requests, peer effects, handoff outcomes and delivery. -/
def step (m : System) (now : Nat) (e : Event) : System :=
  if now < m.now then m else
  let t := { m with now }
  match e with
  | .invoke i args =>
    if (m.slots i).all available then
      put { t with next := m.next + 1 } i (beginCall m.next (2 * m.next) now args) false
    else refuse t .resourceExhausted
  | .act i n a => act t i n a
  | .register u k =>
    if !u.method then refuse t .invalidArgument
    else if m.handler.isSome || m.method.isSome then refuse t .resourceExhausted
    else { t with method := some (u, k) }
  | .unregister => { t with method := none }
  | .dispatch id => dispatch t id
  | .complete result code =>
    match m.handler with
    | none => refuse t .failedPrecondition
    | some (r, k) =>
      match answer r k result with
      | none => refuse t .invalidArgument
      | some a =>
        let done := { t with handler := none }
        if code = .ok then { done with replies := m.replies ++ [a] } else refuse done code
  | .deliver i n id =>
    match m.replies.find? (·.id == id) with
    | none => refuse t .notFound
    | some a => act t i n (.response a)

/-- Execute a finite runtime trace. -/
def run (es : List (Nat × Event)) : System := es.foldl (fun m e => step m e.1 e.2) {}

end UPProtocol.Execution.Rpc
