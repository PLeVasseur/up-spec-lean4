import UPProtocol.Spec.Transport.Routes

/-!
# Per-receiver publication, callbacks and teardown

## Main definitions

`Port`, `plan`, `publish`, `control`, `teardown`, `takeNext`, `drop`, `cleanup`.

## Main theorems

See `UPProtocol.Thm.Transport.Custody` for proofs of the following results.
`library_lookup_first`, `in_sink_refused`, `closed_receive`.

## up-spec References

* `up-l1/utransport-owned/receive-and-teardown.adoc`
  * `req~utransport-owned-pull-least-recent~1`
  * `req~utransport-owned-push-activate-repeat-refused~1`
  * `req~utransport-owned-unknown-route-activate-not-found~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
-/

namespace UPProtocol.Transport

/-- Middleware faults occur before handoff or after a real exposure. -/
inductive Signal where
  /-- No fault. -/
  | normal
  /-- Unavailable before exposure. -/
  | linkDown
  /-- Queue data loss. -/
  | overrun
  /-- Transfer acknowledgement lost. -/
  | ackLost
  deriving DecidableEq

/-- Preserve specific failure causes. -/
def Signal.code : Signal → UCode
  | .normal => .ok
  | .linkDown => .unavailable
  | .overrun => .dataLoss
  | .ackLost => .unknown

/-- A key identifies one tenure, shared by a publication's distinct receiver tickets. -/
structure Key where
  /-- Route that issued the handle. -/
  route : Nat
  /-- Backing region or private arena index. -/
  index : Nat
  /-- Tenure of this index. -/
  generation : Nat
  deriving DecidableEq

/-- An individual receiver's capability. -/
structure Ticket where
  /-- Publication being delivered. -/
  key : Key
  /-- One stable target identity. -/
  receiver : Nat
  deriving DecidableEq

/-- Keep callback identity and its frame even after self-detach. -/
structure Callback where
  /-- Identity retained through self-detach. -/
  sink : Nat
  /-- Frame held by this invocation. -/
  ticket : Ticket
  deriving DecidableEq

/-- The same FIFO and callback discipline governs copies and shared leases. -/
structure Port where
  /-- Terminal admission cutoff. -/
  closed : Bool := false
  /-- Attachment still permitted. -/
  startup : Bool := true
  /-- Attached sink identity. -/
  sink : Option Nat := none
  /-- Activation completed. -/
  active : Bool := false
  /-- Current callback including retained sink state. -/
  running : Option Callback := none
  /-- Undelivered FIFO tickets. -/
  queued : List Ticket := []
  /-- Tickets with read access. -/
  held : List Ticket := []
  /-- Returned tickets waiting for cleanup. -/
  pending : List Ticket := []
  deriving DecidableEq

/-- Occupancy counts only undelivered entries of this receiver. -/
def Port.queue (s : Port) (receiver : Nat) : List Ticket :=
  s.queued.filter (·.receiver == receiver)

/-- Commit set computed from one capacity snapshot, before any exposure. -/
def plan (r : Route) (s : Port) : List Nat :=
  let room := r.receivers.filter fun i => (s.queue i).length < r.depth
  match r.policy with
  | .evict => r.receivers
  | .refuse => room
  | .wait | .atomic => if room.length == r.receivers.length then room else []

/-- Each full queue evicts only its own oldest ticket under evict-oldest. -/
def enqueue (r : Route) (s : Port) (k : Key) (targets : List Nat) : Port :=
  let dropped := targets.filterMap fun i =>
    if r.policy == .evict && (s.queue i).length ≥ r.depth then (s.queue i).head? else none
  let keep := s.queued.filter (!dropped.contains ·)
  { s with queued := keep ++ targets.map (⟨k, ·⟩) }

/-- The status and the actually exposed receiver identities travel together. -/
structure Publication where
  /-- Transfer or refusal result. -/
  code : UCode
  /-- Queue state after the attempt. -/
  port : Port
  /-- Recipients actually committed. -/
  exposed : List Nat := []
  deriving DecidableEq

/-- Failure before exposure creates no tickets. Loss of acknowledgement preserves the commit. -/
def publish (r : Route) (s : Port) (k : Key) (event : Signal) : Publication :=
  let targets := plan r s
  if s.closed || k.route != r.number then ⟨.notFound,s,[]⟩
  else if event == .linkDown || event == .overrun then ⟨event.code,s,[]⟩
  else if targets.isEmpty && !r.receivers.isEmpty then ⟨.resourceExhausted,s,[]⟩
  else ⟨event.code, enqueue r s k targets, targets⟩

/-- Distinguish a direct binding call from a call resolved by the Library. -/
inductive Boundary where
  /-- Application-facing Library. -/
  | library
  /-- Direct binding operation. -/
  | binding
  deriving DecidableEq

/-- Supported control operations. -/
inductive Control where
  /-- Install the named sink during initialization. -/
  | attach (sink : Nat)
  /-- Start delivery. -/
  | activate
  /-- Cancel unhanded work and remove sink. -/
  | detach
  /-- End route admission. -/
  | close
  deriving DecidableEq

-- SPEC-GAP [A02-U02]: direct unsupported activate/detach on an unknown handle.
/-- Apply the two possible readings only to the underspecified direct-call case. -/
def unknown (b : Boundary) (push : Bool) (cmd : Control) (preferMethod := true) : UCode :=
  if cmd == .close then .ok
  else if b == .library || push then .notFound
  else match cmd with
    | .attach _ => .unimplemented
    | _ => if preferMethod then .unimplemented else .notFound

/-- Closing removes admission and only unhanded tickets. -/
def Port.close (s : Port) : Port :=
  { s with closed := true, sink := none, active := false, queued := [] }

/-- None denotes waiting for another invocation, never a completed refusal. -/
def control (h : Handle) (s : Port) (b : Boundary) (cmd : Control)
    (caller : Option Callback := none) : Option UCode × Port :=
  let push := h.capability.methods.any (· != .pull)
  let wait := s.running.isSome && s.running != caller
  if s.closed then (some (unknown b push cmd), s)
  else match cmd with
    | .close => if wait then (none,s) else (some .ok, s.close)
    | .attach id =>
      if !push then (some .unimplemented,s)
      else if h.route.delivery == .pull then (some .failedPrecondition,s)
      else if s.sink.isSome then (some .alreadyExists,s)
      else if !s.startup then (some .failedPrecondition,s)
      else (some .ok, { s with sink := some id })
    | .activate =>
      if !push || h.route.delivery == .pull || s.sink.isNone || s.active then
        (some .failedPrecondition,s)
      else (some .ok, { s with active := true, startup := false })
    | .detach =>
      if h.route.delivery == .pull || s.sink.isNone then (some .failedPrecondition,s)
      else if wait then (none,s)
      else (some .ok, { s with sink := none, active := false, queued := [] })

/-- Before transport teardown, check the caller and quiescence of every route. -/
def teardown (ports : List Port) (caller : Option Callback) : Option UCode × List Port :=
  if caller.isSome then (some .failedPrecondition,ports)
  else if ports.any (·.running.isSome) then (none,ports)
  else (some .ok, ports.map Port.close)

/-- Push and pull both take only the oldest entry for this receiver. -/
def takeNext (h : Handle) (s : Port) (receiver : Nat) (push : Bool)
    (event := Signal.normal) (b := Boundary.library) : Except UCode (Option Ticket × Port) := do
  let supported := push || h.capability.methods.contains .pull
  if b == .binding && !supported then throw .unimplemented
  if s.closed || !h.route.receivers.contains receiver then throw .notFound
  if !supported then throw .unimplemented
  if push == (h.route.delivery == .pull) then throw .failedPrecondition
  if push && (!s.active || s.running.isSome || s.sink.isNone) then throw .failedPrecondition
  if event != .normal then throw event.code
  let some t := (s.queue receiver).head? | return (none,s)
  let call := if push then s.sink.map (⟨·, t⟩) else none
  return (some t, { s with queued := s.queued.erase t, held := t :: s.held, running := call })

/-- Borrowed frames end with the callback. Retained frames await explicit drop. -/
def finishCall (h : Handle) (s : Port) : Port :=
  match s.running with
  | none => s
  | some c =>
    if h.route.delivery == .borrowed then
      { s with running := none, held := s.held.erase c.ticket, pending := c.ticket :: s.pending }
    else { s with running := none }

/-- A deferred return loses read authority immediately and remains charged. -/
def drop (h : Handle) (s : Port) (t : Ticket) : Option Port :=
  if !s.held.contains t || (h.route.delivery == .borrowed &&
      s.running.any (·.ticket == t)) then none
  else some { s with held := s.held.erase t, pending := t :: s.pending }

/-- Only a pending return can complete, once. -/
def cleanup (s : Port) (t : Ticket) : Option Port :=
  if s.pending.contains t then some { s with pending := s.pending.erase t } else none

/-- All outstanding charges, including deferred middleware work. -/
def Port.tickets (s : Port) : List Ticket := s.queued ++ s.held ++ s.pending

end UPProtocol.Transport
