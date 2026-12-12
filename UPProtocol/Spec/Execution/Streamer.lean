import UPProtocol.Spec.Execution.Carrier

/-!
# One locked route, its worker and reserved reverse slot

## Main definitions
Each taken occurrence owns a stable ordinal. `step` latches gates separately from
worker release. `account` executes the error attempt while recording a loss.
The journal is proof instrumentation. Fixed counters are projections of its contents.

## up-spec References
* up-l2/dispatchers/README.adoc:107-196,313-345,402-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:75-105,193-253,395-439,460-608
* up-l2/streamer/workers-and-route-gates.adoc:390-504
* up-l2/streamer/egress-metadata-and-invariants.adoc:127-199,520-652
-/

namespace UPProtocol.Execution.Streamer

/-- Runtime observations, independent of static address reservation. -/
structure Reverse where
  /-- Reverse gate. -/
  enabled : Bool := true
  /-- Egress has capacity. -/
  capacity : Bool := true
  /-- One nonwaiting handoff result. -/
  submit : UCode := .ok
  deriving Repr

/-- Fresh response identity is abstracted by a route and occurrence pair. -/
structure ErrorReply where
  /-- Fresh UUID allocation key. -/
  fresh : Nat × Nat
  /-- Original request id. -/
  reqid : Id
  /-- Original target. -/
  source : Uri
  /-- Original source. -/
  sink : Uri
  /-- Copied priority. -/
  priority : UPriority
  /-- Copied timeout. -/
  ttl : UInt32
  /-- Selected code. -/
  status : UCode
  deriving DecidableEq, Repr

/-- Attempt and handoff outcome. A failed attempt frees its reservation immediately. -/
inductive Outcome where
  /-- No submission possible. -/
  | skipped
  /-- Acquired and returned the slot. -/
  | failed
  /-- Transferred ownership until reverse release. -/
  | sent
  deriving DecidableEq, Repr

/-- One report for a recognizable RPC request, regardless of reverse availability. -/
structure Report where
  /-- Absent if the target is missing. -/
  generated : Option ErrorReply
  /-- Exactly one disposition. -/
  outcome : Outcome
  deriving DecidableEq, Repr

/-- Reverse eligibility depends on the ingress address even when another check wins. -/
def report (r : Route) (id : Nat) (f : Frame) (why : Cause) (busy : Option Nat)
    (rev : Reverse) : Report :=
  let answer := f.sink.map fun source =>
    ErrorReply.mk (r.id, id) f.id source f.source f.priority f.ttl (code why)
  if f.source != r.source || !f.source.reply || !f.sink.any Uri.method || busy.isSome ||
      !rev.enabled || !rev.capacity then ⟨answer, .skipped⟩
  else ⟨answer, if rev.submit = .ok then .sent else .failed⟩

/-- Responsibility for a single recorded refusal. -/
inductive CounterOwner where
  /-- Prior primitive increment. -/
  | primitive
  /-- Streamer increment. -/
  | worker
  deriving DecidableEq, Repr

/-- Exactly one cause and counter owner per occurrence. -/
structure Loss where
  /-- Locked route id. -/
  route : Nat
  /-- Named refusal. -/
  cause : Cause
  /-- Primitive or worker. -/
  counted : CounterOwner
  /-- RPC disposition if applicable. -/
  rpc : Option Report
  deriving DecidableEq, Repr

/-- Terminal ownership decision, keyed in the journal by admission ordinal. -/
inductive Final where
  /-- Ownership transferred. -/
  | forwarded (carrier : Transfer)
  /-- Release by worker. -/
  | discarded (loss : Loss)
  deriving DecidableEq, Repr

/-- A live ticket retains the immutable carrier and remaining retry budget. -/
inductive Stage where
  /-- Unsubmitted. -/
  | preparing
  /-- Submit outstanding. -/
  | invoked
  /-- Waiting for a worker retry. -/
  | parked
  /-- Literal rules give no authorized unparked disposition. -/
  | conflict (why : Cause)
  deriving DecidableEq, Repr

/-- Worker-held frame. -/
structure Ticket where
  /-- Original immutable message. -/
  frame : Frame
  /-- Remaining retries plus any unspent initial attempt while parked. -/
  fuel : Nat
  /-- Current handoff state. -/
  stage : Stage
  deriving DecidableEq, Repr

/-- Route state plus a ghost journal keyed by unique occurrence, independent of UUID equality. -/
structure State where
  /-- Fresh ordinal. -/
  next : Nat := 0
  /-- First gate change. -/
  gate : Option Closure := none
  /-- Later causes are retained too. -/
  causes : List Closure := []
  /-- Open obligations. -/
  pending : Nat → Option Ticket := fun _ => none
  /-- Retained FIFO. -/
  parked : List Nat := []
  /-- Immutable completed decisions. -/
  journal : Nat → Option Final := fun _ => none
  /-- Reserved reverse owner. -/
  busy : Option Nat := none
  /-- Completed worker-side releases. -/
  released : List Nat := []
  /-- Possible external transfers, including lost acknowledgments. -/
  physical : List Nat := []

/-- Remove the open obligation before recording its unique terminal disposition. -/
def settle (s : State) (id : Nat) (result : Final) : State :=
  if (s.journal id).isSome then s else
    { s with
      pending := fun n => if n == id then none else s.pending n,
      parked := s.parked.erase id,
      journal := fun n => if n == id then some result else s.journal n }

-- SPEC-GAP [A04-S03]: A frame with no message has no request to correlate.
/-- Account at the loss site, including evictions, admission refusals and gate drains. -/
def account (r : Route) (s : State) (id : Nat) (input : Option Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse) : State :=
  if (s.journal id).isSome then s else
    let rpc := input.bind fun f =>
      if f.kind = .request then some (report r id f why s.busy rev) else none
    let busy := if rpc.any (·.outcome == .sent) then some id else s.busy
    settle { s with busy } id (.discarded ⟨r.id, why, who, rpc⟩)

/-- Replace an open ticket. -/
def hold (s : State) (id : Nat) (t : Ticket) : State :=
  { s with pending := fun n => if n == id then some t else s.pending n }

/-- Worker drop for a held ticket. -/
def drop (r : Route) (s : State) (id : Nat) (why : Cause) (rev : Reverse) : State :=
  match s.pending id with
  | none => s
  | some t => account r s id (some t.frame) why .worker rev

/-- Park a frame without consuming a retry attempt. Evictions use the same loss path. -/
def park (r : Route) (s : State) (id : Nat) (t : Ticket) (rev : Reverse) : State :=
  let add := fun (u : State) =>
    hold { u with parked := u.parked ++ [id] } id { t with stage := .parked }
  if s.parked.length < r.slots then add s
  else match r.overflow, s.parked with
    | .oldest, x :: xs =>
      let u := drop r s x .full rev
      add { u with parked := xs }
    | _, _ => account r s id (some t.frame) .full .worker rev

/-- Admission samples capacity before take. Untaken values remain with ingress. -/
inductive Capacity where
  /-- Defer before taking. -/
  | leave
  /-- Take into retention or apply overflow. -/
  | full
  /-- Take for preparation. -/
  | available
  deriving DecidableEq, Repr

/-- Malformation has its own input and needs no invented message. -/
inductive Ingress where
  /-- Unrecognizable carrier. -/
  | malformed
  /-- Recognized header. -/
  | message (f : Frame)
  deriving DecidableEq, Repr

/-- A single ingress action after the capacity observation. -/
def receiveFrame (r : Route) (s : State) (input : Ingress) (cap : Capacity) (wall : Option Nat)
    (who : CounterOwner) (rev : Reverse) : State :=
  let id := s.next
  let u := { s with next := id + 1 }
  if cap == .leave then s else match input with
  | .malformed => account r u id none .malformed who rev
  | .message f =>
    match refusal r s.gate.isSome wall f with
    | some why => account r u id (some f) why who rev
    | none =>
      let t : Ticket := ⟨f, r.retries, .preparing⟩
      -- A capacity-only park still has the original first attempt to spend.
      if cap == .full then park r u id { t with fuel := r.retries + 1 } rev
      else hold u id t

/-- Transport result with explicit distinction between failure and a lost acknowledgment. -/
inductive Return where
  /-- Committed on return. -/
  | success
  /-- Failed, no physical delivery. -/
  | failure (code : UCode)
  /-- Delivery possible despite failure. -/
  | ackLost
  deriving DecidableEq, Repr

/-- Isolated retry decision before journal effects. -/
inductive Decision where
  /-- Must retain. -/
  | retain
  /-- Named discard. -/
  | refuse (cause : Cause)
  /-- No listed discard justifies this stop. -/
  | gap (cause : Cause)
  deriving DecidableEq, Repr

-- SPEC-GAP [A04-S02]: Exhaustion and ineligibility are absent from the narrower list.
/-- Classify transient and retry-eligible independently using the deployment's UCode sets. -/
def failed (r : Route) (status : UCode) (room : Bool) (fuel : Nat) : Decision :=
  let stop := if r.amended then Decision.refuse else Decision.gap
  if !r.transient.any (fun x => decide (x = status)) || !room then .refuse .failed
  else if !r.eligible.any (fun x => decide (x = status)) then stop .ineligible
  else if fuel == 0 then stop .exhausted else .retain

/-- Start or retry only an open, checked frame. Remove the parked charge on invocation. -/
def submit (r : Route) (s : State) (id : Nat) (t : Ticket) (wall : Option Nat)
    (rev : Reverse) : State :=
  if t.stage != .preparing && t.stage != .parked then s
  else match refusal r s.gate.isSome wall t.frame with
    | some why => drop r s id why rev
    | none =>
      let fuel := if t.stage == .parked then t.fuel - 1 else t.fuel
      hold { s with parked := s.parked.erase id } id ⟨t.frame, fuel, .invoked⟩

/-- A failed return observes the clock again before any retention decision. -/
def onFailure (r : Route) (s : State) (id : Nat) (t : Ticket) (wall : Option Nat)
    (status : UCode) (rev : Reverse) : State :=
  match expiry t.frame wall with
  | some why => drop r s id why rev
  | none =>
    match failed r status (s.parked.length < r.slots) t.fuel with
    | .refuse why => drop r s id why rev
    | .gap why => hold s id { t with stage := .conflict why }
    | .retain => park r s id t rev

-- SPEC-GAP [A04-S04]: Interlocked transport cancels an in-progress call on closure.
/-- A noninterlocked provider exposes physical delivery after a close or lost acknowledgment. -/
def returned (r : Route) (s : State) (id : Nat) (t : Ticket) (wall : Option Nat)
    (result : Return) (interlocked : Bool) (rev : Reverse) : State :=
  let sent := { s with physical := s.physical ++ [id] }
  if t.stage != .invoked then s
  else if s.gate.isSome then
    let u := if !interlocked && (result == .success || result == .ackLost) then sent else s
    drop r u id ((refusal r true wall t.frame).getD .gated) rev
  else match result with
    | .success => settle sent id (.forwarded (transfer r t.frame))
    | .failure c => onFailure r s id t wall c rev
    | .ackLost => onFailure r sent id t wall .unavailable rev

/-- Gate latch never frees storage. An invoked ticket remains owned until return. -/
def sweep (r : Route) (s : State) (id : Nat) (wall : Option Nat) (rev : Reverse) : State :=
  match s.pending id with
  | none => s
  | some t =>
    if s.gate.isSome && t.stage != .invoked then
      drop r s id ((refusal r true wall t.frame).getD .gated) rev
    else s

/-- Events supplied in linearization order. A simultaneous gate and return uses gate-first. -/
inductive Event where
  /-- Take decision. -/
  | receiveFrame (input : Ingress) (capacity : Capacity) (owner : CounterOwner)
  /-- Latch a disable or trip. -/
  | close (cause : Closure)
  /-- Start submit. -/
  | start (id : Nat)
  /-- Return from submit. -/
  | finish (id : Nat) (result : Return) (interlocked : Bool)
  /-- One worker sweep unit. -/
  | drain (id : Nat)
  /-- Worker release of discarded storage. -/
  | release (id : Nat)
  /-- Successful error-response owner returns. -/
  | reverseDone (id : Nat)

/-- One worker or gate transition. Every mutation respects a terminal journal entry. -/
def step (r : Route) (s : State) (wall : Option Nat) (rev : Reverse) : Event → State
  | .receiveFrame input cap owner => receiveFrame r s input cap wall owner rev
  | .close cause => { s with gate := s.gate <|> some cause, causes := s.causes ++ [cause] }
  | .start i => (s.pending i).elim s fun t => submit r s i t wall rev
  | .finish i result locked =>
    (s.pending i).elim s fun t => returned r s i t wall result locked rev
  | .drain i => sweep r s i wall rev
  | .reverseDone i => if s.busy == some i then { s with busy := none } else s
  | .release i =>
    match s.journal i with
    | some (.discarded _) => { s with released := s.released.insert i }
    | _ => s

/-- Timed input includes the independently sampled reverse leg. -/
structure Input where
  /-- Worker or control action. -/
  event : Event
  /-- Unreadable is explicit. -/
  wall : Option Nat := some 0
  /-- Reverse route environment. -/
  reverse : Reverse := {}

/-- Apply one sample. -/
def applyInput (r : Route) (s : State) (a : Input) : State :=
  step r s a.wall a.reverse a.event

/-- Execute from an empty activated route. -/
def run (r : Route) (es : List Input) : State := es.foldl (applyInput r) {}

/-- All ordinal-tagged results. A missing result is still outstanding. -/
def rows (s : State) : List (Nat × Option Final) :=
  (List.range s.next).map fun i => (i, s.journal i)

/-- Count a projected terminal class on a whole trace. -/
def total (s : State) (p : Option Final → Nat) : Nat :=
  ((rows s).map (fun x => p x.2)).sum

/-- Project the RPC outcome only from recognizable lost requests. -/
def rpc : Option Final → Option Outcome
  | some (.discarded l) => l.rpc.map Report.outcome
  | _ => none

/-- Fixed-width saturating counter projection for a named cause, including primitive counts. -/
def counter (s : State) (why : Cause) : UInt32 :=
  let n := total s fun x => match x with
    | some (.discarded l) => if l.cause == why then 1 else 0
    | _ => 0
  (min 0xffffffff n).toUInt32

/-- A configured retry opportunity consists of at most one start and one return. -/
def opportunity (r : Route) (s : State) (id : Nat) (wall : Option Nat) (result : Return) :
    State :=
  let t := step r s wall {} (.start id)
  step r t wall {} (.finish id result true)

/-- A per-route worker slice. No other route can spend this budget. -/
def worker (r : Route) (s : State) (budget : Nat) (es : List Input) : State :=
  (es.take budget).foldl (applyInput r) s

/-- Dedicated service of one retained occurrence. Each sample grants two worker events. -/
def service (r : Route) (id : Nat) (s : State) (passes : List (Option Nat × Return)) :
    State :=
  passes.foldl (fun u p => opportunity r u id p.1 p.2) s

/-- Work remaining on a retained occurrence, measured in start-return pairs. -/
def work (s : State) (id : Nat) : Nat :=
  match s.pending id with
  | none => 0
  | some t => if t.stage == .parked then t.fuel + 1 else 0

/-- Isolation of budgets on a shared worker. -/
def shared (r q : Route) (a b : State) (left right : Nat) (xs ys : List Input) :
    State × State :=
  (worker r a left xs, worker q b right ys)

end UPProtocol.Execution.Streamer
