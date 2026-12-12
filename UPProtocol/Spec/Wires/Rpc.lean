import UPProtocol.Spec.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
answer implements the Rust finality specialization. correlate and step model live calls.

## Main theorems
final_excludes_delivery and advisory_precedes separate server and client decisions.

## up-spec References
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc
  (req~wire-e2e-data-id-undeclared-source-response-membership-after-tenure-tie~1)
* safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc
  (req~ssr-e2e-final-advisory-class~1)
-/

namespace UPProtocol.Wires.Rpc

open E2E

open Replay

/-- Response admission distinguishes integrity, numerical identity, echo and status. -/
inductive Failure where
  /-- Invalid configuration. -/
  | setup
  /-- Undeclared raw source. -/
  | membership
  /-- Invalid source or route. -/
  | invalidMetadata
  /-- Expired response. -/
  | ttl
  /-- Missing payload or another encoding on a protected route. -/
  | unprotected
  /-- Serialized extent or carrier admission. -/
  | encoding
  /-- Native extent outside the admitted set. -/
  | nativeShape
  /-- Failed native access preflight. -/
  | storage
  /-- Rejected writer evidence. -/
  | writer
  /-- Stateful request or topic refusal. -/
  | replay (why : Cause)
  /-- E2E verification failure. -/
  | wire (why : Fault)
  /-- Echoed Source ID differs. -/
  | misaddressed
  /-- Echoed incarnation differs. -/
  | stale
  /-- Echoed request counter differs. -/
  | wrongCall
  /-- Outer and protected status differ. -/
  | outerStatus
  /-- Ill-formed inner encoding after wire acceptance. -/
  | invalidInput
  /-- Declared fallible resource unavailable. -/
  | allocationFailed
  deriving Repr, DecidableEq

/-- An admitted frame has a present outer payload, even when the inner extent is zero. -/
structure Packet where
  /-- Complete physical extent. -/
  bytes : Bytes
  /-- Admitted raw source. -/
  sender : RawSource
  /-- Outer communication status. -/
  status : UCode
  /-- Outer payload identifier. -/
  encoding : Nat
  /-- Distinguish missing and zero-length payloads. -/
  present : Bool := true
  deriving Repr, DecidableEq

/-- Check request counter, incarnation and client ID independently of the outer status. -/
def checkEcho (call : Call) (bs : Bytes) : Option Failure :=
  if field bs 24 4 ≠ call.clientID then some .misaddressed
  else if (stamp bs).incarnation ≠ call.sent.incarnation then some .stale
  else if (stamp bs).counter ≠ call.sent.counter then some .wrongCall
  else if field bs 30 2 ≠ call.commstatus.toNat then some .outerStatus
  else none

/-- A deployment lists one identifier per distinct selected serialized composition.
See req~wire-e2e-serialized-distinct-encoding-id~1. -/
structure Deployment where
  /-- Agreed native protection identifier if selected. -/
  native : Option Nat
  /-- One entry per distinct serialized composition in this agreement. -/
  serialized : List Nat
  deriving DecidableEq, Repr

/-- Private-use scope. A colliding registry cannot enable either composition. -/
def Deployment.valid (d : Deployment) : Bool :=
  let ids := d.native.toList ++ d.serialized
  decide ids.Nodup && ids.all (fun n => decide (0xf000 ≤ n ∧ n ≤ 0xfffe))

/-- Trace of the common gates following metadata and, for replies, tenure admission. -/
inductive Gate where
  /-- Check raw membership. -/
  | membership
  /-- Check the applicable clocks. -/
  | time
  /-- Check presence and the protected identifier. -/
  | protection
  /-- Enter composition-specific processing. -/
  | composition
  deriving Repr, DecidableEq

/-- A refusal stops before the continuation. The trace records only entered gates. -/
inductive Screen (α : Type) where
  /-- No clocks or payload inspection. -/
  | missing
  /-- No format inspection. -/
  | expired
  /-- No wire access. -/
  | unprotected
  /-- The continuation ran. -/
  | checked (result : α)

/-- Observable gate prefix from the actual execution branch. -/
def Screen.trace {α : Type} : Screen α → List Gate
  | .missing => [.membership]
  | .expired => [.membership,.time]
  | .unprotected => [.membership,.time,.protection]
  | .checked _ => [.membership,.time,.protection,.composition]

/-- Use delayed computations even in strict execution (req~ssr-e2e-membership-check-order~1). -/
def screen {α : Type} (plan : Plan) (sender : RawSource) (timed protectedID : Unit → Bool)
    (check : Unit → α) : Screen α :=
  if !member plan sender then .missing
  else if !timed () then .expired
  else if !protectedID () then .unprotected
  else .checked (check ())

/-- Immutable call identity including a generation to disambiguate slot reuse. -/
structure Tenure where
  /-- Correlated method. -/
  method : Nat
  /-- Request correlation identifier. -/
  requestID : Nat
  /-- Slot reuse generation. -/
  generation : Nat
  deriving DecidableEq, Repr

/-- Client bookkeeping is separate from the sender replay table. -/
structure Client where
  /-- Current request identity. -/
  tenure : Tenure
  /-- This method's server set. -/
  plan : Plan
  /-- Request sender Data-ID. -/
  clientID : Nat
  /-- Outstanding request stamp. -/
  sent : Stamp
  /-- Wall-time TTL boundary. -/
  deadline : Nat
  /-- Still pending. -/
  openCall : Bool := true
  /-- Arrival check in progress. -/
  claimed : Bool := false
  /-- Most recent ordinary refusal. -/
  last : Option Failure := none
  /-- Most recent admitted advisory kind. -/
  advisory : Option Nat := none

/-- A claim is issued for a particular pending call and its exact route. -/
structure Claim (c : Client) where
  /-- Observed tie. -/
  observed : Tenure
  /-- Exactly this generation. -/
  same : observed = c.tenure
  /-- Method-specific declaration. -/
  method : c.plan.key.resource = c.tenure.method
  /-- Response route evidence. -/
  response : c.plan.key.kind = .response
  /-- Call is still pending. -/
  pending : c.openCall = true
  /-- No other arrival holds this claim. -/
  free : c.claimed = false

/-- A failed tie cannot write a call record. -/
def correlate (c : Client) (t : Tenure) : Option (Claim c) :=
  if h : t = c.tenure ∧ c.plan.key.resource = c.tenure.method ∧
      c.plan.key.kind = .response ∧ c.openCall = true ∧ c.claimed = false then
    match h with
    | ⟨same,method,kind,live,free⟩ => some ⟨t,same,method,kind,live,free⟩
  else none

/-- The caller serializes arrivals by publishing this reservation until the check finishes. -/
def claimed {c : Client} (_token : Claim c) : Client := {c with claimed := true}

/-- Per-frame return representation, including a deferred but still charged owner. -/
inductive Owner where
  /-- Live frame. -/
  | held
  /-- Transferred but still charged. -/
  | deferred
  /-- Credit restored. -/
  | returned
  deriving DecidableEq, Repr

/-- No transfer is repeated. Only completion restores the credit. -/
def returnOwner (o : Owner) (immediate : Bool) : Owner :=
  match o with
  | .returned => .returned
  | _ => if immediate then .returned else .deferred

/-- A single route counter is selected per debit. E2E bins use the exact error name. -/
inductive Counter where
  /-- Pre-substitution source refusal. -/
  | membership
  /-- Missing E2E header. -/
  | unprotected
  /-- Ordinary E2E refusal. -/
  | e2e
  /-- Other element preflight or inner processing. -/
  | element (why : Failure)
  deriving Repr, DecidableEq

/-- One accounting delta and disposition for the whole refused frame. -/
structure Charge where
  /-- Affected route. -/
  route : RouteKey
  /-- Exact bin name. -/
  cause : Failure
  /-- Only one counter family. -/
  counter : Counter
  /-- One increment. -/
  count : Nat
  /-- Transfer to the reserved return path. -/
  owner : Owner
  deriving Repr, DecidableEq

/-- Preflight is separate from wire refusal accounting (req~ssr-e2e-e2e-counter-once~1). -/
def counterFor : Failure → Counter
  | .membership => .membership
  | .unprotected => .unprotected
  | .wire _ | .replay _ | .misaddressed | .stale | .wrongCall | .outerStatus => .e2e
  | why => .element why

/-- Transfer the charged frame intact. A later return completion restores credit. -/
def debit (k : RouteKey) (why : Failure) : Charge :=
  ⟨k,why,counterFor why,1,returnOwner .held false⟩

/-- Logical route counters. All names in the E2E family share that route total. -/
abbrev Counters := RouteKey → Counter → Nat

/-- Apply a returned delta exactly once to the receiver's current route totals. -/
def post (counts : Counters) (d : Charge) : Counters :=
  fun k bin =>
    if k = d.route ∧ bin = d.counter then sat (counts k bin + d.count)
    else counts k bin

/-- Release the arrival claim in the same tenure and retain separate refusal records. -/
def refuse {c : Client} (token : Claim c) (why : Failure) : Client :=
  {claimed token with claimed := false, last := some why}

/-- Completion at TTL reports the last advisory ahead of any later ordinary refusal. -/
inductive Timeout where
  /-- Last advisory kind. -/
  | advisory (kind : Nat)
  /-- Last ordinary refusal. -/
  | refusal (cause : Failure)
  /-- No earlier refusal. -/
  | deadline
  deriving Repr, DecidableEq

/-- Only ordinary success carries an application value. Final refusal implies Aborted.
See req~ssr-e2e-final-completes-kind-named~1 and req~ssr-e2e-advisory-call-open~1. -/
inductive Outcome (α : Type) where
  /-- Application value, or a verified Value label on native routes. -/
  | value (result : α)
  /-- Ordinary failure with status and optional serialized detail. -/
  | ordinary (status : UCode) (detail : Option Bytes)
  /-- Terminal Aborted with the protected refusal kind. -/
  | finalRejection (kind : Nat)
  /-- Nonterminal advice, never a successful value. -/
  | advisory (kind : Nat)
  deriving Repr, DecidableEq

/-- Publication of an application value is restricted to a successful result. -/
def Outcome.application {α : Type} : Outcome α → Option α
  | .value v => some v
  | _ => none

/-- Completion status at the client boundary. Only advice leaves the call pending. -/
def Outcome.completionStatus {α : Type} : Outcome α → Option UCode
  | .value _ => some .ok
  | .ordinary status _ => some status
  | .finalRejection _ => some .aborted
  | .advisory _ => none

/-- Classify a verified row without asking a consumer to reinterpret the packet. -/
def outcome {α : Type} (p : Packet) (value : α) (detail : Option Bytes) : Outcome α :=
  match field p.bytes 29 1 with
  | 0 => .value value
  | 1 => .ordinary p.status detail
  | 2 => .finalRejection (field p.bytes 32 1)
  | _ => .advisory (field p.bytes 32 1)

/-- Release the tied arrival. Advice is the only accepted nonterminal case. -/
def accept {α : Type} {c : Client} (token : Claim c) : Outcome α → Client
  | .advisory k => {claimed token with claimed := false, advisory := some k}
  | _ => {claimed token with claimed := false, openCall := false}

/-- Last admitted advisory takes precedence at expiry. -/
def timeoutName (c : Client) : Timeout :=
  match c.advisory with
  | some k => .advisory k
  | none => (c.last.map Timeout.refusal).getD .deadline

/-- A timer and an arrival at one instant form a single event, carrying the current claim.
A missing wall reading expires the bound. The caller supplies a timer only without an arrival. -/
inductive Event (c : Client) (α : Type) where
  /-- No arrival competes at this instant. -/
  | timer
  /-- A tied, checked arrival. -/
  | arrival (token : Claim c) (decision : Except Failure (Outcome α))

/-- Return the terminal state along with its timeout indication, if any. -/
structure Update where
  /-- New tenure state. -/
  call : Client
  /-- Terminal timer event. -/
  timeout : Option Timeout := none

/-- Acceptance at equality precedes expiry. A refused arrival releases its claim.
Only an idle timer or the time gate can expire a call. Earlier refusals never run the clock. -/
def step {α : Type} (c : Client) (now : Option Nat) (event : Event c α) : Update :=
  let stop := fun x : Client => Update.mk {x with openCall := false} (some (timeoutName x))
  match event with
  | .timer =>
    if c.openCall && !c.claimed && now.all (fun t => c.deadline ≤ t) then stop c
    else {call := c}
  | .arrival _ (.error .ttl) => stop {c with claimed := false}
  | .arrival token (.error why) => {call := refuse token why}
  | .arrival token (.ok result) =>
    if now.any (fun t => t ≤ c.deadline) then {call := accept token result}
    else stop {c with claimed := false}

/-- Serialized idle event. Reusing the returned state prevents repeat timeout reports. -/
def expire (c : Client) (now : Nat) : Update := step (α := Unit) c (some now) .timer

/-- Server-side wire disposition, separate from the client's numerical validation. -/
inductive Answer where
  /-- Send nothing. -/
  | silent
  /-- Ordinary status 3. -/
  | invalidArgument
  /-- Protected refusal with finality and kind. -/
  | control (isFinal : Bool) (kind : Nat)
  deriving Repr, DecidableEq

/-- Rust-specific final cases use the history just before judgment. -/
def finalCase (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Bool :=
  match reference x.state with
  | none => false
  | some r =>
    match why with
    | .stale =>
      !p.increasing && decide (s.incarnation ≠ r.incarnation ∧ s.counter < p.limit.value) &&
        x.first.any (· != s.incarnation)
    | .retired =>
      p.increasing && p.strict && decide (r.retired = some s.incarnation) &&
        x.retiredHigh.any (fun h => h < s.counter)
    | .older =>
      p.increasing && p.strict && decide (s.incarnation < r.incarnation) &&
        r.retired.all (fun i => i < s.incarnation)
    | _ => false

/-- Corruption and mismatch cannot be echoed. Undeclared numbers get ordinary error status. -/
def answer (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Answer :=
  if p.route ≠ .request then .silent
  else match refusalKind why with
    | none => .silent
    | some 0 => .invalidArgument
    | some k => .control (finalCase p x s why) k

/-- Map a server decision to its exact protected response fields. -/
def toReply (server client : Nat) (sent : Stamp) : Answer → Option Reply
  | .silent => none
  | .invalidArgument => some ⟨server,client,sent,1,.invalidArgument,0⟩
  | .control final kind => some ⟨server,client,sent,if final then 2 else 3,.aborted,kind⟩

end UPProtocol.Wires.Rpc
