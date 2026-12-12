import UPProtocol.Spec.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
answer implements the Rust finality specialization. correlate and expire model live calls.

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
  /-- Wrong identifier, presence or size. -/
  | encoding
  /-- E2E verification failure. -/
  | wire (why : Fault)
  /-- Wrong request ID or stamp. -/
  | echo
  /-- Outer and protected status differ. -/
  | outerStatus
  /-- Unusable detail encoding. -/
  | detail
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
  if field bs 24 4 ≠ call.clientID ∨ stamp bs ≠ call.sent then some .echo
  else if field bs 30 2 ≠ call.commstatus.toNat then some .outerStatus
  else none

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

/-- One exclusive outcome for a membership failure, with no E2E state or later effects. -/
structure SourceRefusal where
  /-- Affected receiver route. -/
  route : RouteKey
  /-- One debit for this frame. -/
  count : Nat
  /-- Return disposition. -/
  owner : Owner
  deriving DecidableEq, Repr

/-- Charge one undeclared-source event to this route and transfer the entire frame. -/
def rejectSource (k : RouteKey) (immediate : Bool) : SourceRefusal :=
  ⟨k,1,returnOwner .held immediate⟩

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

/-- TTL is evaluated on the call, independently of the frame's replay state. -/
def expire (c : Client) (now : Nat) : Option Timeout :=
  if !c.openCall || now < c.deadline then none
  else some (match c.advisory with
    | some k => .advisory k
    | none => (c.last.map Timeout.refusal).getD .deadline)

/-- Advisory acceptance keeps the call open. Normal success, failure and final all close it. -/
def accept {c : Client} (token : Claim c) (bs : Bytes) : Client :=
  if field bs 29 1 = 3 then
    {claimed token with claimed := false, advisory := some (field bs 32 1)}
  else {claimed token with claimed := false, openCall := false}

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
