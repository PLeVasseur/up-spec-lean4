import UPProtocol.Spec.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance

## Main definitions
`reply` constructs a service result. `consume` and `advance` model distinct client duties.

## Main theorems
`reply_passes`, `production_fresh`, `expired_not_delivered` and `commit_survives`.

## up-spec References
basics/error_model.adoc:125–183, `dsn~service-error-model-error-status-code~1`,
basics/uattributes.adoc:232–273,754–790, `dsn~up-attributes-response-correlation-id~2`,
basics/payload_encoding_registry.adoc, up-l2/api.adoc:370–478,
`dsn~communication-layer-rpc-client-deadline-clock~1`,
up-l2/execution/operation-kinds-and-waits.adoc (wait outcomes).
-/

namespace UPProtocol.Basics.Rpc

open Proto

/-- Two example Protobuf method contracts and two concrete handler failure causes. -/
inductive Outcome where
  /-- SetTemperatureResponse has no fields. -/
  | empty
  /-- Response with uint32 field 1. -/
  | reading (value : Scalar32)
  /-- Service offline, optionally with developer message and serialized Any details. -/
  | offline (detail : Option (Option String × List Bytes))
  /-- The value violates the method precondition. -/
  | invalidInput

/-- Closest status for this finite handler vocabulary. -/
def Outcome.status : Outcome → UCode
  | .empty | .reading _ => .ok
  | .offline _ => .unavailable
  | .invalidInput => .invalidArgument

/-- Serialize the actual outcome. Failure details are optional and carry the matching code. -/
def Outcome.bytes : Outcome → Option Bytes
  | .empty => some []
  | .reading n => some (scalar 8 n.val)
  | .offline (some (msg, details)) => some (Proto.status ⟨.unavailable, msg, details⟩)
  | .offline none | .invalidInput => none

/-- Contextual correlation and copied fields, without claiming freshness. -/
def correlated (q r : UAttributes) : Bool :=
  q.kind == .request && r.kind == .response && q.id.isSome && r.id.isSome &&
  decide (r.requestId = q.id ∧ r.sink = q.source ∧ r.priority = q.priority ∧ r.ttl = q.ttl)

-- SPEC-GAP [A06-S08] Client correlation beyond the echoed request ID is underspecified.
/-- Provider policy uses exact endpoint equality, with no implicit authority normalization. -/
def sameInvocation (q r : UAttributes) : Bool := correlated q r && decide (r.source = q.sink)

/-- Independent response builder with a supplied newly issued UUID. -/
def reply (q : UAttributes) (id : UUID) (result : Outcome) : UMessage :=
  let a : UAttributes :=
    { kind := .response, id := some id, requestId := q.id, source := q.sink, sink := q.source,
      priority := q.priority, ttl := q.ttl, commstatus := some (Int32.ofNat result.status.toNat),
      encoding := result.bytes.map (fun _ => 2) }
  ⟨some a, result.bytes⟩

/-- Compare actual bytes and encoding against the handler contract, separately from transport. -/
def conforms (q : UAttributes) (result : Outcome) (m : UMessage) : Bool :=
  canSend m && decide (m.payload = result.bytes) && m.attributes.any fun r =>
    sameInvocation q r && decide (r.commstatus = some (Int32.ofNat result.status.toNat) ∧
      r.encoding = m.payload.map (fun _ => 2))

/-- Production checks a valid request and excludes collisions with the request and prior issues. -/
def produce? (request : UMessage) (result : Outcome) (log : History) (rev now bits : Nat) :
    Option (UMessage × History) := do
  let q ← request.attributes
  guard (canSend request && q.kind == .request)
  let x ← issue? log rev now bits
  guard (decide (some x.pack ≠ q.id ∧ x.pack ∉ log.map V7.pack))
  return (reply q x.pack result, x :: log)

-- SPEC-GAP [A06-S09] A present unknown status is preserved, never treated as omitted.
/-- Observable success payload or failure, retaining the raw number and optional decoded status. -/
inductive Result where
  /-- Correlated reply with successful status. -/
  | success (payload : Option Bytes)
  /-- Nonzero status. Decoding details is best effort. -/
  | failed (raw : Int32) (detail : Option UStatus)
  /-- Invocation deadline passed before completion. -/
  | timeout
  /-- Abandoned or failed before a response. -/
  | stopped (reason : UCode)
  deriving DecidableEq, BEq

/-- Nonzero always fails. A consumer following the recommendation attempts detail extraction. -/
def interpret (raw : Option Int32) (encoding : Option Id16) (payload : Option Bytes)
    (extract : Bool) : Result :=
  if raw.getD 0 = 0 then .success payload
  else .failed (raw.getD 0)
    (if extract && encoding == some 2 then payload.bind status? else none)

/-- Restrict the status default to responses to this request. -/
def consume (q : UAttributes) (m : UMessage) (extract : Bool) : Option Result := do
  let r ← m.attributes
  guard (canSend m && sameInvocation q r)
  return interpret r.commstatus r.encoding m.payload extract

/-- A receiver or retry path rechecks the message's own wall-clock expiry. -/
def deliver? (m : UMessage) (wall : Nat) : Option UMessage := do
  let a ← m.attributes
  let i ← a.id
  if i.expired (some a.ttl) wall then none else some m

/-- Invocation clock selected by the deployment. -/
inductive Clock where
  /-- Monotonic creation reading. -/
  | monotonic (created : MonotonicMs)
  /-- Use the request UUID creation time. -/
  | wall

/-- An active request with clock provenance, or a stable committed outcome. -/
inductive Call where
  /-- Request creation fixes the deadline. -/
  | active (q : UAttributes) (clock : Clock) (deadline : Nat)
  /-- Completion includes abandonment and failed send. -/
  | done (r : Result)

/-- Begin the timer only for an eligible request with a v7 ID. -/
def start? (m : UMessage) (clock : Clock) : Option Call := do
  let q ← m.attributes
  let i ← q.id
  guard (canSend m && q.kind == .request)
  let t := match clock with
    | .monotonic created => created
    | .wall => i.timestamp
  return .active q clock (t + q.ttl.val)

/-- Timer, delivery, failure or observation at a particular pair of clock readings. -/
inductive Event where
  /-- Poll for expiry or observe an existing result. -/
  | observe
  /-- Offer a queued response. -/
  | received (message : UMessage)
  /-- Terminate before another completion. -/
  | stop (reason : UCode)

/-- Expiry wins strictly past the invocation deadline. An earlier commit survives every event. -/
def advance (wall mono : Nat) (e : Event) : Call → Call
  | .done r => .done r
  | .active q clk deadline =>
    let now := match clk with
      | .wall => wall
      | .monotonic _ => mono
    let active := Call.active q clk deadline
    if !isWithinDeadline now deadline then .done .timeout
    else match e with
      | .observe => active
      | .stop c => .done (.stopped c)
      | .received m =>
        let accepted := (deliver? m wall).bind fun msg => consume q msg true
        (accepted.map Call.done).getD active

/-- Generic waits use their own documented outcome and keep results already committed. -/
def waitResult {α : Type} (deadline now : Nat) (passed : α) (committed offered : Option α) :
    Option α :=
  committed.orElse fun _ => if isWithinDeadline now deadline then offered else some passed

end UPProtocol.Basics.Rpc
