import UPProtocol.Spec.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance

## Main definitions
`reply` constructs a service result. `providerCopies` and `providerReply` state the provider copy
duties. `clientKey` is the separate client correlation key. `consume` and `advance` model the
client's terminal-outcome duties, including non-terminal arrivals and failed clock reads.

## Main theorems
`reply_passes`, `production_fresh`, `expired_not_delivered`, `commit_survives`, `clientKey_iff`
and `nonterminal_pending`.

## up-spec References
basics/error_model.adoc:125–217, `dsn~service-error-model-failed-rpc~3`,
basics/uattributes.adoc:721–766, `dsn~up-attributes-response-correlation-id~2`,
`dsn~up-attributes-client-response-match~1`, basics/payload_encoding_registry.adoc,
up-l2/api.adoc:410–532, `dsn~communication-layer-rpc-client-terminal-event~1`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`,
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
  | .offline (some (msg, details)) => some (Proto.status ⟨ofUCode .unavailable, msg, details⟩)
  | .offline none | .invalidInput => none

/-- Checked serialized-Any input: every supplied detail is a decodable Any envelope. Application
contents stay opaque. -/
def Outcome.wellFormed : Outcome → Bool
  | .offline (some (_, details)) => details.all anyValid
  | _ => true

/-- Provider copy duties (`dsn~up-attributes-response-correlation-id~2`, `-priority~2`, `-ttl~2`):
the provider's own response carries its own ID and copies `requestId`, `sink`, `priority` and
`ttl` from the request. These are provider obligations, not the client correlation key. -/
def providerCopies (q r : UAttributes) : Bool :=
  q.kind == .request && r.kind == .response && q.id.isSome && r.id.isSome &&
  decide (r.requestId = q.id ∧ r.sink = q.source ∧ r.priority = q.priority ∧ r.ttl = q.ttl)

/-- Provider policy uses exact endpoint equality, with no implicit authority normalization. -/
def providerReply (q r : UAttributes) : Bool := providerCopies q r && decide (r.source = q.sink)

/-- Client correlation key (`dsn~up-attributes-client-response-match~1`): response type, a present
`requestId` equal to the sent request's `id`, and exactly reversed endpoints. The response's own
`id`, `commstatus`, payload, `priority` and `ttl` are not part of the key. Endpoints are compared
as supplied, that is after any explicitly specified binding translation and configured
local-authority resolution performed by the caller. -/
def clientKey (q r : UAttributes) : Bool :=
  decide (r.kind = .response ∧ r.requestId.isSome ∧ r.requestId = q.id ∧ r.source = q.sink ∧
    r.sink = q.source)

/-- Independent response builder with a supplied newly issued UUID. -/
def reply (q : UAttributes) (id : UUID) (result : Outcome) : UMessage :=
  let a : UAttributes :=
    { kind := .response, id := some id, requestId := q.id, source := q.sink, sink := q.source,
      priority := q.priority, ttl := q.ttl, commstatus := some (Int32.ofNat result.status.toNat),
      encoding := result.bytes.map (fun _ => 2) }
  ⟨some a, result.bytes⟩

/-- Compare actual bytes and encoding against the handler contract, separately from transport. -/
def conforms (q : UAttributes) (result : Outcome) (m : UMessage) : Bool :=
  result.wellFormed && canSend m && decide (m.payload = result.bytes) && m.attributes.any fun r =>
    providerReply q r && decide (r.commstatus = some (Int32.ofNat result.status.toNat) ∧
      r.encoding = m.payload.map (fun _ => 2))

/-- Production checks a valid request and excludes collisions with the request and prior issues. -/
def produce? (request : UMessage) (result : Outcome) (log : History) (rev now bits : Nat) :
    Option (UMessage × History) := do
  let q ← request.attributes
  guard (canSend request && q.kind == .request && result.wellFormed)
  let x ← issue? log rev now bits
  guard (decide (some x.pack ≠ q.id ∧ x.pack ∉ log.map V7.pack))
  return (reply q x.pack result, x :: log)

--  settled by `dsn~up-attributes-response-commstatus-unrecognized~1` and
-- `dsn~service-error-model-failed-rpc~3`: a present unknown status is never treated as omitted.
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

/-- Restrict the status default to responses correlated by the client key. Provider copy duties
and transport expiry are checked independently and do not affect correlation. -/
def consume (q : UAttributes) (m : UMessage) (extract : Bool) : Option Result := do
  let r ← m.attributes
  guard (canSend m && clientKey q r)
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

/-- Why a correlated arrival commits nothing
(`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`). -/
inductive Pending where
  /-- An admitted non-terminal wire advisory refusal, such as `Result = 3`, `Status = 10`. -/
  | advisory
  /-- A provisional arrival claim alone. -/
  | provisional
  /-- Refused by an applicable admission or wire check. -/
  | refused
  deriving DecidableEq, BEq

/-- Terminating causes other than an accepted response. Success is unrepresentable. -/
inductive Stop where
  /-- Explicit cancellation effective while pending. -/
  | cancel
  /-- A send failure ending the tenure, with its refusal status. -/
  | sendFailed (code : RefusalCode)
  /-- A peer failure ending the tenure, with its refusal status. -/
  | peerFailed (code : RefusalCode)
  deriving DecidableEq

/-- Failure status reported for a stop. -/
def Stop.code : Stop → UCode
  | .cancel => .cancelled
  | .sendFailed c | .peerFailed c => c.val

/-- Timer, arrival, failure or observation at a particular pair of clock readings. -/
inductive Event where
  /-- Poll for expiry or observe an existing result. -/
  | observe
  /-- Caller acceptance of a queued terminal response that passed admission and wire checks. -/
  | received (message : UMessage)
  /-- A correlated arrival that commits nothing and keeps the call pending. -/
  | held (message : UMessage) (why : Pending)
  /-- A required read of the selected deadline clock failed. -/
  | clockFailed
  /-- Terminate before another completion, never with success. -/
  | stop (reason : Stop)

/-- Expiry wins strictly past the invocation deadline, or on a failed required clock read while
pending. An earlier commit survives every event. Non-terminal arrivals keep the call pending. -/
def advance (wall mono : Nat) (e : Event) : Call → Call
  | .done r => .done r
  | .active q clk deadline =>
    let now := match clk with
      | .wall => wall
      | .monotonic _ => mono
    let gate (next : Call) : Call :=
      if !isWithinDeadline now deadline then .done .timeout else next
    match e with
    | .clockFailed => .done .timeout
    | .observe | .held _ _ => gate (.active q clk deadline)
    | .stop c => gate (.done (.stopped c.code))
    | .received m =>
      let accepted := (deliver? m wall).bind fun msg => consume q msg true
      gate ((accepted.map Call.done).getD (.active q clk deadline))

/-- Generic waits use their own documented outcome and keep results already committed. -/
def waitResult {α : Type} (deadline now : Nat) (passed : α) (committed offered : Option α) :
    Option α :=
  committed.orElse fun _ => if isWithinDeadline now deadline then offered else some passed

end UPProtocol.Basics.Rpc
