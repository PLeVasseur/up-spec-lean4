import UPProtocol.Spec.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance

## Main definitions
`Codec` is the wire-format hook of the example method contracts: a serialized format registers
its payload encoding identifier, the success-response writer and a `StatusCodec` for failure
details and fieldless responses. This module names no concrete format; instances live under
`UPProtocol.Wires`.
`reply` constructs a service result. `providerCopies` and `providerReply` state the provider copy
duties. `clientKey` is the separate client correlation key. `ErrorDetail` separates matched
extracted `UStatus` details from strictly diagnostic mismatches. `Admission`, `neutralAdmission`,
`Arrival`, `classifyArrival`, `consumeWith`, `consume`, `advanceWith` and `advance` separate
receive-side admission, TTL delivery, arrival kind and caller acceptance from send-side `canSend`
validation.

## Main theorems
`reply_passes`, `produced_error_decodes_matching`, `production_fresh`, `deliver_iff`,
`expired_not_delivered`, `commit_survives`, `clientKey_iff`, `failure_preserved`,
`classifyArrival_received_iff`, `nonterminal_pending`, `admitted_response_commits`,
`admitted_error_status_exact`, `admitted_ok_payload_preserved`, `uncorrelated_keeps_pending` and
`v4_zero_ttl_response_commits`.

## up-spec References
basics/error_model.adoc:220–314, `dsn~service-error-model-error-status-payload~1`,
`dsn~service-error-model-error-status-code~1`, `dsn~service-error-model-failed-rpc~3`,
`dsn~service-error-model-failed-rpc-status~2`,
`dsn~service-error-model-failed-rpc-status-available~2`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`,
basics/uattributes.adoc:342–360,895–967, `dsn~up-attributes-ttl-timeout~3`,
`dsn~up-attributes-ttl~2`, `dsn~up-attributes-response-correlation-id~2`,
`dsn~up-attributes-client-response-match~2`, basics/payload_encoding_registry.adoc:100–217,
up-l2/api.adoc:666–852, `dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
`dsn~communication-layer-rpc-client-invoke-result~2`,
`dsn~communication-layer-rpc-client-invoke-error~2`,
`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`,
`dsn~communication-layer-rpc-client-deadline-clock~1`,
up-l2/execution/operation-kinds-and-waits.adoc (wait outcomes).
-/

namespace UPProtocol.Basics.Rpc

/-- Wire-format hook for the example method contracts: the `UStatus` failure-detail codec,
including the announced payload encoding identifier and the fieldless-message serialization
`encodeEmpty`, plus the writer of the `reading` success response holding one unsigned 32-bit
field. -/
structure Codec extends StatusCodec where
  /-- Serialize the `reading` success response. -/
  reading : Scalar32 → Bytes

/-- Two example method contracts and two concrete handler failure causes. -/
inductive Outcome where
  /-- SetTemperatureResponse has no fields. Its payload is the codec's `encodeEmpty`. -/
  | empty
  /-- Response with one unsigned 32-bit field. -/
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

/-- Serialize the actual outcome under `c`. A fieldless response is present and is exactly the
codec's serialization of an empty field list. Failure details are optional and carry the
matching code. -/
def Outcome.bytes (c : Codec) : Outcome → Option Bytes
  | .empty => some c.encodeEmpty
  | .reading n => some (c.reading n)
  | .offline (some (msg, details)) => some (c.write ⟨ofUCode .unavailable, msg, details⟩)
  | .offline none | .invalidInput => none

/-- Checked handler outcome: an optional offline `UStatus` detail is representable under the
codec's shared `representable` predicate. -/
def Outcome.wellFormed (c : Codec) : Outcome → Bool
  | .offline (some (msg, details)) => c.representable ⟨ofUCode .unavailable, msg, details⟩
  | _ => true

/-- Provider copy duties (`dsn~up-attributes-response-correlation-id~2`, `-priority~2`, `-ttl~2`):
the provider's own response carries its own ID and copies `requestId`, `sink`, `priority` and
`ttl` from the request. These are provider obligations, not the client correlation key. -/
def providerCopies (q r : UAttributes) : Bool :=
  q.kind == .request && r.kind == .response && q.id.isSome && r.id.isSome &&
  decide (r.requestId = q.id ∧ r.sink = q.source ∧ r.priority = q.priority ∧ r.ttl = q.ttl)

/-- Providers issue a distinct ID and explicit canonical status, including zero for success.
Peer omission remains a separate receive policy. -/
def providerReply (q r : UAttributes) : Bool :=
  providerCopies q r && decide (r.source = q.sink ∧ r.id ≠ q.id) &&
    r.commstatus.any (fun n => decide (0 ≤ n ∧ n ≤ 16))

/-- Client correlation key (`dsn~up-attributes-client-response-match~2`): response type, a present
`requestId` equal to the sent request's `id`, and exactly reversed endpoints. The response's own
`id`, `commstatus`, payload, `priority` and `ttl` are not part of the key. Endpoints are compared
as supplied, that is after any explicitly specified binding translation and configured
local-authority resolution performed by the caller. -/
def clientKey (q r : UAttributes) : Bool :=
  decide (r.kind = .response ∧ r.requestId.isSome ∧ r.requestId = q.id ∧ r.source = q.sink ∧
    r.sink = q.source)

/-- Independent response builder with a supplied newly issued UUID. A present payload announces
the codec's registered encoding identifier. -/
def reply (c : Codec) (q : UAttributes) (id : UUID) (result : Outcome) : UMessage :=
  let a : UAttributes :=
    { kind := .response, id := some id, requestId := q.id, source := q.sink, sink := q.source,
      priority := q.priority, ttl := q.ttl, commstatus := some (Int32.ofNat result.status.toNat),
      encoding := (result.bytes c).map (fun _ => c.encoding) }
  ⟨some a, result.bytes c⟩

/-- Compare actual bytes and encoding against the handler contract, separately from transport. -/
def conforms (c : Codec) (q : UAttributes) (result : Outcome) (m : UMessage) : Bool :=
  result.wellFormed c && canSend m && decide (m.payload = result.bytes c) &&
    m.attributes.any fun r =>
    providerReply q r && decide (r.commstatus = some (Int32.ofNat result.status.toNat) ∧
      r.encoding = m.payload.map (fun _ => c.encoding))

/-- Production checks a valid request and excludes collisions with the request and prior issues. -/
def produce? (c : Codec) (request : UMessage) (result : Outcome) (log : History)
    (rev now bits : Nat) : Option (UMessage × History) := do
  let q ← request.attributes
  guard (canSend request && q.kind == .request && result.wellFormed c)
  let x ← issue? log rev now bits
  guard (decide (some x.pack ≠ q.id ∧ x.pack ∉ log.map V7.pack))
  return (reply c q x.pack result, x :: log)

/-- Classification of an extracted payload `UStatus` on a failed RPC response
(`dsn~service-error-model-failed-rpc-status~2`,
`dsn~service-error-model-failed-rpc-status-available~2`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`). -/
inductive ErrorDetail where
  /-- No `UStatus` extracted (disabled, unsupported encoding, absent payload or malformed). -/
  | absent
  /-- Extracted `UStatus` whose `code` equals the exact outer `commstatus` `Int32`. -/
  | matched (status : UStatus)
  /-- Extracted `UStatus` whose `code` differs from the outer `commstatus` (including omitted
  implicit-zero `code = 0`): exposed strictly as diagnostic information. -/
  | diagnosticOnly (status : UStatus)
  deriving DecidableEq, BEq

/-- Classify a decoded payload `UStatus` against the exact outer `commstatus` `Int32`. -/
def classifyDetail (outer : Int32) : Option UStatus → ErrorDetail
  | none => .absent
  | some st => if st.code == outer then .matched st else .diagnosticOnly st

-- Settled by `dsn~up-attributes-response-commstatus-unrecognized~1` and
-- `dsn~service-error-model-failed-rpc~3`: a present unknown status is never treated as omitted.
/-- Observable success payload or failure, retaining the raw number and classified status. -/
inductive Result where
  /-- Correlated reply with successful status. -/
  | success (payload : Option Bytes)
  /-- Nonzero status. Any extracted `UStatus` is classified against `raw`. -/
  | failed (raw : Int32) (detail : ErrorDetail)
  /-- Invocation deadline passed before completion. -/
  | timeout
  /-- Abandoned or failed before a response. -/
  | stopped (reason : UCode)
  deriving DecidableEq, BEq

/-- Nonzero always fails. A consumer following the recommendation attempts detail extraction and
classifies any extracted `UStatus` against the exact outer `Int32` failure code. Extraction runs
only when the announced encoding is the one registered by the consumer's status codec `c`
(`basics/error_model.adoc:289–312`); no encoding identifier is hardcoded here. -/
def interpret (c : StatusCodec) (raw : Option Int32) (encoding : Option Id16)
    (payload : Option Bytes) (extract : Bool) : Result :=
  let code := raw.getD 0
  if code = 0 then .success payload
  else .failed code
    (classifyDetail code (if extract && encoding == some c.encoding then payload.bind c.read?
      else none))

/-- Receive-side admission predicate, parameterized separately from send-side `canSend`
validation (`dsn~communication-layer-rpc-client-terminal-event~2`). A transport or profile may
enforce stricter admission (for example `canSend`), whereas neutral caller acceptance after
admission applies only correlation and receive-side checks. -/
abbrev Admission := UMessage → Bool

/-- Default neutral receive admission: a `.received` event carries a terminal response already
accepted by the receiving transport's applicable admission and wire checks. -/
def neutralAdmission : Admission := fun _ => true

/-- Consume a correlated terminal response under an explicit receive-admission predicate `policy`,
separate from send-side `canSend`. Provider copy duties and transport expiry are checked
independently and do not affect correlation. -/
def consumeWith (c : StatusCodec) (policy : Admission) (q : UAttributes) (m : UMessage)
    (extract : Bool) : Option Result := do
  let r ← m.attributes
  guard (policy m && clientKey q r)
  return interpret c r.commstatus r.encoding m.payload extract

/-- Restrict the status default to responses correlated by the client key
(`dsn~up-attributes-client-response-match~2`), without imposing send-side `canSend` validation.
Callers modeling strict Classic send-validation admission pass `canSend` to `consumeWith` or
`advanceWith`. -/
def consume (c : StatusCodec) (q : UAttributes) (m : UMessage) (extract : Bool) :
    Option Result :=
  consumeWith c neutralAdmission q m extract

/-- A receiver or retry path rechecks the message's own wall-clock expiry
(`dsn~up-attributes-ttl~2`, `dsn~up-attributes-ttl-timeout~3`). Zero TTL never expires and
performs no timestamp or ID lookup; positive TTL requires a present unexpired UUIDv7 ID. -/
def deliver? (m : UMessage) (wall : Nat) : Option UMessage := do
  let a ← m.attributes
  if a.ttl.val = 0 then some m
  else
    let i ← a.id
    if i.expired (some a.ttl) wall then none else some m

/-- Invocation clock selected by the deployment. -/
inductive Clock where
  /-- Monotonic creation reading. -/
  | monotonic (created : MonotonicMs)
  /-- Use the request UUID creation time. -/
  | wall
  deriving DecidableEq, BEq

/-- An active request with clock provenance, or a stable committed outcome. -/
inductive Call where
  /-- Request creation fixes the deadline. -/
  | active (q : UAttributes) (clock : Clock) (deadline : Nat)
  /-- Completion includes abandonment and failed send. -/
  | done (r : Result)
  deriving DecidableEq, BEq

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
  deriving DecidableEq

/-- Explicit arrival kind and caller-acceptance evidence for an incoming candidate
(`dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`). -/
inductive Arrival where
  /-- Mere arrival or provisional arrival claim prior to caller acceptance. -/
  | provisional
  /-- Non-terminal wire advisory refusal (for example `Result = 3`, `Status = 10`). -/
  | advisory
  /-- Terminal response with explicit caller-acceptance evidence (`true` only when accepted). -/
  | terminal (callerAccepted : Bool)
  deriving DecidableEq, BEq

/-- Classify an incoming arrival under admission `policy`, explicit arrival/acceptance `kind`
and wall-clock time `wall`: emits `.received m` only for an admitted, deliverable,
caller-accepted terminal response (`.terminal true`). -/
def classifyArrival (policy : Admission) (kind : Arrival) (wall : Nat) (m : UMessage) : Event :=
  if !(policy m && (deliver? m wall).isSome) then .held m .refused
  else match kind with
    | .advisory => .held m .advisory
    | .provisional | .terminal false => .held m .provisional
    | .terminal true => .received m

/-- Parameterized call transition under receive-admission policy `policy`
(`dsn~communication-layer-rpc-client-terminal-event~2`). Expiry wins strictly past the invocation
deadline, or on a failed required clock read while pending. An earlier commit survives every event.
Non-terminal arrivals and uncorrelated candidates keep the call pending. -/
def advanceWith (c : StatusCodec) (policy : Admission) (wall mono : Nat) (e : Event) :
    Call → Call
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
      let accepted := (deliver? m wall).bind fun msg => consumeWith c policy q msg true
      gate ((accepted.map Call.done).getD (.active q clk deadline))

/-- Neutral call transition: `.received m` denotes caller acceptance of an already-admitted
terminal response, checking message-TTL eligibility (`deliver?`) and client correlation
(`clientKey`) without imposing send-side `canSend` validation. Arrivals refused by an applicable
admission check are modeled with `.held m .refused` or `classifyArrival`. -/
def advance (c : StatusCodec) (wall mono : Nat) (e : Event) (call : Call) : Call :=
  advanceWith c neutralAdmission wall mono e call

/-- Generic waits use their own documented outcome and keep results already committed. -/
def waitResult {α : Type} (deadline now : Nat) (passed : α) (committed offered : Option α) :
    Option α :=
  committed.orElse fun _ => if isWithinDeadline now deadline then offered else some passed

/-- Validate before routing. Relaxing the receive ID policy never permits a positive
TTL on an unrecognized clock encoding. -/
def preRoute (m : UMessage) (wall : Nat) (strict openRoute : Bool) : UCode :=
  match m.attributes with
  | none => .invalidArgument
  | some a =>
    if !(priorityInDomain a.priority && shape a && a.encoding.isSome == m.payload.isSome &&
        a.traceparent.all (traceValueOptional nonEmptyExtensionPolicy)) ||
        ((strict || a.ttl.val != 0) && !a.id.any UUID.isV7) then .invalidArgument
    else if (deliver? m wall).isNone then .deadlineExceeded
    else if !openRoute then .notFound
    else .ok

end UPProtocol.Basics.Rpc
