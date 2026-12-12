import UPProtocol.Basics.UUri
import UPProtocol.Basics.UUID

/-!
# Message validation, response production and the time boundary
`basics/uattributes.adoc` — `req~uattributes-data-model-impl~3`,
`def~umessage-send-validation-set~1`, `dsn~up-attributes-request-priority~2`,
`dsn~up-attributes-response-correlation-id~2`, `dsn~up-attributes-response-ttl~2`.
`basics/umessage.adoc` — `req~umessage-data-model-impl~1`.
`basics/upriority.adoc` — `dsn~upriority-default-class~1`.
`basics/error_model.adoc` — `dsn~service-error-model-success-commstatus~1`.
`basics/operations.adoc` — `def~sdk-operation-vocabulary~1`.
`up-l2/api.adoc` — `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1`.
`up-l2/execution/operation-kinds-and-waits.adoc` — `req~sdk-owned-frame-sdk-wait-refuse-after-deadline~1`.
-/

namespace UPProtocol.Basics

/-- The protobuf uint32 range, including zero. -/
abbrev Scalar32 := Fin (2^32)

/-- Tag 12 is wider on the wire. Reject overflow before constructing the attributes. -/
def encodingId? (wire : Scalar32) : Option Id16 :=
  if h : wire.val < 65536 then some ⟨wire.val, h⟩ else none

/-- A possibly invalid header. Unset fields are visible to the checker, including reqid. -/
structure UAttributes where
  type : UMessageType
  id : Option UUID := none
  source : Option UUri := none
  sink : Option UUri := none
  priority : UPriority := .unspecified
  ttl : Option Scalar32 := none
  permissionLevel : Option Scalar32 := none
  token : Option String := none
  requestId : Option UUID := none
  commstatus : Option UCode := none
  traceparent : Option String := none
  payloadEncodingId : Option Id16 := none
  deriving DecidableEq, Repr

/-- An absent header fails validation. Some [] is a present zero-byte payload. -/
structure UMessage where
  attributes : Option UAttributes
  payload : Option (List UInt8) := none
  deriving DecidableEq, Repr

namespace UAttributes

-- SPEC-GAP [L01-GAP-02]: The implicit-presence priority enum has a zero sentinel
-- but the unset mapping is specified explicitly only for type. Use zero as unset.
/-- Non-RPC scheduling interprets a missing priority as CS1. This supplies no field. -/
def effectivePriority (a : UAttributes) : UPriority :=
  if a.priority = .unspecified then .cs1 else a.priority

/-- At request origination only, default a missing choice before checking eligibility. -/
def originatePriority (supplied : Option UPriority) : UPriority := supplied.getD .cs4

/-- An explicit low request priority cannot turn into a valid priority by defaulting. -/
theorem no_repair (p : UPriority) (low : p.rank < UPriority.cs4.rank) :
    (originatePriority (some p)).isRpcEligible = false := by
  change decide (UPriority.cs4.rank ≤ p.rank) = false
  simp [Nat.not_le.mpr low]

/-- The consumer interprets an omitted response status as success. -/
def effectiveStatus (a : UAttributes) : UCode := a.commstatus.getD .ok

/-- Required source or sink, with all five fields concrete and the required resource role. -/
def endpoint (address : Option UUri) (role : UUri → Prop) [DecidablePred role] : Bool :=
  address.any fun u => u.wellFormed && decide (u.Concrete ∧ role u)

/-- An accepted endpoint is present, well formed, wildcard-free and in its role. -/
theorem endpoint_iff (address : Option UUri) (role : UUri → Prop) [DecidablePred role] :
    endpoint address role = true ↔
      ∃ u, address = some u ∧ u.wellFormed = true ∧ u.Concrete ∧ role u := by
  simp [endpoint, Option.any_eq_true]

/-- Publish can restrict delivery to a named authority, leaving all four numbers wild. -/
def publishSink (address : Option UUri) : Bool :=
  address.all fun u =>
    u.wellFormed && !u.authority_name.isEmpty && u.authority_name != UUri.anyAuthority &&
    decide (u = { UUri.all with authority_name := u.authority_name })

/-- Neither reqid nor commstatus is legal outside a response. -/
def noResponseFields (a : UAttributes) : Bool := a.requestId.isNone && a.commstatus.isNone

/-- Permission level and token are reserved to requests, including explicit 0 and "". -/
def noRequestFields (a : UAttributes) : Bool := a.permissionLevel.isNone && a.token.isNone

/-- Receipt never silently upgrades a priority or manufactures a positive TTL. -/
def rpcReady (a : UAttributes) : Bool :=
  a.priority.isRpcEligible && a.ttl.any (fun t => 0 < t.val)

/-- Message-specific portion of the closed single-message send set. -/
def shape (a : UAttributes) : Bool :=
  match a.type with
  | .unspecified => false
  | .publish =>
    endpoint a.source UUri.topic && publishSink a.sink &&
    a.noResponseFields && a.noRequestFields
  | .notification =>
    endpoint a.source UUri.topic && endpoint a.sink UUri.reply &&
    a.noResponseFields && a.noRequestFields
  | .request =>
    endpoint a.source UUri.reply && endpoint a.sink UUri.method &&
    a.noResponseFields && a.rpcReady
  | .response =>
    endpoint a.source UUri.method && endpoint a.sink UUri.reply &&
    a.noRequestFields && a.requestId.any UUID.isV7

/-- The supplied predicate implements the pinned W3C traceparent grammar on nonempty values. -/
def valid (a : UAttributes) (traceOK : String → Bool) (hasPayload : Bool) : Bool :=
  a.shape && a.id.any UUID.isV7 &&
  a.traceparent.all (fun t => t.isEmpty || traceOK t) &&
  a.payloadEncodingId.isSome == hasPayload

/-- Changing an in-range encoding number cannot change the transport verdict. -/
theorem opaque_encoding (a : UAttributes) (check : String → Bool) (present : Bool) (i j : Id16) :
    ({ a with payloadEncodingId := some i }).valid check present =
    ({ a with payloadEncodingId := some j }).valid check present := by
  cases a
  rfl

/-- Successful validation entails a valid message ID and exact payload presence agreement. -/
theorem common_fields (a : UAttributes) (check : String → Bool) (present : Bool)
    (ok : a.valid check present = true) :
    a.id.any UUID.isV7 = true ∧ a.payloadEncodingId.isSome = present := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.2, ok.2⟩

/-- Outside a response, a successful send check excludes both response-only fields. -/
theorem response_exclusive (a : UAttributes) (check : String → Bool) (present : Bool)
    (other : a.type ≠ .response) (ok : a.valid check present = true) :
    a.requestId = none ∧ a.commstatus = none := by
  cases kind : a.type <;>
    simp [kind, valid, shape, noResponseFields] at other ok <;> grind

/-- A response needs a v7 correlation ID and cannot carry either credential field. -/
theorem response_required (a : UAttributes) (check : String → Bool) (present : Bool)
    (kind : a.type = .response) (ok : a.valid check present = true) :
    a.requestId.any UUID.isV7 = true ∧ a.permissionLevel = none ∧ a.token = none := by
  simp [valid, shape, kind, noRequestFields] at ok
  grind

/-- A valid request carries a real priority at least CS4 and a strictly positive TTL. -/
theorem request_required (a : UAttributes) (check : String → Bool) (present : Bool)
    (kind : a.type = .request) (ok : a.valid check present = true) :
    UPriority.cs4 ≤ a.priority ∧ ∃ t, a.ttl = some t ∧ 0 < t.val := by
  cases ht : a.ttl <;>
    simp [valid, shape, kind, rpcReady, UPriority.isRpcEligible, ht] at ok ⊢
  exact ok.1.1.1.2

/-- Copy checks require the actual request. The response itself uses a fresh ID. -/
def copies (response request : UAttributes) : Bool :=
  decide (response.requestId = request.id ∧ response.source = request.sink ∧
          response.sink = request.source ∧ response.priority = request.priority ∧
          response.ttl = request.ttl ∧ response.id ≠ request.id)

/-- Copying a valid request propagates its priority floor and positive TTL to the response. -/
theorem copied_rpc_ready (r q : UAttributes) (check : String → Bool) (present : Bool)
    (kind : q.type = .request) (ok : q.valid check present = true)
    (copy : r.copies q = true) : r.rpcReady = true := by
  obtain ⟨priority, t, ht, positive⟩ := request_required q check present kind ok
  simp only [copies, decide_eq_true_eq] at copy
  rcases copy with ⟨_, _, _, hp, hd, _⟩
  simp [rpcReady, hp, hd, ht, UPriority.isRpcEligible, priority, positive]

/-- A received response uses its own ID for TTL even when reqid is much older. -/
def timedOut (a : UAttributes) (now : Nat) : Bool :=
  a.id.any fun id => id.expired a.ttl now

/-- Correlation changes alone cannot change the message expiry instant. -/
theorem expiry_independent (a : UAttributes) (id : UUID) (now : Nat) :
    ({ a with requestId := some id }).timedOut now = a.timedOut now := by
  rfl

end UAttributes

/-- Closed transport check on a single message. Authorization is a separate actor's duty. -/
def UMessage.canSend (m : UMessage) (traceOK : String → Bool) : Bool :=
  m.attributes.any fun a => a.valid traceOK m.payload.isSome

/-- The Classic send parameter check only, before transport-specific handling. -/
def UMessage.parameterResult (m : UMessage) (traceOK : String → Bool) : UCode :=
  if m.canSend traceOK then .ok else .invalidArgument

/-- Check a provider against an already known handler outcome and decoded error detail code.
Success requires result bytes, including an explicitly empty result. -/
def UMessage.producedResponse (response request : UMessage) (traceOK : String → Bool)
    (outcome : UCode) (detailCode : Option UCode) : Bool :=
  request.canSend traceOK && response.canSend traceOK &&
  request.attributes.any fun q => response.attributes.any fun r =>
    q.type == .request && r.type == .response && r.copies q &&
    decide (r.commstatus = some outcome) &&
    if outcome = .ok then response.payload.isSome && detailCode.isNone
    else detailCode.all fun code => response.payload.isSome && code == outcome

/-- The responder must explicitly set the handler outcome, even on success. -/
theorem UMessage.provider_sets_status (response request : UMessage) (traceOK : String → Bool)
    (outcome : UCode) (detail : Option UCode)
    (valid : response.producedResponse request traceOK outcome detail = true) :
    ∃ r, response.attributes = some r ∧ r.commstatus = some outcome := by
  simp only [producedResponse, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, r, hr, checks, _⟩ := valid
  exact ⟨r, hr, checks.2⟩

/-- Deadline check for an active invocation with an otherwise eligible completion.
Measure the acceptance event, even if the caller sees it later. -/
def deadlineResult (acceptedAt deadline : MonotonicMs) : UCode :=
  if isWithinDeadline acceptedAt deadline then .ok else .deadlineExceeded

/-- The deadline gate accepts exactly the events up to and including the deadline. -/
theorem deadline_accepts (now deadline : MonotonicMs) :
    deadlineResult now deadline = .ok ↔ now ≤ deadline := by
  simp [deadlineResult, isWithinDeadline]

/-- Strictly late acceptance produces DEADLINE_EXCEEDED. -/
theorem deadline_refuses (now deadline : MonotonicMs) :
    deadlineResult now deadline = .deadlineExceeded ↔ deadline < now := by
  simp [deadlineResult, isWithinDeadline]

/-- Equality is a successful timing decision, independent of late observation. -/
theorem deadline_tie (d : MonotonicMs) : deadlineResult d d = .ok :=
  (deadline_accepts d d).2 (Nat.le_refl d)

section Examples

private def traceFixture (s : String) : Bool :=
  s == "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"

private def event : UUri := ⟨"hvac.example", 0x8000, 1, 1, 0x8001⟩
private def caller : UUri := ⟨"app.example", 0x8002, 1, 1, 0⟩
private def method : UUri := { event with resource_id := 1 }
private def firstId := (V7.mk 1000 0 0).pack
private def nextId := (V7.mk 1490 0 1).pack
private def badId := UUID.mk 0x4000 0x8000000000000000
private def pub : UAttributes := { type := .publish, id := some firstId, source := some event }
private def note : UAttributes := { pub with type := .notification, sink := some caller }
private def req : UAttributes :=
  { type := .request, id := some firstId, source := some caller, sink := some method,
    priority := .cs5, ttl := some 500, permissionLevel := some 0, token := some "" }
private def res : UAttributes :=
  { type := .response, id := some nextId, source := some method, sink := some caller,
    priority := .cs5, ttl := some 500, requestId := some firstId, commstatus := some .ok,
    payloadEncodingId := some 3 }
private def send (a : UAttributes) : Bool := a.valid traceFixture false
private def call : UMessage := ⟨some req, none⟩
private def answer (a : UAttributes) : UMessage := ⟨some a, some []⟩

#guard encodingId? 65535 = some 65535
#guard encodingId? 65536 = none
#guard (UMessage.mk none none).parameterResult traceFixture = .invalidArgument
#guard !send { pub with type := .unspecified }
#guard !send { pub with id := none }
#guard !send { pub with id := some badId }
#guard !send { pub with traceparent := some "broken" }
#guard send { pub with traceparent := some "" }
#guard send { pub with traceparent := some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" }
#guard send pub && pub.effectivePriority == .cs1
#guard send { pub with sink := some { UUri.all with authority_name := "ecu" } }
#guard !send { pub with sink := some UUri.all }
#guard !send { pub with sink := some { UUri.all with authority_name := "" } }
#guard !send { pub with sink := some caller }
#guard !send { pub with source := some { event with ue_instance_id := 0 } }
#guard !send { pub with source := some { event with ue_version_major := 255 } }
#guard !send { pub with source := some method }
#guard !send { pub with token := some "" }
#guard !send { pub with requestId := some firstId }
#guard !(answer pub).canSend traceFixture
#guard (answer { pub with payloadEncodingId := some 65535 }).canSend traceFixture
#guard !send { pub with payloadEncodingId := some 0 }
#guard send note
#guard !send { note with source := none }
#guard !send { note with sink := none }
#guard !send { note with sink := some { caller with ue_type_id := 65535 } }
#guard !send { note with sink := some method }
#guard !send { note with requestId := some firstId }
#guard !send { note with commstatus := some .ok }
#guard !send { note with permissionLevel := some 0 }
#guard send req
#guard send { req with priority := UAttributes.originatePriority none }
#guard !send { req with priority := .unspecified }
#guard !send { req with priority := UAttributes.originatePriority (some .cs3) }
#guard !send { req with ttl := some 0 }
#guard !send { req with ttl := none }
#guard !send { req with requestId := some firstId }
#guard !send { req with commstatus := some .ok }
#guard !send { req with sink := some event }
#guard !send { req with source := some { caller with authority_name := "*" } }
#guard (answer res).producedResponse call traceFixture .ok none
#guard !(answer { res with requestId := none }).canSend traceFixture
#guard !(answer { res with requestId := some badId }).canSend traceFixture
#guard !(answer { res with token := some "" }).canSend traceFixture
#guard !(answer { res with source := some { method with ue_instance_id := 65535 } }).canSend traceFixture
#guard (answer { res with ttl := some 0 }).canSend traceFixture
#guard !(answer { res with ttl := some 0 }).producedResponse call traceFixture .ok none
#guard !(answer { res with priority := .cs3 }).producedResponse call traceFixture .ok none
#guard !(answer { res with requestId := some nextId }).producedResponse call traceFixture .ok none
#guard (answer { res with commstatus := none, priority := .unspecified }).canSend traceFixture
#guard ({ res with commstatus := none }).effectiveStatus = .ok
#guard !(answer { res with commstatus := none }).producedResponse call traceFixture .ok none
#guard (answer { res with commstatus := some .unavailable }).producedResponse call traceFixture
  .unavailable (some .unavailable)
#guard !(answer { res with commstatus := some .unavailable }).producedResponse call traceFixture
  .unavailable (some .internal)
#guard req.timedOut 1501 && !res.timedOut 1501
#guard deadlineResult 1500 1500 = .ok
#guard deadlineResult 1501 1500 = .deadlineExceeded

end Examples
end UPProtocol.Basics
