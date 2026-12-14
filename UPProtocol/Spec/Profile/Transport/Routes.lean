import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Transport.Routes

/-!
# Profile route admission, receive minima, QoS composition and typed read events

Owns the Rust-profile route setup refinement, normalized payload/role extent derivation,
directional minimum enforcement, typed single-invocation encoding-mismatch observation, and
explicit multi-route QoS/envelope composition obligations above neutral
`UPProtocol.Spec.Transport.Routes`.

## Scope and composition boundary

Single-route `prepareProfile`, `setupProfile`, `prepareProfileSpec`, and `setupProfileSpec`
cover one route's normalized wire, role, protected-extent shape, directional payload minima
(`sendMinimum`, `receiveMinimum`, numeric `bindingMin`, and `PayloadSpec`) composed with
neutral `prepare`/`setup`. They do **not** alone discharge multi-route QoS conflict rules,
per-route QoS timing/history/priority/deadline constraints, the iceoryx2 finite setup
envelope (`H` owner rows, `S` endpoint records, `S * H` atomic request flags, split `H`
return contexts and `M` manager contexts, 64-bit checked arithmetic, bounded stacks/control
records), or external runtime/platform provisioning. Any conformance claim across a
transport requires `IntegratedSetupHandle` produced by `admitIntegratedSetup`, which
demands evidence for every one of those obligations.

## Main definitions

`ProfileSetting`, `ProfileDiagnosis`, `Reliability`, `ProfileOverflow`, `RouteRole`,
`RouteQos`, `QosDefaults`, `EffectiveQos`, `resolveQos`, `BindingQosCapability`,
`protectedHeaderBytes`, `roundUp`, `routeMatchesRole`, `ProtectedResponseBranch`,
`classifyProtectedResponse`, `NormalizedPayload`, `normalizePayload`, `failedMinimum`,
`minimumSupported`, `failedSpecMinimum`, `effectiveRoute`, `effectiveRouteForSpec`,
`prepareProfile`, `setupProfile`, `prepareProfileSpec`, `setupProfileSpec`,
`ProfileHandle`, `admitProfileRoute`, `admitProfileSpec`, `EncoderRespectsMin`,
`encodeProfile`, `ReadEvent`, `ObservedRead`, `readFrameObservedM`, `readFrameObserved`,
`readFrameProfile`, `RouteDeclaration`, `bankArithmeticOk`, `SetupEnvelope`,
`zeroHManagerEnvelope`, `ExternalSetupEvidence`, `checkRouteQos`,
`checkDeclarationConflicts`, `checkSetupEnvelope`, `checkSingleDeclaration`,
`setupTransportProfile`, `IntegratedSetupHandle`, `admitIntegratedSetup`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Routes` for proofs of `receive_min_zero_enforced`,
`send_only_pa4_preserved`, `unstated_serialized_min_is_zero`,
`bidirectional_checks_sender_min`, `encodeProfile_enforces_sender_min`,
`zero_native_requires_zero_length`, `admitted_profile_has_valid_message`,
`readFrameObserved_read_eq_readFrame`, `readFrameObservedM_count_matches`,
`pp1_variants_single_decoder_call`, `mismatch_distinct_from_absence`,
`completion_unique_per_ticket`, `shared_slot_two_completions_one_reclaim`,
`integrated_qos_sound`, `admitted_envelope_fits`, and multi-route QoS/envelope refusal
theorems.

## up-spec References

* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
  * `req~ssr-route-admitted~1`
  * `req~ssr-route-refused-named~1`
* `safety/requirements/up-rust/up-l1/payload-paths/payload-writes-and-reads.adoc`
  * `req~ssr-payload-route-form~2`
* `safety/requirements/up-rust/up-l1/wires/e2e-native-profile-v1.adoc`
  * `req~ssr-e2e-native-receive-admitted-extents-topic-request~3`
  * `req~ssr-e2e-native-receive-admitted-extents-response~3`
  * `req~ssr-e2e-native-route-alignment-a~1`
  * `req~ssr-e2e-native-route-max-extent-e~1`
* `safety/requirements/up-rust/up-l1/bindings/interface/binding-scope-and-qos.adoc`
  * `req~ssr-binding-setting-refused-in-preparation~1`
* `safety/requirements/up-rust/up-l1/payload-paths/encoding-comparison.adoc`
* `safety/requirements/up-rust/up-l1/payload-paths/payload-presence.adoc`
  * `req~ssr-encoding-empty-input-given~4`
* `safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc`
  * `req~ssr-qos-history-declared~2`
  * `req~ssr-qos-no-silent-weakening~1`
* `safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc`
  * `req~ssr-qos-invalid-short-deadline~1`
  * `req~ssr-qos-invalid-pull-no-arrivals~1`
  * `req~ssr-qos-invalid-below-arrival-latency~1`
  * `req~ssr-qos-invalid-zero-wait-timeout~1`
  * `req~ssr-qos-invalid-rpc-history~1`
  * `req~ssr-qos-consistent-declarations~2`
  * `req~ssr-qos-consistent-overflow~2`
  * `req~ssr-qos-consistent-history~2`
  * `req~ssr-qos-consistent-history-names-route~1`
  * `req~ssr-qos-consistent-history-names-setting~1`
  * `req~ssr-qos-endpoint-deadline-checked~1`
  * `req~ssr-qos-endpoint-priority-checked~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
  * `req~ssr-binding-iceoryx2-endpoint-records-reserved~2`
  * `req~ssr-binding-iceoryx2-request-flags-reserved~2`
  * `req~ssr-binding-iceoryx2-exec-contexts-reserved~2`
  * `req~ssr-binding-iceoryx2-context-stacks-reserved~1`
  * `req~ssr-binding-iceoryx2-control-records-reserved~1`
  * `req~ssr-binding-iceoryx2-checked-arithmetic~1`
  * `req~ssr-binding-iceoryx2-checked-products~1`
  * `req~ssr-binding-iceoryx2-checked-indices~1`
  * `req~ssr-binding-iceoryx2-checked-state-encoding~2`
  * `req~ssr-binding-iceoryx2-setup-overflow-refused~1`
  * `req~ssr-binding-iceoryx2-zero-budget-setup~2`
  * `req~ssr-binding-iceoryx2-zero-budget-no-request-flags~2`
-/

namespace UPProtocol.Profile.Transport.Routes

open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata

/-- Profile-level diagnostic naming a neutral setting, an incapable directional minimum,
a payload/role conflict, a QoS conflict/invalidity, a setup-envelope shortfall or
arithmetic overflow, or an undischarged external composition obligation. -/
inductive ProfileSetting where
  /-- Delegated neutral transport setting failure. -/
  | core (setting : Setting)
  /-- Binding or route cannot satisfy the derived minimum payload length for this wire and
  direction (or protected native `H`/`E` floor). -/
  | receiveMinimum (requiredMinimum : Nat)
  /-- Conflicting or incompatible payload wire, sender minimum, role, or protected extent
  declaration (`req~ssr-payload-route-form~2`, `req~ssr-route-refused-named~1`). -/
  | payloadConflict (detail : String)
  /-- QoS deadline below the 1,024 ns floor (`req~ssr-qos-invalid-short-deadline~1`). -/
  | shortDeadline (deadlineNs : Nat)
  /-- Deadline declared on a pull route whose binding cannot report arrivals
  (`req~ssr-qos-invalid-pull-no-arrivals~1`). -/
  | pullNoArrivals
  /-- Deadline shorter than the binding's declared arrival latency
  (`req~ssr-qos-invalid-below-arrival-latency~1`). -/
  | deadlineBelowLatency (deadlineNs latencyNs : Nat)
  /-- Endpoint declared a deadline on a binding that does not support deadlines
  (`req~ssr-qos-endpoint-deadline-checked~1`). -/
  | deadlineUnsupported
  /-- Endpoint requires priority on a binding that does not support priority
  (`req~ssr-qos-endpoint-priority-checked~1`). -/
  | priorityUnsupported
  /-- Wait overflow policy declared (explicitly or by default) with a zero timeout
  (`req~ssr-qos-invalid-zero-wait-timeout~1`). -/
  | zeroWaitTimeout
  /-- History declared on an RPC route (`req~ssr-qos-invalid-rpc-history~1`). -/
  | rpcHistory
  /-- Two declarations of the same route on one transport disagree on effective reliability
  (`req~ssr-qos-consistent-declarations~2`). -/
  | reliabilityConflict
  /-- Two declarations of the same route on one transport disagree on effective overflow
  policy or wait timeout (`req~ssr-qos-consistent-overflow~2`). -/
  | overflowConflict
  /-- Two declarations of the same non-RPC route on one transport disagree on effective
  history (`req~ssr-qos-consistent-history~2`). -/
  | historyConflict
  /-- Selected realization finite setup envelope shortfall (`setup-envelope.adoc`). -/
  | setupEnvelope (missing : String)
  /-- Selected realization 64-bit setup-envelope arithmetic overflow, named separately from
  a capacity shortfall (`req~ssr-binding-iceoryx2-setup-overflow-refused~1`). -/
  | setupEnvelopeOverflow (detail : String)
  /-- External runtime/platform composition obligation not discharged. -/
  | externalObligation (missing : String)
  deriving DecidableEq

/-- Profile-level setup diagnosis naming route, status code and failed setting. -/
structure ProfileDiagnosis where
  /-- Refused route identity (`0` for transport-wide envelope/external obligations). -/
  route : Nat
  /-- Refusal status code. -/
  code : UCode
  /-- Failed setting, carrying required minimum bytes or conflict cause when applicable. -/
  setting : ProfileSetting
  deriving DecidableEq

/-- Reliability QoS setting for transport route declarations. -/
inductive Reliability where
  /-- Best-effort delivery. -/
  | bestEffort
  /-- Reliable delivery. -/
  | reliable
  deriving DecidableEq, Repr

/-- Profile overflow QoS setting including nonzero timeout duration for bounded wait. -/
inductive ProfileOverflow where
  /-- Evict oldest queued sample on overflow. -/
  | dropOldest
  /-- Refuse newest sample on overflow. -/
  | dropNewest
  /-- Bounded wait policy carrying explicit timeout in nanoseconds. -/
  | boundedWait (timeoutNs : Nat)
  deriving DecidableEq, Repr

/-- Map a profile overflow policy to its neutral core `Overflow` counterpart without
dropping the profile timeout from `EffectiveQos`. -/
def ProfileOverflow.toCore : ProfileOverflow → Overflow
  | .dropNewest => .refuse
  | .dropOldest => .evict
  | .boundedWait _ => .wait

/-- Traffic role distinguishing RPC routes (48-byte E2E method header; history disallowed)
from topic/notification routes (32-byte E2E data header). -/
inductive RouteRole where
  /-- Publish/subscribe topic route. -/
  | topic
  /-- Notification route. -/
  | notification
  /-- RPC request route (history forbidden). -/
  | rpcRequest
  /-- RPC response route (history forbidden). -/
  | rpcResponse
  deriving DecidableEq, Repr

/-- Whether a `RouteRole` is an RPC route. -/
def RouteRole.isRpc : RouteRole → Bool
  | .rpcRequest | .rpcResponse => true
  | .topic | .notification => false

/-- Per-route QoS declaration; omitted settings resolve to documented `QosDefaults` before
validation, core preparation, and order-independent multi-declaration comparison. -/
structure RouteQos where
  /-- Optional declared reliability (omitted resolves to `QosDefaults.reliability`). -/
  reliability : Option Reliability := none
  /-- Optional declared overflow policy (omitted resolves to `QosDefaults.overflow`). -/
  overflow : Option ProfileOverflow := none
  /-- Optional deadline in nanoseconds (minimum 1,024 ns; ≥ binding arrival latency). -/
  deadlineNs : Option Nat := none
  /-- Optional history depth (disallowed on RPC routes; non-RPC omitted resolves to
  `QosDefaults.history`). -/
  history : Option Nat := none
  /-- Optional per-endpoint required-priority flag (omitted resolves to
  `QosDefaults.priorityRequired`). -/
  priorityRequired : Option Bool := none
  /-- Traffic role of the route. -/
  role : RouteRole := .topic
  deriving DecidableEq, Repr

/-- Documented element defaults for resolving omitted per-route and per-endpoint QoS. -/
structure QosDefaults where
  /-- Default reliability when omitted. -/
  reliability : Reliability := .bestEffort
  /-- Default overflow policy when omitted. -/
  overflow : ProfileOverflow := .dropNewest
  /-- Default non-RPC history depth when omitted (`req~ssr-qos-history-declared~2`). -/
  history : Nat := 1
  /-- Default per-endpoint required-priority setting when omitted. -/
  priorityRequired : Bool := false
  deriving DecidableEq, Repr

/-- Effective QoS resolved once from a `RouteQos` declaration and documented `QosDefaults`
before validation, binding preparation, and conflict comparison. RPC routes always carry
`history = none`. -/
structure EffectiveQos where
  /-- Resolved reliability. -/
  reliability : Reliability
  /-- Resolved overflow policy (retaining bounded-wait timeout duration). -/
  overflow : ProfileOverflow
  /-- Declared deadline in nanoseconds, if any (absent deadline is never replaced). -/
  deadlineNs : Option Nat
  /-- Resolved non-RPC history depth, or `none` for RPC routes. -/
  history : Option Nat
  /-- Resolved per-endpoint required-priority flag. -/
  priorityRequired : Bool
  /-- Traffic role of the route. -/
  role : RouteRole
  deriving DecidableEq, Repr

/-- Resolve omitted QoS settings using documented `defaults`. For RPC routes, supplies
`none` for history (explicit RPC history is separately refused by `checkRouteQos`). -/
def resolveQos (q : RouteQos) (defaults : QosDefaults := {}) : EffectiveQos :=
  { reliability := q.reliability.getD defaults.reliability
    overflow := q.overflow.getD defaults.overflow
    deadlineNs := q.deadlineNs
    history := if q.role.isRpc then none else some (q.history.getD defaults.history)
    priorityRequired := q.priorityRequired.getD defaults.priorityRequired
    role := q.role }

/-- Binding-level QoS timing, arrival-reporting, deadline, and priority capabilities checked
independently per endpoint declaration at setup. -/
structure BindingQosCapability where
  /-- Whether the binding can report arrivals on pull routes. -/
  canReportArrivals : Bool := true
  /-- Declared arrival latency in nanoseconds. -/
  arrivalLatencyNs : Nat := 0
  /-- Whether the binding supports endpoint deadlines
  (`req~ssr-qos-endpoint-deadline-checked~1`). -/
  supportsDeadline : Bool := true
  /-- Whether the binding supports required endpoint priority
  (`req~ssr-qos-endpoint-priority-checked~1`). -/
  supportsPriority : Bool := true
  deriving DecidableEq, Repr

/-- Fixed E2E protected header byte length `H` derived from route role (`32` for topic or
notification, `48` for RPC request or response). -/
def protectedHeaderBytes : RouteRole → Nat
  | .topic | .notification => 32
  | .rpcRequest | .rpcResponse => 48

/-- Round `n` up to a multiple of positive alignment `align`. -/
def roundUp (n align : Nat) : Nat :=
  if align == 0 then n else ((n + align - 1) / align) * align

/-- Check that a route's source/sink URI shape is compatible with its declared `RouteRole`,
matching the protocol message-shape rules (`Message.shape`). -/
def routeMatchesRole (role : RouteRole) (r : Route) : Bool :=
  let topicSrc := r.source.concrete && r.source.resource ≥ 32768
  let replySink := r.sink.any fun u => u.concrete && u.resource == 0
  match role with
  | .topic =>
    topicSrc && r.sink.all fun u =>
      u.valid && !u.authority.isEmpty && u.authority != "*" && u == authorityOnly u.authority
  | .notification => topicSrc && replySink
  | .rpcRequest =>
    r.source.concrete && r.source.resource == 0 &&
      r.sink.any fun u => u.concrete && u.resource > 0 && u.resource ≤ 32767
  | .rpcResponse =>
    r.source.concrete && r.source.resource > 0 && r.source.resource ≤ 32767 && replySink

/-- Branch classification of a received protected native response outer extent. When `H = E`
(zero-sized inner native type `N = 0`), byte length alone cannot distinguish a value
response from a header-only answer and the E2E header selector is required. -/
inductive ProtectedResponseBranch where
  /-- Header-only Control or Failed answer (extent `H`). -/
  | headerOnlyAnswer
  /-- Value response carrying the protected inner type (extent `E`). -/
  | value
  /-- Outer extent equals both `H` and `E` and no header selector was provided. -/
  | needsHeaderSelector
  /-- Outer extent outside `{H, E}` (refused as invalid native shape). -/
  | invalidExtent
  deriving DecidableEq, Repr

/-- Classify a protected native response outer extent `len` against `(headerH, extentE)`
with optional E2E header selector `headerIndicatesValue`. -/
def classifyProtectedResponse (headerH extentE len : Nat)
    (headerIndicatesValue : Option Bool := none) : ProtectedResponseBranch :=
  if len != headerH && len != extentE then .invalidExtent
  else if headerH == extentE then
    match headerIndicatesValue with
    | some true => .value
    | some false => .headerOnlyAnswer
    | none => .needsHeaderSelector
  else if len == headerH then .headerOnlyAnswer
  else .value

/-- Construct the derived protected native topic/request `PayloadSpec` (`E = roundUp(H,A)+N`)
for a given role, alignment `A`, and inner size `N`. -/
def protectedNativeTopicSpec (role : RouteRole) (align innerSize : Nat) : PayloadSpec :=
  .protectedNativeTopic (roundUp (protectedHeaderBytes role) align + innerSize)

/-- Construct the derived protected native RPC response `PayloadSpec`
(`H = 48`, `E = roundUp(48, A) + N`) for alignment `A` and inner size `N`. -/
def protectedNativeResponseSpec (align innerSize : Nat) : PayloadSpec :=
  .protectedNativeResponse (protectedHeaderBytes .rpcResponse)
    (roundUp (protectedHeaderBytes .rpcResponse) align + innerSize)

/-- Check both used directions (`receive` and `send`) separately against `r.maxBytes`,
`c.maxBytes`, and the binding's numeric minimum payload `effectiveBindingMin c bindingMin`.
Returns the first offending directional minimum, or `none` when every used direction fits. -/
def failedMinimum (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) : Option Nat :=
  let bMin := effectiveBindingMin c bindingMin
  let rMin := receiveMinimum r.wire
  let sMin := sendMinimum r.wire senderMin
  if dir.hasReceiver && (rMin > r.maxBytes || rMin > c.maxBytes || bMin > rMin) then
    some rMin
  else if dir.hasSender && (sMin > r.maxBytes || sMin > c.maxBytes || bMin > sMin) then
    some sMin
  else
    none

/-- Whether the route and capability support the derived minimum payload length in every
direction the route uses (`receive`, `send`, or both for `bidirectional`), honoring
explicit numeric `senderMin` (defaulting to `0` when unstated) and numeric `bindingMin`. -/
def minimumSupported (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) : Bool :=
  (failedMinimum dir r c senderMin bindingMin).isNone

/-- Directional minimum and bound check for an explicit `PayloadSpec`, supporting protected
native topic/request (`E`) and response (`H..E`, PA5) extents as well as serialized and
unprotected native wires. -/
def failedSpecMinimum (dir : Direction) (r : Route) (c : Capability) (spec : PayloadSpec)
    (bindingMin : Option Nat := none) : Option Nat :=
  let bMin := effectiveBindingMin c bindingMin
  let rMin := spec.receiveMin
  let sMin := spec.sendMin
  let reqBound := spec.requiredBound
  if !spec.wellFormed then
    some sMin
  else if reqBound > r.maxBytes || reqBound > c.maxBytes then
    some reqBound
  else if dir.hasReceiver && (rMin > r.maxBytes || rMin > c.maxBytes || bMin > rMin) then
    some rMin
  else if dir.hasSender && (sMin > r.maxBytes || sMin > c.maxBytes || bMin > sMin) then
    some sMin
  else
    none

/-- Effective route derived from direction, declared route, and optional serialized sender
minimum. Serialized receivers, send-only serialized routes with unstated or zero minimum,
and zero-sized native routes enable `zeroLength = true` so the required 0-byte present
value is admitted; only send-only serialized routes with a positive declared `senderMin`
disable `zeroLength`. -/
def effectiveRoute (dir : Direction) (r : Route) (senderMin : Option Nat := none) : Route :=
  match r.wire with
  | .serialized =>
    if dir.hasReceiver then { r with zeroLength := true, extents := none }
    else match senderMin with
      | some (_ + 1) => { r with zeroLength := false, extents := none }
      | none | some 0 => { r with zeroLength := true, extents := none }
  | .native _ size _ =>
    if size == 0 then { r with zeroLength := true, extents := none }
    else { r with extents := none }

/-- Effective route for a `PayloadSpec`, binding the derived neutral `Extents` shape to the
operational route (`.single E` for protected topic/request, `.dual H E` for protected
response, and `effectiveRoute` for unprotected wires while retaining any supplied
`senderMin`). -/
def effectiveRouteForSpec (dir : Direction) (r : Route) (spec : PayloadSpec)
    (senderMin : Option Nat := none) : Route :=
  match spec with
  | .wire _ sm => effectiveRoute dir r (senderMin.orElse fun _ => sm)
  | .protectedNativeTopic extentE =>
    { r with zeroLength := extentE == 0, extents := some (.single extentE) }
  | .protectedNativeResponse headerH extentE =>
    { r with zeroLength := headerH == 0, extents := some (.dual headerH extentE) }

/-- Result of normalizing a route's wire, direction, sender minimum, role, and optional
`PayloadSpec` into one consistent route and extent descriptor before preparation and setup. -/
structure NormalizedPayload where
  /-- Operational route carrying normalized `zeroLength` and neutral `extents`. -/
  route : Route
  /-- Canonical payload descriptor matching `route`. -/
  spec : PayloadSpec
  /-- Reconciled serialized sender minimum (never erased by omission in `payloadSpec`). -/
  senderMin : Option Nat
  deriving DecidableEq

/-- Reconcile a separately supplied `senderMin` with an optional minimum inside
`PayloadSpec.wire`, retaining a supplied minimum on omission and rejecting conflicting
values. -/
private def mergeSenderMin (num : Nat) (a b : Option Nat) :
    Except ProfileDiagnosis (Option Nat) :=
  match a, b with
  | some x, some y =>
    if x == y then .ok (some x)
    else .error ⟨num, .invalidArgument, .payloadConflict "sender_min_conflict"⟩
  | some x, none => .ok (some x)
  | none, some y => .ok (some y)
  | none, none => .ok none

/-- Normalize wire, direction, sender minimum, role, and optional `PayloadSpec` before
both binding preparation and element setup:
* rejects incompatible source/sink URIs for the declared `RouteRole`;
* rejects conflicting wire declarations and conflicting sender minima;
* retains a separately supplied `senderMin` when `PayloadSpec.wire` omits it;
* permits protected native extents only on compatible native routes with matching role,
  derived `H`, `E = roundUp(H, A) + N`, alignment `A`, and route bound `E`, and binds
  the resulting neutral `Extents` directly onto the effective route. -/
def normalizePayload (dir : Direction) (r : Route) (senderMin : Option Nat := none)
    (payloadSpec : Option PayloadSpec := none) (role : Option RouteRole := none) :
    Except ProfileDiagnosis NormalizedPayload := do
  if let some rl := role then
    if !routeMatchesRole rl r then
      throw ⟨r.number, .invalidArgument, .payloadConflict "role_uri_mismatch"⟩
  match payloadSpec with
  | none =>
    match r.wire with
    | .serialized =>
      match r.extents with
      | none | some .bounded =>
        return ⟨effectiveRoute dir r senderMin, .wire .serialized senderMin, senderMin⟩
      | some _ =>
        throw ⟨r.number, .invalidArgument, .payloadConflict "serialized_extents"⟩
    | .native _ size _ =>
      if !r.extents.all (· == .single size) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "native_extents_mismatch"⟩
      if !senderMin.all (· == size) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "native_sender_min"⟩
      return ⟨effectiveRoute dir r senderMin, .wire r.wire senderMin, senderMin⟩
  | some (.wire w sm) =>
    if w != r.wire then
      throw ⟨r.number, .invalidArgument, .payloadConflict "wire_mismatch"⟩
    let merged ← mergeSenderMin r.number senderMin sm
    match r.wire with
    | .serialized =>
      match r.extents with
      | none | some .bounded =>
        return ⟨effectiveRoute dir r merged, .wire .serialized merged, merged⟩
      | some _ =>
        throw ⟨r.number, .invalidArgument, .payloadConflict "serialized_extents"⟩
    | .native _ size _ =>
      if !r.extents.all (· == .single size) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "native_extents_mismatch"⟩
      if !merged.all (· == size) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "native_sender_min"⟩
      return ⟨effectiveRoute dir r merged, .wire r.wire merged, merged⟩
  | some (.protectedNativeTopic extentE) =>
    match r.wire with
    | .serialized =>
      throw ⟨r.number, .invalidArgument, .payloadConflict "protected_requires_native"⟩
    | .native _ size align =>
      let some rl := role
        | throw ⟨r.number, .invalidArgument, .payloadConflict "protected_role_required"⟩
      if rl == .rpcResponse then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_topic_role"⟩
      let h := protectedHeaderBytes rl
      let e := roundUp h align + size
      if !alignmentOk align || r.alignment != align || extentE != e || r.maxBytes != e then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_topic_extent"⟩
      if !senderMin.all (· == e) || !r.extents.all (· == .single e) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_topic_conflict"⟩
      let eff := effectiveRouteForSpec dir r (.protectedNativeTopic e) senderMin
      return ⟨eff, .protectedNativeTopic e, none⟩
  | some (.protectedNativeResponse headerH extentE) =>
    match r.wire with
    | .serialized =>
      throw ⟨r.number, .invalidArgument, .payloadConflict "protected_requires_native"⟩
    | .native _ size align =>
      let some rl := role
        | throw ⟨r.number, .invalidArgument, .payloadConflict "protected_role_required"⟩
      if rl != .rpcResponse then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_response_role"⟩
      let h := protectedHeaderBytes .rpcResponse
      let e := roundUp h align + size
      if !alignmentOk align || r.alignment != align || headerH != h ||
          extentE != e || r.maxBytes != e then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_response_extent"⟩
      if !senderMin.all (· == h) || !r.extents.all (· == .dual h e) then
        throw ⟨r.number, .invalidArgument, .payloadConflict "protected_response_conflict"⟩
      let eff := effectiveRouteForSpec dir r (.protectedNativeResponse h e) senderMin
      return ⟨eff, .protectedNativeResponse h e, none⟩

/-- Profile preparation checks normalized payload consistency and the derived directional
minimum in every used direction first, refusing an incapable binding with route and
offending minimum named. -/
def prepareProfile (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) :
    Option ProfileDiagnosis :=
  match normalizePayload dir r senderMin none none with
  | .error diag => some diag
  | .ok norm =>
    match failedSpecMinimum dir norm.route c norm.spec bindingMin with
    | some reqMin => some ⟨r.number, .invalidArgument, .receiveMinimum reqMin⟩
    | none =>
      (prepare norm.route c).map fun d =>
        ⟨d.route, d.code, .core d.setting⟩

/-- Profile element setup composes normalized payload and directional minimum checks with
neutral setup on the effective route. Single-route setup covers directional payload minima
and neutral checks only; transport-wide QoS and envelope compliance requires
`setupTransportProfile`. -/
def setupProfile (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) :
    Option ProfileDiagnosis :=
  match normalizePayload dir r senderMin none none with
  | .error diag => some diag
  | .ok norm =>
    match failedSpecMinimum dir norm.route c norm.spec bindingMin with
    | some reqMin => some ⟨r.number, .invalidArgument, .receiveMinimum reqMin⟩
    | none =>
      (setup norm.route c).map fun d =>
        ⟨d.route, d.code, .core d.setting⟩

/-- Profile preparation for an explicit `PayloadSpec` and `RouteRole` (including PA5
protected native response `H`/`E` extents and numeric `bindingMin`), normalizing wire,
role, sender minimum, and extent derivation before binding preparation. -/
def prepareProfileSpec (role : RouteRole) (dir : Direction) (r : Route) (c : Capability)
    (spec : PayloadSpec) (senderMin : Option Nat := none)
    (bindingMin : Option Nat := none) : Option ProfileDiagnosis :=
  match normalizePayload dir r senderMin (some spec) (some role) with
  | .error diag => some diag
  | .ok norm =>
    match failedSpecMinimum dir norm.route c norm.spec bindingMin with
    | some reqMin => some ⟨r.number, .invalidArgument, .receiveMinimum reqMin⟩
    | none =>
      (prepare norm.route c).map fun d =>
        ⟨d.route, d.code, .core d.setting⟩

/-- Profile setup for an explicit `PayloadSpec` and `RouteRole` (including PA5 protected
native response `H`/`E` extents and numeric `bindingMin`), binding the normalized neutral
`Extents` into neutral `setup`. -/
def setupProfileSpec (role : RouteRole) (dir : Direction) (r : Route) (c : Capability)
    (spec : PayloadSpec) (senderMin : Option Nat := none)
    (bindingMin : Option Nat := none) : Option ProfileDiagnosis :=
  match normalizePayload dir r senderMin (some spec) (some role) with
  | .error diag => some diag
  | .ok norm =>
    match failedSpecMinimum dir norm.route c norm.spec bindingMin with
    | some reqMin => some ⟨r.number, .invalidArgument, .receiveMinimum reqMin⟩
    | none =>
      (setup norm.route c).map fun d =>
        ⟨d.route, d.code, .core d.setting⟩

/-- Admitted profile route handle tying its underlying neutral handle directly to the
effective route derived from `direction`, `declared`, optional `payloadSpec`/`role`, and
`senderMin`, and recording any numeric `bindingMin` floor verified at setup. -/
structure ProfileHandle where
  /-- Direction fixed at setup. -/
  direction : Direction
  /-- Original route declaration. -/
  declared : Route
  /-- Optional reconciled numeric serialized sender minimum declared at setup. -/
  senderMin : Option Nat := none
  /-- Optional numeric binding minimum floor verified at setup. -/
  bindingMin : Option Nat := none
  /-- Optional normalized payload descriptor (including protected native `H`/`E`). -/
  payloadSpec : Option PayloadSpec := none
  /-- Optional validated traffic role fixed at setup. -/
  role : Option RouteRole := none
  /-- Underlying admitted neutral handle on the normalized effective route. -/
  core : Handle
  /-- Dependent evidence tying `core.route` to the derived effective route and extents. -/
  routeEq : core.route = match payloadSpec with
    | some spec => effectiveRouteForSpec direction declared spec senderMin
    | none => effectiveRoute direction declared senderMin
  /-- Profile setup evidence. -/
  admitted : match payloadSpec, role with
    | some spec, some rl =>
      setupProfileSpec rl direction declared core.capability spec senderMin bindingMin = none
    | none, none =>
      setupProfile direction declared core.capability senderMin bindingMin = none
    | _, _ => False

/-- Admit a plain (unprotected) profile route only when normalized payload checks,
directional minima, and neutral setup all pass. -/
def admitProfileRoute (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) :
    Option ProfileHandle :=
  if h : setupProfile dir r c senderMin bindingMin = none then
    match admitRoute (effectiveRoute dir r senderMin) c with
    | some handle =>
      if hEq : handle.route = effectiveRoute dir r senderMin ∧ handle.capability = c then
        some ⟨dir, r, senderMin, bindingMin, none, none, handle, hEq.1, hEq.2 ▸ h⟩
      else none
    | none => none
  else none

/-- Admit a role-checked profile route with an explicit `PayloadSpec` (including protected
native topic/request `E` and response `(H, E)` routes), binding the normalized neutral
`Extents` shape to the resulting operational handle. -/
def admitProfileSpec (role : RouteRole) (dir : Direction) (r : Route) (c : Capability)
    (spec : PayloadSpec) (senderMin : Option Nat := none)
    (bindingMin : Option Nat := none) : Option ProfileHandle :=
  if h : setupProfileSpec role dir r c spec senderMin bindingMin = none then
    let eff := effectiveRouteForSpec dir r spec senderMin
    match admitRoute eff c with
    | some handle =>
      if hEq : handle.route = eff ∧ handle.capability = c then
        some ⟨dir, r, senderMin, bindingMin, some spec, some role, handle, hEq.1, hEq.2 ▸ h⟩
      else none
    | none => none
  else none

/-- Derived send-direction payload floor carried by an admitted `ProfileHandle`, shared
with `Metadata.routeMinimum` across plain and protected routes. -/
def ProfileHandle.sendFloor (ph : ProfileHandle) : Nat :=
  routeMinimum ph.core.route .sendOnly ph.senderMin

/-- Profile send-side message acceptance enforcing direction (`hasSender`), neutral route
acceptance (including any protected `Extents`), and the handle's declared `sendFloor`. -/
def ProfileHandle.acceptsSend (ph : ProfileHandle) (m : Message) : Bool :=
  ph.direction.hasSender &&
  ph.core.route.accepts m &&
  (m.payload.isNone || ph.sendFloor ≤ m.bytes.length)

/-- Formal truthfulness law for an external encoder paired with a `ProfileHandle`: every
successful encoding obeys the handle's declared `sendFloor` and `maxBytes` ceiling
(`req~ssr-wire-smallest-encoding~2`). -/
def EncoderRespectsMin (ph : ProfileHandle) (codec : Encoder) : Prop :=
  ∀ n bs, codec n = .ok bs → ph.sendFloor ≤ bs.length ∧ bs.length ≤ ph.core.route.maxBytes

/-- Profile-checked encoding enforcing send direction, `sendFloor ≤ size ≤ maxBytes`, and
post-encode length agreement against both `size` and `sendFloor`, preventing an untruthful
external encoder from emitting bytes shorter than `senderMin`. -/
def encodeProfile (ph : ProfileHandle) (size : Nat) (codec : Encoder) : Except UCode Bytes :=
  if !ph.direction.hasSender then
    .error .failedPrecondition
  else if size < ph.sendFloor then
    .error .invalidArgument
  else if size > ph.core.route.maxBytes then
    .error .outOfRange
  else
    match codec size with
    | .error f => .error f.status
    | .ok bs =>
      if bs.length == size && ph.sendFloor ≤ bs.length && bs.length ≤ ph.core.route.maxBytes then
        .ok bs
      else
        .error .invalidArgument

/-- Typed observation event separating encoding mismatch from payload absence. -/
inductive ReadEvent where
  /-- Frame passed admission and optional typed decode. -/
  | accepted
  /-- Frame rejected by route acceptance predicate. -/
  | routeRejected
  /-- Typed read skipped decoding because payload was absent (distinct from mismatch). -/
  | payloadAbsent
  /-- Typed read skipped decoding because encoding mismatched the route. -/
  | encodingMismatch (expected : Nat) (actual : Option Nat)
  /-- Typed decoder returned a typed codec failure. -/
  | codecFailed (failure : CodecFailure)
  deriving DecidableEq, Repr

/-- Profile read result pairing the neutral `Read` with its identifiable `ReadEvent`. -/
structure ObservedRead where
  /-- Underlying neutral read outcome. -/
  read : Read
  /-- Identifiable event for Rust mismatch and loss counters. -/
  event : ReadEvent
  deriving DecidableEq

/-- Effectful single-invocation typed read deriving `Read` and `ReadEvent` together from
one match on at most one decoder invocation (`req~ssr-encoding-empty-input-given~4`).
Allows instrumented decoders (e.g. over `StateM Nat`) to prove exact call counts. -/
def readFrameObservedM {μ : Type → Type} [Monad μ] (h : Handle) (m : Message)
    (typed : Bool) (decode : Bytes → μ (Except CodecFailure Bytes)) : μ ObservedRead := do
  if !h.route.accepts m then
    pure ⟨⟨.invalidArgument, 0, none⟩, .routeRejected⟩
  else if !typed then
    pure ⟨⟨.ok, 0, some m⟩, .accepted⟩
  else if m.payload.isNone then
    pure ⟨⟨.invalidArgument, 0, none⟩, .payloadAbsent⟩
  else if m.encoding != some h.route.encoding then
    pure ⟨⟨.invalidArgument, 0, none⟩, .encodingMismatch h.route.encoding m.encoding⟩
  else
    match ← decode m.bytes with
    | .error f => pure ⟨⟨f.status, 1, none⟩, .codecFailed f⟩
    | .ok b => pure ⟨⟨.ok, 1, some { m with payload := some b }⟩, .accepted⟩

/-- Typed read with identifiable mismatch vs absence events, deriving both `Read` and
`ReadEvent` from a single decoder call. Payload absence is checked before encoding
comparison so valid absent-payload frames (`payload = none`, `encoding = none`) emit
`.payloadAbsent` rather than `.encodingMismatch`. -/
def readFrameObserved (h : Handle) (m : Message) (typed : Bool) (decode : Decoder) :
    ObservedRead :=
  if !h.route.accepts m then
    ⟨⟨.invalidArgument, 0, none⟩, .routeRejected⟩
  else if !typed then
    ⟨⟨.ok, 0, some m⟩, .accepted⟩
  else if m.payload.isNone then
    ⟨⟨.invalidArgument, 0, none⟩, .payloadAbsent⟩
  else if m.encoding != some h.route.encoding then
    ⟨⟨.invalidArgument, 0, none⟩, .encodingMismatch h.route.encoding m.encoding⟩
  else match decode m.bytes with
    | .error f => ⟨⟨f.status, 1, none⟩, .codecFailed f⟩
    | .ok b => ⟨⟨.ok, 1, some { m with payload := some b }⟩, .accepted⟩

/-- Profile-level observed read consuming a verified `ProfileHandle` whose core route is
guaranteed to equal its normalized effective route, invoking `decode` at most once. -/
def readFrameProfile (ph : ProfileHandle) (m : Message) (typed : Bool) (decode : Decoder) :
    ObservedRead :=
  readFrameObserved ph.core m typed decode

/-- Complete per-route declaration submitted to transport-level profile setup. -/
structure RouteDeclaration where
  /-- Route direction. -/
  direction : Direction
  /-- Underlying route declaration. -/
  route : Route
  /-- Optional wire-declared serialized sender minimum. -/
  senderMin : Option Nat := none
  /-- Optional explicit `PayloadSpec` (e.g. protected native `H`/`E`). -/
  payloadSpec : Option PayloadSpec := none
  /-- Declared QoS parameters. -/
  qos : RouteQos := {}
  deriving DecidableEq

/-- Exclusive 64-bit unsigned arithmetic ceiling (`2^64`). -/
def u64Limit : Nat := 2^64

/-- Shared 64-bit finite arithmetic check for iceoryx2 setup envelopes and return banks
(`req~ssr-binding-iceoryx2-checked-arithmetic~1`,
`req~ssr-binding-iceoryx2-checked-products~1`,
`req~ssr-binding-iceoryx2-checked-indices~1`,
`req~ssr-binding-iceoryx2-checked-state-encoding~2`). -/
def bankArithmeticOk (h s m sub pub comp : Nat) : Bool :=
  [h, s, m, sub, pub, comp, h + s, h + m, s * h, 2 * h + 1,
    s * sub, s * comp].all (· < u64Limit)

/-- Finite setup-envelope reservation evidence per `setup-envelope.adoc`:
`H` owner rows, `S` endpoint records, `S * H` atomic request flags (`0` when `H = 0`),
split `returnContextsReserved` (`0` when `H = 0`, else `≥ H`) and
`managerContextsReserved` (`≥ M`), optional per-endpoint queue bounds `(Q, N, Kc)` checked
at 64-bit width, and bounded per-context stacks and control records. -/
structure SetupEnvelope where
  /-- Aggregate receiver retained budget `H`. -/
  aggregateH : Nat
  /-- Endpoint slot count `S`. -/
  endpointsS : Nat
  /-- Manager context bound (`S` for selected per-slot manager schedule, or admitted `M`). -/
  managerBound : Nat
  /-- Reserved owner-state rows (must be `≥ aggregateH`). -/
  ownerRowsReserved : Nat
  /-- Reserved endpoint producer/lifecycle/cursor/manager records (must be `≥ endpointsS`). -/
  endpointRecordsReserved : Nat
  /-- Reserved native atomic request flags (`0` at `H = 0`, else `≥ endpointsS * aggregateH`). -/
  requestFlagsReserved : Nat
  /-- Reserved permanent return execution contexts (`0` at `H = 0`, else `≥ aggregateH`). -/
  returnContextsReserved : Nat
  /-- Reserved permanent manager execution contexts (must be `≥ managerBound`). -/
  managerContextsReserved : Nat
  /-- Optional per-endpoint queue bounds `(Q, N, Kc)` verified under shared 64-bit width. -/
  queueBounds : Option (Nat × Nat × Nat) := none
  /-- Bounded per-context stacks summed across receivers are reserved and accounted. -/
  contextStacksBounded : Bool
  /-- Bounded per-context control records summed across receivers are reserved and accounted. -/
  controlRecordsBounded : Bool
  deriving DecidableEq, Repr

/-- Total permanent execution contexts reserved (`return + manager`). -/
def SetupEnvelope.execContextsReserved (env : SetupEnvelope) : Nat :=
  env.returnContextsReserved + env.managerContextsReserved

/-- Checked constructor for a manager-only zero-budget (`H = 0`) receiver envelope
(`req~ssr-binding-iceoryx2-zero-budget-setup~2`,
`req~ssr-binding-iceoryx2-zero-budget-no-request-flags~2`): reserves zero owner rows,
zero request flags, and zero return contexts while reserving `endpointsS` endpoint records
and `managerBound` manager contexts. -/
def zeroHManagerEnvelope (endpointsS managerBound : Nat)
    (queueBounds : Option (Nat × Nat × Nat) := none) : SetupEnvelope :=
  { aggregateH := 0
    endpointsS := endpointsS
    managerBound := managerBound
    ownerRowsReserved := 0
    endpointRecordsReserved := endpointsS
    requestFlagsReserved := 0
    returnContextsReserved := 0
    managerContextsReserved := managerBound
    queueBounds := queueBounds
    contextStacksBounded := true
    controlRecordsBounded := true }

/-- Explicit cross-domain obligations outside single-route transport setup that must be
discharged before claiming full transport setup conformance. -/
structure ExternalSetupEvidence where
  /-- Runtime mode-entry admission obligation discharged. -/
  runtimeModeAdmitted : Bool
  /-- External physical/platform resources provisioned. -/
  externalResourcesProvisioned : Bool
  deriving DecidableEq, Repr

/-- Minimum admissible QoS deadline in nanoseconds (`req~ssr-qos-invalid-short-deadline~1`). -/
def minDeadlineNs : Nat := 1024

/-- Validate per-route and per-endpoint QoS rules (`qos-conflicts.adoc`) after resolving
omitted settings against documented `defaults`: zero wait timeout (explicit or defaulted),
explicit RPC history, deadline `< 1024 ns`, pull route deadline without arrival reporting,
deadline below binding arrival latency, independent deadline capability support, and
independent required-priority capability support. -/
def checkRouteQos (d : RouteDeclaration) (bq : BindingQosCapability)
    (defaults : QosDefaults := {}) : Option ProfileDiagnosis :=
  let eff := resolveQos d.qos defaults
  match eff.overflow with
  | .boundedWait 0 => some ⟨d.route.number, .invalidArgument, .zeroWaitTimeout⟩
  | _ =>
    if d.qos.role.isRpc && d.qos.history.isSome then
      some ⟨d.route.number, .invalidArgument, .rpcHistory⟩
    else match eff.deadlineNs with
      | some dl =>
        if dl < minDeadlineNs then
          some ⟨d.route.number, .invalidArgument, .shortDeadline dl⟩
        else if d.route.delivery == .pull && !bq.canReportArrivals then
          some ⟨d.route.number, .invalidArgument, .pullNoArrivals⟩
        else if dl < bq.arrivalLatencyNs then
          some ⟨d.route.number, .invalidArgument, .deadlineBelowLatency dl bq.arrivalLatencyNs⟩
        else if !bq.supportsDeadline then
          some ⟨d.route.number, .invalidArgument, .deadlineUnsupported⟩
        else if eff.priorityRequired && !bq.supportsPriority then
          some ⟨d.route.number, .invalidArgument, .priorityUnsupported⟩
        else
          none
      | none =>
        if eff.priorityRequired && !bq.supportsPriority then
          some ⟨d.route.number, .invalidArgument, .priorityUnsupported⟩
        else
          none

/-- Check pairwise consistency across all declarations of the same route on one transport,
resolving omitted `reliability`, `overflow`, and non-RPC `history` settings to documented
`defaults` before order-independent comparison (`req~ssr-qos-consistent-declarations~2`,
`req~ssr-qos-consistent-overflow~2`, `req~ssr-qos-consistent-history~2`). Per-endpoint
settings (`depth`, `deadlineNs`, `priorityRequired`) are intentionally not compared. -/
def checkDeclarationConflicts (decls : List RouteDeclaration) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  let rec go : List RouteDeclaration → Option ProfileDiagnosis
    | [] => none
    | d :: rest =>
      let effD := resolveQos d.qos defaults
      let relConflict := rest.any fun o =>
        o.route.number == d.route.number &&
        (resolveQos o.qos defaults).reliability != effD.reliability
      if relConflict then
        some ⟨d.route.number, .invalidArgument, .reliabilityConflict⟩
      else
        let ovConflict := rest.any fun o =>
          o.route.number == d.route.number &&
          (resolveQos o.qos defaults).overflow != effD.overflow
        if ovConflict then
          some ⟨d.route.number, .invalidArgument, .overflowConflict⟩
        else
          let histConflict := rest.any fun o =>
            o.route.number == d.route.number &&
            (resolveQos o.qos defaults).history != effD.history
          if histConflict then
            some ⟨d.route.number, .invalidArgument, .historyConflict⟩
          else
            go rest
  go decls

/-- Check finite setup-envelope reservations (`setup-envelope.adoc`):
1. Validate 64-bit checked arithmetic across inputs, reserved counts, indices, `H + S`,
   `H + M`, `S * H`, `2 * H + 1` producer-word states, and applicable queue products,
   naming overflow separately via `.setupEnvelopeOverflow`.
2. At `H = 0`, enforce exactly zero return contexts and zero request flags while
   permitting manager contexts.
3. Verify each reservation lower bound and stack/control-record bound. -/
def checkSetupEnvelope (env : SetupEnvelope) : Option ProfileDiagnosis :=
  let (sub, pub, comp) := env.queueBounds.getD (0, 0, 0)
  if 2 * env.aggregateH + 1 ≥ u64Limit then
    some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "producer_word_states"⟩
  else if env.endpointsS * env.aggregateH ≥ u64Limit then
    some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "request_flags_product"⟩
  else if env.aggregateH + env.managerBound ≥ u64Limit ||
      env.aggregateH + env.endpointsS ≥ u64Limit ||
      env.returnContextsReserved + env.managerContextsReserved ≥ u64Limit then
    some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "context_sum"⟩
  else if env.endpointsS * sub ≥ u64Limit || env.endpointsS * comp ≥ u64Limit then
    some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "queue_product"⟩
  else if !bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp ||
      ![env.ownerRowsReserved, env.endpointRecordsReserved, env.requestFlagsReserved,
        env.returnContextsReserved, env.managerContextsReserved].all (· < u64Limit) then
    some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "width_64"⟩
  else if env.aggregateH == 0 && env.returnContextsReserved != 0 then
    some ⟨0, .failedPrecondition, .setupEnvelope "zero_h_return_contexts"⟩
  else if env.aggregateH == 0 && env.requestFlagsReserved != 0 then
    some ⟨0, .failedPrecondition, .setupEnvelope "zero_h_request_flags"⟩
  else if env.ownerRowsReserved < env.aggregateH then
    some ⟨0, .failedPrecondition, .setupEnvelope "owner_rows"⟩
  else if env.endpointRecordsReserved < env.endpointsS then
    some ⟨0, .failedPrecondition, .setupEnvelope "endpoint_records"⟩
  else if env.requestFlagsReserved < env.endpointsS * env.aggregateH then
    some ⟨0, .failedPrecondition, .setupEnvelope "request_flags"⟩
  else if env.returnContextsReserved < env.aggregateH then
    some ⟨0, .failedPrecondition, .setupEnvelope "return_contexts"⟩
  else if env.managerContextsReserved < env.managerBound then
    some ⟨0, .failedPrecondition, .setupEnvelope "manager_contexts"⟩
  else if !env.contextStacksBounded then
    some ⟨0, .failedPrecondition, .setupEnvelope "context_stacks"⟩
  else if !env.controlRecordsBounded then
    some ⟨0, .failedPrecondition, .setupEnvelope "control_records"⟩
  else
    none

/-- Check external runtime and physical-resource composition obligations. -/
def checkExternalEvidence (ext : ExternalSetupEvidence) : Option ProfileDiagnosis :=
  if !ext.runtimeModeAdmitted then
    some ⟨0, .failedPrecondition, .externalObligation "runtime_mode_admission"⟩
  else if !ext.externalResourcesProvisioned then
    some ⟨0, .failedPrecondition, .externalObligation "external_physical_resources"⟩
  else
    none

/-- Apply resolved profile overflow policy to a route without weakening any stronger core
requirement: `.refuse` upgrades to `effOv.toCore`, `.atomic` is preserved while profile
overflow is separately checked against binding policy/fanout, and conflicting explicit
`.evict`/`.wait` is refused. -/
def applyOverflowToRoute (r : Route) (effOv : ProfileOverflow) :
    Except ProfileDiagnosis Route :=
  let target := effOv.toCore
  if r.policy == .refuse then
    .ok { r with policy := target }
  else if r.policy == .atomic || r.policy == target then
    .ok r
  else
    .error ⟨r.number, .invalidArgument, .core .overflow⟩

/-- Check binding policy and multi-receiver fanout support for the resolved profile
overflow policy (`req~ssr-binding-setting-refused-in-preparation~1`,
`req~ssr-qos-no-silent-weakening~1`). -/
def checkOverflowCapability (r : Route) (c : Capability) (effOv : ProfileOverflow) :
    Option ProfileDiagnosis :=
  let target := effOv.toCore
  if !c.policies.contains target ||
      (r.receivers.length > 1 && target == .wait && !c.atomicFanout) then
    some ⟨r.number, .invalidArgument, .core .overflow⟩
  else
    none

/-- Check single-route profile setup for one `RouteDeclaration`: resolves `defaults` into
one effective overflow policy, enforces positive wait timeout, binds overflow to core
preparation without weakening core requirements, checks binding policy/fanout, normalizes
payload/role/extents, and runs directional minimum and neutral setup checks. -/
def checkSingleDeclaration (d : RouteDeclaration) (c : Capability)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  let effQos := resolveQos d.qos defaults
  match effQos.overflow with
  | .boundedWait 0 => some ⟨d.route.number, .invalidArgument, .zeroWaitTimeout⟩
  | _ =>
    match applyOverflowToRoute d.route effQos.overflow with
    | .error diag => some diag
    | .ok rQos =>
      match checkOverflowCapability rQos c effQos.overflow with
      | some diag => some diag
      | none =>
        match normalizePayload d.direction rQos d.senderMin d.payloadSpec (some d.qos.role) with
        | .error diag => some diag
        | .ok norm =>
          match failedSpecMinimum d.direction norm.route c norm.spec bindingMin with
          | some reqMin => some ⟨d.route.number, .invalidArgument, .receiveMinimum reqMin⟩
          | none =>
            (setup norm.route c).map fun diag =>
              ⟨diag.route, diag.code, .core diag.setting⟩

/-- Integrated transport-level profile setup combining: (1) per-route QoS validity with
resolved defaults and endpoint deadline/priority capability checks, (2) single-declaration
overflow/payload/role normalization and neutral setup, (3) multi-route declaration conflict
detection (reliability, overflow with timeout, and non-RPC history) with order-independent
default resolution, (4) finite 64-bit checked setup-envelope and zero-`H` checks, and
(5) external runtime/resource composition obligations. -/
def setupTransportProfile (decls : List RouteDeclaration) (c : Capability)
    (bq : BindingQosCapability) (env : SetupEnvelope) (ext : ExternalSetupEvidence)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  let singleFail := decls.findSome? fun d =>
    (checkRouteQos d bq defaults).orElse fun _ =>
      checkSingleDeclaration d c bindingMin defaults
  singleFail.orElse fun _ =>
    (checkDeclarationConflicts decls defaults).orElse fun _ =>
      (checkSetupEnvelope env).orElse fun _ =>
        checkExternalEvidence ext

/-- Integrated transport setup handle carrying dependent evidence that every route, QoS
constraint, multi-declaration consistency rule, finite 64-bit setup envelope reservation,
and external runtime/resource obligation passed. Conformance claims require this handle
rather than isolated single-route `ProfileHandle` checks alone. -/
structure IntegratedSetupHandle where
  /-- All route declarations admitted on the transport. -/
  declarations : List RouteDeclaration
  /-- Binding capability verified across all declarations. -/
  capability : Capability
  /-- Binding QoS arrival/latency/deadline/priority capabilities verified. -/
  bindingQos : BindingQosCapability
  /-- Finite setup-envelope reservations verified. -/
  envelope : SetupEnvelope
  /-- External runtime and physical-resource obligations discharged. -/
  external : ExternalSetupEvidence
  /-- Optional numeric binding minimum floor verified. -/
  bindingMin : Option Nat := none
  /-- Documented QoS defaults used for normalization and conflict resolution. -/
  defaults : QosDefaults := {}
  /-- Dependent proof that full integrated transport setup succeeded with zero refusals. -/
  admitted :
    setupTransportProfile declarations capability bindingQos envelope external
      bindingMin defaults = none

/-- Admit an integrated transport setup only when every route, QoS rule, multi-route
conflict check, finite setup envelope, and external obligation passes. -/
def admitIntegratedSetup (decls : List RouteDeclaration) (c : Capability)
    (bq : BindingQosCapability) (env : SetupEnvelope) (ext : ExternalSetupEvidence)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Except ProfileDiagnosis IntegratedSetupHandle :=
  match h : setupTransportProfile decls c bq env ext bindingMin defaults with
  | some diag => .error diag
  | none => .ok ⟨decls, c, bq, env, ext, bindingMin, defaults, h⟩

/-- Checked PA5 protected native RPC response route (`H = 48`, `A = 8`, `N = 16`, `E = 64`)
with concrete RPC response source (`resource = 1`) and reply sink (`resource = 0`), supplied
for downstream examples and regression tests. -/
def pa5ResponseRoute : Route :=
  { number := 42
    source := ⟨"ecu2", 0x200, 1, 1, 1⟩
    sink := some ⟨"ecu1", 0x100, 1, 1, 0⟩
    storage := .owned
    wire := .native 9 16 8
    maxBytes := 64
    alignment := 8
    zeroLength := false }

/-- Checked PA5 capability carrying `48..64` bytes for layout `9`. -/
def pa5Capability : Capability :=
  { storage := .owned
    maxBytes := 64
    alignment := 8
    zeroLength := false
    backingBytes := 1024
    layouts := [9] }

/-- Checked PA5 `ProfileHandle` constructor admitting the protected native RPC response
route (`H = 48`, `E = 64`, `bindingMin = some 48`). -/
def pa5AdmittedHandle : Option ProfileHandle :=
  admitProfileSpec .rpcResponse .bidirectional pa5ResponseRoute pa5Capability
    (protectedNativeResponseSpec 8 16) none (some 48)

end UPProtocol.Profile.Transport.Routes
