import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Profile.Wires.Native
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
`encodeProfile`, `NativePreflight.ofPrecheck`, `ReadEvidence`, `ReadEvent`, `ObservedRead`,
`rawMembershipRequired`, `readTransferObservedM`,
`readFrameObservedM`, `readFrameObserved`,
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
`integrated_qos_sound`, `integrated_publication_agreement`, `admitted_envelope_fits`,
`integrated_receiver_coverage`, `native_preflight_projection`, `zero_ttl_read_never_decodes`
and `zero_ttl_request_receive_order`.

## up-spec References

* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
  * `req~ssr-route-admitted~1`
  * `req~ssr-route-refused-named~1`
  * `req~ssr-route-refusal-route-named~1`
  * `req~ssr-route-refusal-missing-named~1`
* `basics/operations.adoc`
  * `def~up-overflow-policy-vocabulary~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-prepare-multi-receiver-policy-refused~1`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-prepare-property-failed-precondition~2`
* `up-l1/wires/e2e-profile-v1/native-profile-v1.adoc`
  * `req~wire-e2e-native-extent-limit~1`
* `safety/requirements/up-rust/up-l1/payload-paths/payload-writes-and-reads.adoc`
  * `req~ssr-payload-route-form~2`
* `safety/requirements/up-rust/up-l1/wires/e2e-native-profile-v1.adoc`
  * `req~ssr-e2e-native-receive-admitted-extents-topic-request~3`
  * `req~ssr-e2e-native-receive-admitted-extents-response~3`
  * `req~ssr-e2e-native-route-alignment-a~1`
  * `req~ssr-e2e-native-route-max-extent-e~1`
* `safety/requirements/up-rust/up-l1/bindings/interface/binding-scope-and-qos.adoc`
  * `req~ssr-binding-setting-refused-in-preparation~1`
  * `req~ssr-binding-qos-capability~1`
* `safety/requirements/up-rust/up-l1/payload-paths/encoding-comparison.adoc`
  * `def~ssr-encoding-comparison-exits~2`
* `safety/requirements/up-rust/up-l1/payload-paths/payload-presence.adoc`
  * `req~ssr-encoding-empty-input-given~4`
  * `req~ssr-encoding-identifier-on-send~1`
* `safety/requirements/up-rust/up-l2/api/rpc-server-requests.adoc`
  * `req~ssr-rpc-failed-response-completes~4`
  * `req~ssr-peer-rpc-prerequisites-first~1`
* `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc`
  * `req~ssr-qos-rpc-ttl-zero-server~2`
  * `req~ssr-qos-rpc-ttl-zero-cause-named~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc`
  * `req~ssr-e2e-unprotected-response-counted~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc`
  * `req~ssr-e2e-membership-established~1`
* `safety/requirements/up-rust/up-l2/api/rpc-response-checks.adoc`
  * `req~ssr-rpc-membership-check~1`
* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
  * `req~ssr-rpc-ttl-admission~1`
  * `req~ssr-rpc-admission-after-ttl-before-wire~1`
  * `req~ssr-rpc-native-outer-extent-before-wire~1`
  * `req~ssr-rpc-native-value-branch-checks-before-wire~1`
  * `req~ssr-rpc-native-value-branch-abi-before-wire~1`
  * `req~ssr-rpc-native-refusal-counted~1`
  * `req~ssr-rpc-native-refusal-counted-once~1`
* `safety/requirements/up-rust/up-l1/integrity/native-protection-composition.adoc`
  * `req~ssr-integrity-composition-layout-abi~1`
  * `req~ssr-integrity-composition-abi-refused~1`
  * `req~ssr-integrity-composition-refusal-counted~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/receive-budgets-and-reclamation.adoc`
  * `req~ssr-binding-iceoryx2-expired-buffer~1`
* `safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc`
  * `req~ssr-qos-history-declared~2`
  * `req~ssr-qos-settings-scope-definitions~2`
  * `req~ssr-qos-deadline-and-event-only~2`
  * `req~ssr-qos-deadline-event-only-route-named~1`
  * `req~ssr-qos-deadline-event-only-setting-named~1`
  * `req~ssr-qos-detector-no-deadline-refused~2`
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
  * `req~ssr-binding-iceoryx2-setup-envelope~2`
  * `req~ssr-binding-iceoryx2-submission-queue-accounted~2`
  * `req~ssr-binding-iceoryx2-completion-queue-reserved~3`
  * `req~ssr-binding-iceoryx2-completion-queue-accounted~3`
  * `req~ssr-binding-iceoryx2-completion-queue-bound~2`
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
  * `req~ssr-binding-iceoryx2-setup-overflow-refusal-named~1`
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
  /-- Computed outer Value extent exceeds the profile limit or arithmetic width. -/
  | protectedExtent (extent : Nat)
  /-- Offending receive endpoint keys in ascending order, by setting. -/
  | detectorDeadline (eventOnly missing : List Nat)
  /-- Endpoints declaring both a deadline and event-only, in any direction. -/
  | deadlineAndEventOnly (keys : List Nat)
  /-- Simultaneous same-endpoint conflicts and detector-specific receive failures. -/
  | deadlineAndDetector (both eventOnly missing : List Nat)
  /-- Binding cannot honor the effective reliability. -/
  | reliabilityUnsupported
  /-- Binding cannot reserve the effective non-RPC history. -/
  | historyUnsupported (requested : Nat)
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
  /-- Refuse the incoming sample independently at each full receiver. -/
  | dropNewest
  /-- Binding extension requiring non-waiting, route-wide all-or-nothing refusal. -/
  | atomicRefusal
  /-- Bounded wait policy carrying explicit timeout in nanoseconds. -/
  | boundedWait (timeoutNs : Nat)
  deriving DecidableEq, Repr

/-- Map a profile overflow policy to its neutral core `Overflow` counterpart without
dropping the profile timeout from `EffectiveQos`. -/
def ProfileOverflow.toCore : ProfileOverflow → Overflow
  | .dropNewest => .refuse
  | .atomicRefusal => .atomic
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
  /-- Explicit intent to receive only on events. -/
  eventOnly : Bool := false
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
  /-- Advertised delivery guarantees. -/
  reliabilities : List Reliability := [.bestEffort]
  /-- Largest advertised history reservation. -/
  maxHistory : Nat := 1
  deriving DecidableEq, Repr

/-- Fixed E2E protected header byte length `H` derived from route role (`32` for topic or
notification, `48` for RPC request or response). -/
def protectedHeaderBytes : RouteRole → Nat
  | .topic | .notification => 32
  | .rpcRequest | .rpcResponse => 48

/-- Round `n` up to a multiple of positive alignment `align`. -/
def roundUp (n align : Nat) : Nat :=
  if align == 0 then n else ((n + align - 1) / align) * align

/-- Check the potential Value extent under native profile `p`, even on an H-only response.
Arithmetic is unbounded in the model, so a machine overflow can be diagnosed with the exact
mathematical extent. The ceiling is `p.ceiling`: the profile cap clamped to the 32-bit wire
`Length` field. -/
def checkedProtectedExtentFor (p : UPProtocol.Wires.Native.NativeProfile)
    (route h align size : Nat) : Except ProfileDiagnosis Nat :=
  let e := roundUp h align + size
  if h + align ≥ 2^64 || e ≥ 2^64 || e > p.ceiling then
    .error ⟨route, .invalidArgument, .protectedExtent e⟩
  else .ok e

/-- Stage-5 check: `checkedProtectedExtentFor` at `NativeProfile.v1` (at most 8192 bytes). -/
def checkedProtectedExtent (route h align size : Nat) : Except ProfileDiagnosis Nat :=
  checkedProtectedExtentFor UPProtocol.Wires.Native.NativeProfile.v1 route h align size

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
    | .native _ size align =>
      if r.alignment != align then
        throw ⟨r.number, .invalidArgument, .core .alignment⟩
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
    | .native _ size align =>
      if r.alignment != align then
        throw ⟨r.number, .invalidArgument, .core .alignment⟩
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
      let e ← checkedProtectedExtent r.number h align size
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
      let e ← checkedProtectedExtent r.number h align size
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

/-- Admitted operational route. Retain the input and normalization certificate so a
caller cannot substitute a weaker minimum or a different extent after preparation. -/
structure ProfileHandle where
  /-- Direction fixed at setup. -/
  direction : Direction
  /-- Route as supplied to this single-route check. -/
  declared : Route
  /-- Original independent minimum. -/
  outerMin : Option Nat := none
  /-- Original payload declaration. -/
  inputSpec : Option PayloadSpec := none
  /-- Numeric binding floor. -/
  bindingMin : Option Nat := none
  /-- Validated role when supplied. -/
  role : Option RouteRole := none
  /-- Explicit serialized E2E selection. Native protection is derived from the spec. -/
  serializedE2E : Bool := false
  /-- One canonical descriptor, including the merged wire minimum. -/
  payload : NormalizedPayload :=
    ⟨effectiveRoute direction declared outerMin, .wire declared.wire outerMin, outerMin⟩
  /-- Neutral admission on the effective route. -/
  core : Handle
  /-- The check and execution paths share one route. -/
  routeEq : core.route = payload.route
  /-- The actual declaration normalized to this payload. Both directional floors were
  checked on this binding and the route retains the writing wire's minimum. -/
  admitted :
    (serializedE2E = true → declared.wire = .serialized) ∧
    (normalizePayload direction declared outerMin inputSpec role).toOption = some payload ∧
    failedSpecMinimum direction payload.route core.capability payload.spec bindingMin = none ∧
    payload.route = effectiveRouteForSpec direction declared payload.spec payload.senderMin ∧
    routeMinimum payload.route .sendOnly payload.senderMin = payload.spec.sendMin

/-- Reconciled minimum used at both write and submit. -/
def ProfileHandle.senderMin (ph : ProfileHandle) : Option Nat := ph.payload.senderMin

/-- Canonical descriptor for explicit routes, preserving omission on plain routes. -/
def ProfileHandle.payloadSpec (ph : ProfileHandle) : Option PayloadSpec :=
  ph.inputSpec.map fun _ => ph.payload.spec

/-- Protection is fixed by the selected wire, independently of received bytes. -/
def ProfileHandle.isE2E (ph : ProfileHandle) : Bool :=
  match ph.payload.spec with
  | .wire .. => ph.serializedE2E
  | _ => true

/-- Check one normalization result and use it unchanged for every operational projection. -/
def admitPayload (dir : Direction) (r : Route) (c : Capability) (sm bm : Option Nat)
    (spec : Option PayloadSpec) (role : Option RouteRole) (e2e : Bool) : Option ProfileHandle :=
  match hn : normalizePayload dir r sm spec role with
  | .error _ => none
  | .ok n =>
    if hs : e2e = true → r.wire = .serialized then
      if hm : failedSpecMinimum dir n.route c n.spec bm = none then
        if hc : setup n.route c = none then
          if he : n.route = effectiveRouteForSpec dir r n.spec n.senderMin ∧
              routeMinimum n.route .sendOnly n.senderMin = n.spec.sendMin then
            some ⟨dir, r, sm, spec, bm, role, e2e, n, ⟨n.route, c, hc⟩, rfl,
              hs, congrArg Except.toOption hn, hm, he⟩
          else none
        else none
      else none
    else none

/-- Admit a plain route using the same normalization as explicit declarations. -/
def admitProfileRoute (dir : Direction) (r : Route) (c : Capability)
    (senderMin : Option Nat := none) (bindingMin : Option Nat := none) :
    Option ProfileHandle :=
  admitPayload dir r c senderMin bindingMin none none false

/-- Admit a role-checked route, retaining the canonical descriptor and sender minimum. -/
def admitProfileSpec (role : RouteRole) (dir : Direction) (r : Route) (c : Capability)
    (spec : PayloadSpec) (senderMin : Option Nat := none)
    (bindingMin : Option Nat := none) (serializedE2E : Bool := false) : Option ProfileHandle :=
  admitPayload dir r c senderMin bindingMin (some spec) (some role) serializedE2E

/-- Operational receive eligibility, separate from physical self-admission of a frame. -/
def ProfileHandle.receiveStatus (ph : ProfileHandle) (storage : Storage)
    (method : Delivery) : UCode :=
  if ph.core.route.storage != storage || !ph.direction.hasReceiver then .failedPrecondition
  else if !ph.core.capability.methods.contains method then .unimplemented
  else if ph.core.route.delivery != method then .failedPrecondition
  else .ok

/-- Derived send-direction payload floor carried by an admitted `ProfileHandle`, shared
with `Metadata.routeMinimum` across plain and protected routes. -/
def ProfileHandle.sendFloor (ph : ProfileHandle) : Nat :=
  routeMinimum ph.core.route .sendOnly ph.senderMin

/-- Carrying-only send acceptance enforcing direction (`hasSender`), neutral route
acceptance (including any protected `Extents`), and the handle's declared `sendFloor`. -/
@[simp] def ProfileHandle.acceptsForward (ph : ProfileHandle) (m : Message) : Bool :=
  ph.direction.hasSender &&
  ph.core.route.accepts m &&
  (m.payload.isNone || ph.sendFloor ≤ m.bytes.length)

/-- A typed origin binds each present payload to its writing wire's identifier. -/
def ProfileHandle.acceptsSend (ph : ProfileHandle) (m : Message) : Bool :=
  ph.acceptsForward m && (m.payload.isNone || m.encoding == some ph.core.route.encoding)

/-- Formal truthfulness law for an external encoder paired with a `ProfileHandle`: every
successful encoding obeys the handle's declared `sendFloor` and `maxBytes` ceiling
(`req~ssr-wire-smallest-encoding~2`). This describes a codec contract. The operational
check below independently enforces both bounds, even for a codec violating that contract. -/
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

/-- Current RPC slot facts supplied by the execution boundary. No slot is a failed tie. -/
structure ResponseTie where
  /-- Request actually sent in this slot. -/
  request : Message
  /-- Current slot tenure and arriving response tenure. -/
  current : Nat
  /-- Tenure carried by this ingress. -/
  incoming : Nat
  /-- Slot still open and sent. -/
  pendingSent : Bool
  /-- Expected peer identity and incarnation, when required. -/
  expectedPeer : Option (Nat × Nat)
  /-- Observed peer identity and incarnation. -/
  actualPeer : Option (Nat × Nat)

/-- Match the current open tenure, request identity, reversed endpoints and peer. -/
def ResponseTie.matchesResponse (t : ResponseTie) (m : Message) : Bool :=
  t.current == t.incoming && t.pendingSent && t.request.valid && t.request.kind == .request &&
    m.requestId == some t.request.id && t.request.sink == some m.source &&
    m.sink == some t.request.source && t.expectedPeer.all (some · == t.actualPeer)

/-- Result carried from pre-wire native admission for this exact frame. -/
inductive NativePreflight where
  /-- All applicable native checks succeeded. -/
  | ready
  /-- Illegal access, extent or address. -/
  | shape
  /-- Writer layout, ABI or generation was not established on a Value. -/
  | agreement
  /-- Missing evidence or a failure outside the two native counter bins. -/
  | unavailable
  deriving DecidableEq, Repr

/-- Project the existing wire charge once. No new charge is posted by transport. -/
def NativePreflight.ofPrecheck :
    Except UPProtocol.Profile.Wires.Native.ProfileReport UPProtocol.Wires.Native.AdmittedExtent →
      NativePreflight
  | .ok _ => .ready
  | .error report =>
    match report.charge.map UPProtocol.Profile.Wires.Native.ChargeDetail.counter with
    | some .nativeShape => .shape
    | some .nativeAgreement => .agreement
    | _ => .unavailable

/-- Inputs from the metadata, execution and wire boundaries. Omitting evidence fails closed
when that check applies. The native pre-wire check receives this exact route and frame. -/
structure ReadEvidence where
  /-- Decoded image for message input. Transfer input uses its own parser instead. -/
  decoded : Option Decoded
  /-- Current-tenure evidence for responses. -/
  tie : Option ResponseTie := none
  /-- Sender admitted by the protected route's applicable raw membership check. -/
  admittedSender : Option Uri := none
  /-- Response or sample age clock in UUID milliseconds. -/
  wallNow : Option Nat := none
  /-- Operation contract permits absence. -/
  permitsAbsence : Bool := false
  /-- Native composition checks before wire entry, supplied by the selected wire. -/
  nativePreflight : Route → Message → NativePreflight := fun _ _ => .unavailable

/-- A single outcome records the first deciding cause, including the exact signed status. -/
inductive ReadEvent where
  /-- Frame passed admission and optional typed decode. -/
  | accepted
  /-- Wrong direction, mismatched metadata image or inadmissible wire extent. -/
  | routeRejected
  /-- Native extent, access or address failed. -/
  | nativeShape
  /-- Native Value writer layout, ABI or generation could not be established. -/
  | nativeAgreement
  /-- First failed metadata check. -/
  | metadata (cause : Failure)
  /-- No current sent, pending, correlated tenure for this response. -/
  | untied
  /-- Sender membership failed. -/
  | undeclaredSender
  /-- Request with TTL `0`, refused once under its TTL cause before any payload decode. -/
  | zeroTtl
  /-- Positive TTL with failed wall read. -/
  | clockInvalid
  /-- Positive TTL exceeded. -/
  | expired
  /-- Sole protected-route cause for absent or differently encoded input. -/
  | unprotected
  /-- Non-E2E failure for the execution layer's terminal arbitration. -/
  | failedResponse (status : Int32)
  /-- Absence, with acceptance determined by the operation contract. -/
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

/-- A terminal exit before the payload codec. -/
def skipped (why : ReadEvent) (code : UCode := .invalidArgument) : ReadEvent × UCode :=
  (why, code)

/-- Materialize a skipped exit. Its call count is always zero. -/
def earlyRead (stop : ReadEvent × UCode) : ObservedRead :=
  ⟨⟨stop.2, 0, none⟩, stop.1⟩

/-- The raw source is always a derivation input. Only requests and notifications
also use a fixed sink. A response uses the tied method and has no fixed sink. -/
def rawMembershipRequired (m : Message) : Bool :=
  m.source.authority.isEmpty ||
    ((m.kind == .request || m.kind == .notification) && m.sink.any (·.authority.isEmpty))

/-- Continue with the exact message admitted by the five metadata checks, before
any authority substitution. The first deciding cause prevents every later check. A request
with TTL `0` reaches this gate only after metadata, the filter, the tie and applicable
membership. It stops here once, before any clock read or decode
(`req~ssr-qos-rpc-ttl-zero-server~2`, `req~ssr-qos-rpc-ttl-zero-cause-named~1`). -/
private def payloadGate (ph : ProfileHandle) (m : Message) (ev : ReadEvidence) :
    Option (ReadEvent × UCode) := do
  let r := ph.core.route
  if m.kind == .response && !ev.tie.any (·.matchesResponse m) then
    return skipped .untied
  if ph.isE2E && rawMembershipRequired m && ev.admittedSender != some m.source then
    return skipped .undeclaredSender
  if m.kind == .request && m.ttl.getD 0 == 0 then return skipped .zeroTtl
  if m.ttl.getD 0 != 0 then
    let some now := ev.wallNow | return skipped .clockInvalid
    if !m.fresh now then return skipped .expired .deadlineExceeded
  if ph.isE2E && (m.payload.isNone || m.encoding != some r.encoding) then
    return skipped .unprotected
  if !ph.isE2E && m.kind == .response && m.status.getD 0 != 0 then
    return skipped (.failedResponse (m.status.getD 0)) (m.statusCode.getD .unknown)
  if m.payload.isNone then
    return skipped .payloadAbsent (if ev.permitsAbsence then .ok else .invalidArgument)
  if !ph.isE2E && m.encoding != some r.encoding then
    return skipped (.encodingMismatch r.encoding m.encoding)
  let fits := r.effectiveExtents.admits r.maxBytes m.bytes.length
  match r.wire with
  | .native .. =>
    if !fits then return skipped (if ph.isE2E then .nativeShape else .routeRejected)
    match ev.nativePreflight r m with
    | .ready => pure ()
    | .shape => return skipped .nativeShape
    | .agreement => return skipped .nativeAgreement
    | .unavailable => return skipped .routeRejected
  | .serialized => if !fits then return skipped .routeRejected
  none

/-- Metadata and payload must describe the same frame. A decoder can run only when
all earlier checks and native preflight succeed. -/
def readGate (ph : ProfileHandle) (m : Message) (ev : ReadEvidence) :
    Option (ReadEvent × UCode) := do
  if !ph.direction.hasReceiver then return skipped .routeRejected .failedPrecondition
  let some d := ev.decoded | return skipped (.metadata .decode)
  if let .error why := checkTypedMetadata ph.core.route d m.bytes.length then
    return skipped (.metadata why)
  if d.attributes != { m with payload := none } || d.present != some m.payload.isSome then
    return skipped .routeRejected
  payloadGate ph m ev

/-- Record the single payload call and preserve a codec failure verbatim. -/
def decodedRead (m : Message) : Except CodecFailure Bytes → ObservedRead
  | .error f => ⟨⟨f.status, 1, none⟩, .codecFailed f⟩
  | .ok b => ⟨⟨.ok, 1, some { m with payload := some b }⟩, .accepted⟩

/-- Typed continuation of a binding-checked transfer. Parse once and use that admission
to build the view and run the ordered gates. An independent decoded image cannot replace
the parser result. Refused metadata never requests a view. -/
def readTransferObservedM {μ : Type → Type} [Monad μ] (ph : ProfileHandle)
    (t : Transfer) (parse : Bytes → Option Decoded) (slice : Unit → Bytes)
    (decode : Bytes → μ (Except CodecFailure Bytes)) (ev : ReadEvidence) : μ ObservedRead := do
  if !ph.direction.hasReceiver then return earlyRead (skipped .routeRejected .failedPrecondition)
  if t.length > ph.core.route.maxBytes then return earlyRead (skipped .routeRejected)
  match view (admission ph.core.route parse t) slice with
  | .error why => return earlyRead (skipped (.metadata why))
  | .ok m =>
    if m.bytes.length != t.length then return earlyRead (skipped .routeRejected)
    if let some stop := payloadGate ph m ev then return earlyRead stop
    return decodedRead m (← decode m.bytes)

/-- Effectful single-invocation read. Raw forwarding uses neutral route acceptance, while
typed reads require the ordered gate on this frame before the wire can be called. -/
def readFrameObservedM {μ : Type → Type} [Monad μ] (ph : ProfileHandle) (m : Message)
    (typed : Bool) (decode : Bytes → μ (Except CodecFailure Bytes)) (ev : ReadEvidence) :
    μ ObservedRead := do
  if !typed then
    if ph.direction.hasReceiver && ph.core.route.accepts m then
      return ⟨⟨.ok, 0, some m⟩, .accepted⟩
    return earlyRead (skipped .routeRejected)
  if let some stop := readGate ph m ev then return earlyRead stop
  return decodedRead m (← decode m.bytes)

/-- Pure specialization of the same ordered, single-call read. -/
def readFrameObserved (ph : ProfileHandle) (m : Message) (typed : Bool) (decode : Decoder)
    (ev : ReadEvidence) : ObservedRead :=
  readFrameObservedM (μ := _root_.Id) ph m typed decode ev

/-- Profile-level read requires the same frame-specific evidence as the effectful read. -/
def readFrameProfile (ph : ProfileHandle) (m : Message) (typed : Bool) (decode : Decoder)
    (ev : ReadEvidence) : ObservedRead :=
  readFrameObserved ph m typed decode ev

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
  /-- Endpoint identity for timing diagnostics. -/
  endpoint : Nat := 0
  /-- Subscriber receiver whose capacity backs this endpoint. -/
  receiver : Nat := 0
  /-- Explicit serialized E2E selection. Protected native specs imply protection. -/
  serializedE2E : Bool := false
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
`managerContextsReserved` (`≥ M`), per-endpoint queue bounds `(Q, N, Kc)` checked at
64-bit width for subscriber slots, and bounded per-context stacks and control records. -/
structure ReceiverEnvelope where
  /-- Stable subscriber receiver identity. -/
  receiver : Nat := 0
  /-- Active publisher slots A and retired capacity E. -/
  activeEndpoints : Nat := 0
  /-- Reserved retired-connection capacity. -/
  extraEndpoints : Nat := 0
  /-- Submission entries installed across all S slots. -/
  subStorage : Nat := 0
  /-- Separate completion entries reserved across all S slots. -/
  retStorage : Nat := 0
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
  /-- Uniform `(Q, N, Kc)`. Referenced slots require bounds even at H = 0. -/
  queueBounds : Option (Nat × Nat × Nat) := none
  /-- Bounded per-context stacks summed across receivers are reserved and accounted. -/
  contextStacksBounded : Bool
  /-- Bounded per-context control records summed across receivers are reserved and accounted. -/
  controlRecordsBounded : Bool
  deriving DecidableEq, Repr

/-- One checked envelope per subscriber receiver. Sharing a receiver shares its H. -/
structure SetupEnvelope extends ReceiverEnvelope where
  /-- Other receivers with independent reservations in the same finite envelope. -/
  additional : List ReceiverEnvelope := []
  deriving DecidableEq, Repr

/-- Receiver table used for both coverage and capacity checks. -/
def SetupEnvelope.receivers (env : SetupEnvelope) : List ReceiverEnvelope :=
  env.toReceiverEnvelope :: env.additional

/-- Exact permanent context count across all subscriber receivers. We sum in Nat
before checking representability, so no partial sum can wrap before the check. -/
def SetupEnvelope.execContextsReserved (env : SetupEnvelope) : Nat :=
  (env.receivers.map fun e => e.returnContextsReserved + e.managerContextsReserved).sum

/-- Checked constructor for a manager-only zero-budget (`H = 0`) receiver envelope
(`req~ssr-binding-iceoryx2-zero-budget-setup~2`,
`req~ssr-binding-iceoryx2-zero-budget-no-request-flags~2`): reserves zero owner rows,
zero request flags, and zero return contexts while reserving `endpointsS` endpoint records
and `managerBound` manager contexts. -/
def zeroHManagerEnvelope (endpointsS managerBound : Nat)
    (queueBounds : Option (Nat × Nat × Nat) := none) : SetupEnvelope :=
  { activeEndpoints := endpointsS
    subStorage := endpointsS * (queueBounds.getD (0, 0, 0)).1
    retStorage := endpointsS * (queueBounds.getD (0, 0, 0)).2.2
    aggregateH := 0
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
def checkTiming (d : RouteDeclaration) (bq : BindingQosCapability)
    (eff : EffectiveQos) : Option ProfileDiagnosis :=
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

/-- Native protection follows from the declared composition, never an endpoint override. -/
def RouteDeclaration.isE2E (d : RouteDeclaration) : Bool :=
  match d.payloadSpec with
  | some (.protectedNativeTopic ..) | some (.protectedNativeResponse ..) => true
  | _ => d.serializedE2E

/-- Topic, notification and RPC server request detectors exist only at receive endpoints. -/
def RouteDeclaration.detector (d : RouteDeclaration) : Bool :=
  d.direction.hasReceiver && d.isE2E && d.qos.role != .rpcResponse

/-- The conflict within one declaration applies in every direction. Only detector
checks restrict the reported endpoints to receivers. Preserve both sets of failures
when they coexist, with stable endpoint ordering independent of peer order. -/
def checkDetector (ds : List RouteDeclaration) (route : Nat) : Option ProfileDiagnosis :=
  let peers := ds.filter fun d => d.route.number == route
  let keys := fun (bad : RouteDeclaration → Bool) =>
    ((peers.filter bad).map RouteDeclaration.endpoint).mergeSort (· ≤ ·)
  let both := keys fun d => d.qos.eventOnly && d.qos.deadlineNs.isSome
  let events := keys fun d => d.direction.hasReceiver && d.qos.eventOnly
  let missing := keys fun d => d.direction.hasReceiver && d.qos.deadlineNs.isNone
  if peers.any (·.detector) && (!events.isEmpty || !missing.isEmpty) then
    let why := if both.isEmpty then ProfileSetting.detectorDeadline events missing
               else .deadlineAndDetector both events missing
    some ⟨route, .invalidArgument, why⟩
  else if !both.isEmpty then some ⟨route, .invalidArgument, .deadlineAndEventOnly both⟩
  else none

/-- Binding service capability for the actual resolved declaration. -/
def checkService (route : Nat) (q : EffectiveQos) (bq : BindingQosCapability) :
    Option ProfileDiagnosis :=
  if !bq.reliabilities.contains q.reliability then
    some ⟨route, .invalidArgument, .reliabilityUnsupported⟩
  else if q.history.getD 0 > bq.maxHistory then
    some ⟨route, .invalidArgument, .historyUnsupported (q.history.getD 0)⟩
  else none

/-- Check one endpoint against the same effective values used for binding preparation. -/
def checkEndpoint (d : RouteDeclaration) (bq : BindingQosCapability) (q : EffectiveQos) :
    Option ProfileDiagnosis :=
  (checkDetector [d] d.route.number).orElse fun _ =>
    (checkTiming d bq q).orElse fun _ => checkService d.route.number q bq

/-- Standalone endpoint QoS check. Detector duties inspect only explicit declarations. -/
def checkRouteQos (d : RouteDeclaration) (bq : BindingQosCapability)
    (defaults : QosDefaults := {}) : Option ProfileDiagnosis :=
  checkEndpoint d bq (resolveQos d.qos defaults)

/-- Resolve the neutral default to the effective policy. A preselected extension
must agree with the declared or defaulted profile setting. -/
def applyOverflowToRoute (r : Route) (effOv : ProfileOverflow) :
    Except ProfileDiagnosis Route :=
  let target := effOv.toCore
  if r.policy == .refuse then .ok { r with policy := target }
  else if r.policy == target then .ok r
  else .error ⟨r.number, .invalidArgument, .core .overflow⟩

/-- Check the selected and requested policies, including fanout and eviction semantics. -/
def checkOverflowCapability (r : Route) (c : Capability) (effOv : ProfileOverflow) :
    Option ProfileDiagnosis :=
  if overflowAdmissible r c && r.policy == effOv.toCore then none
  else some ⟨r.number, .invalidArgument, .core .overflow⟩

/-- Shared properties of a route number. Depth, deadline, priority and direction are local. -/
structure RouteForm where
  /-- Endpoint address pair. -/
  addresses : Uri × Option Uri
  /-- Wire, including native layout, size and alignment. -/
  wire : Wire
  /-- Protection and traffic role. -/
  protection : Bool × RouteRole
  /-- Encoding, family, metadata format and layout. -/
  metadata : Nat × Nat × Nat × Nat
  /-- Effective extents and route bound. -/
  shape : Extents × Nat × Nat
  deriving DecidableEq

/-- A declaration with its single normalization result. Failed results prevent admission. -/
structure Prepared where
  /-- Original endpoint. -/
  input : RouteDeclaration
  /-- Binding policy including timeout. -/
  qos : EffectiveQos
  /-- Normalized route, payload spec and sender minimum, or a named refusal. -/
  payload : Except ProfileDiagnosis NormalizedPayload

/-- Normalize policy, role and payload before checking and retaining the operational route. -/
def prepareDeclaration (d : RouteDeclaration) (defaults : QosDefaults) : Prepared :=
  let q := resolveQos d.qos defaults
  let result : Except ProfileDiagnosis NormalizedPayload := do
    if q.overflow == .boundedWait 0 then
      throw ⟨d.route.number, .invalidArgument, .zeroWaitTimeout⟩
    if d.serializedE2E && d.route.wire != .serialized then
      throw ⟨d.route.number, .invalidArgument, .payloadConflict "serialized_e2e_wire"⟩
    let r ← applyOverflowToRoute d.route q.overflow
    normalizePayload d.direction r d.senderMin d.payloadSpec (some q.role)
  ⟨d, q, result⟩

/-- Route-wide agreement key derived from the operational descriptor. -/
def Prepared.form (p : Prepared) : Option RouteForm :=
  p.payload.toOption.map fun n =>
    let r := n.route
    ⟨(r.source, r.sink), r.wire, (p.input.isE2E, p.qos.role),
      (r.encoding, r.family, r.metadataFormat, r.metadataLayout),
      (r.effectiveExtents, r.maxBytes, r.alignment)⟩

/-- Only executable, admitted policies and directionally sufficient payloads can run. -/
def checkPrepared (p : Prepared) (c : Capability) (bindingMin : Option Nat) :
    Option ProfileDiagnosis :=
  match p.payload with
  | .error diag => some diag
  | .ok n =>
    (checkOverflowCapability n.route c p.qos.overflow).orElse fun _ =>
      match failedSpecMinimum p.input.direction n.route c n.spec bindingMin with
      | some m => some ⟨p.input.route.number, .invalidArgument, .receiveMinimum m⟩
      | none => (setup n.route c).map fun diag => ⟨diag.route, diag.code, .core diag.setting⟩

/-- Standalone view of the same preparation used by transport admission. -/
def checkSingleDeclaration (d : RouteDeclaration) (c : Capability)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  checkPrepared (prepareDeclaration d defaults) c bindingMin

/-- Compare both the full setting (including timeout) and the actual policy.
For a failed preparation retain the input selection for conflict diagnostics. -/
def Prepared.overflowKey (p : Prepared) : ProfileOverflow × Overflow :=
  (p.qos.overflow, match p.payload with
    | .ok n => n.route.policy
    | .error _ => p.input.route.policy)

/-- Compare all shared settings for each stable route identity. -/
def checkPlanConflicts : List Prepared → Option ProfileDiagnosis
  | [] => none
  | p :: rest =>
    let num := p.input.route.number
    let same := rest.filter fun o => o.input.route.number == num
    if same.any (·.qos.reliability != p.qos.reliability) then
      some ⟨num, .invalidArgument, .reliabilityConflict⟩
    else if same.any (·.overflowKey != p.overflowKey) then
      some ⟨num, .invalidArgument, .overflowConflict⟩
    else if same.any (·.qos.history != p.qos.history) then
      some ⟨num, .invalidArgument, .historyConflict⟩
    else if same.any (·.form != p.form) then
      some ⟨num, .invalidArgument, .payloadConflict "route_form"⟩
    else checkPlanConflicts rest

/-- Compare normalized forms independently of per-endpoint validation. -/
def checkDeclarationConflicts (decls : List RouteDeclaration) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  checkPlanConflicts (decls.map (prepareDeclaration · defaults))

/-- Check finite setup-envelope reservations (`setup-envelope.adoc`):
1. Validate 64-bit checked arithmetic across inputs, reserved counts, indices, `H + S`,
   `H + M`, `S * H`, `2 * H + 1` producer-word states, and applicable queue products,
   naming overflow separately via `.setupEnvelopeOverflow`.
2. At `H = 0`, enforce exactly zero return contexts and zero request flags while
   permitting manager contexts.
3. Verify each reservation lower bound and stack/control-record bound. A receiver with endpoint
   slots (`S > 0`) needs a positive manager bound (`S` per slot, or an admitted `M ≥ 1`), so the
   manager-context reservation is never discharged vacuously at zero
   (`req~ssr-binding-iceoryx2-exec-contexts-reserved~2`). -/
def checkReservations (env : ReceiverEnvelope) : Option ProfileDiagnosis :=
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
  else if env.endpointsS != 0 && env.managerBound == 0 then
    some ⟨0, .failedPrecondition, .setupEnvelope "manager_bound"⟩
  else if env.managerContextsReserved < env.managerBound then
    some ⟨0, .failedPrecondition, .setupEnvelope "manager_contexts"⟩
  else if !env.contextStacksBounded then
    some ⟨0, .failedPrecondition, .setupEnvelope "context_stacks"⟩
  else if !env.controlRecordsBounded then
    some ⟨0, .failedPrecondition, .setupEnvelope "control_records"⟩
  else
    none

/-- Stable subscriber slots include both the active and the retired endpoints. -/
def endpointsFit (h s a e : Nat) : Bool :=
  s == a + e && 2 * h ≤ e && (h == 0 || a > 0)

/-- Uniform independent return queues, with the exact separate installed reservations. -/
def queuesFit (s q n kc sub ret : Nat) : Bool :=
  q > 0 && n > 0 && n ≤ kc && s * q ≤ sub && s * kc ≤ ret

/-- A zero-budget manager row can stand alone. Coverage separately requires endpoint slots and
bounds on every subscriber row that a receive declaration names, including zero-budget rows. -/
def ReceiverEnvelope.queuesReserved (e : ReceiverEnvelope) : Bool :=
  match e.queueBounds with
  | none => e.aggregateH == 0
  | some (q, n, kc) => queuesFit e.endpointsS q n kc e.subStorage e.retStorage

/-- Width checks precede the corresponding capacity checks. -/
def checkReceiver (e : ReceiverEnvelope) : Option ProfileDiagnosis :=
  (checkReservations e).orElse fun _ =>
    if e.activeEndpoints + e.extraEndpoints ≥ u64Limit ||
        e.subStorage ≥ u64Limit || e.retStorage ≥ u64Limit then
      some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "receiver_storage"⟩
    else if !endpointsFit e.aggregateH e.endpointsS e.activeEndpoints e.extraEndpoints then
      some ⟨0, .failedPrecondition, .setupEnvelope "active_retired_endpoints"⟩
    else if !e.queuesReserved then
      some ⟨0, .failedPrecondition, .setupEnvelope "independent_return_queues"⟩
    else none

/-- Check each receiver and their combined reservations before accepting the table. -/
def checkSetupEnvelope (env : SetupEnvelope) : Option ProfileDiagnosis :=
  (env.receivers.findSome? checkReceiver).orElse fun _ =>
    if env.execContextsReserved ≥ u64Limit then
      some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "context_sum"⟩
    else if (env.receivers.map ReceiverEnvelope.receiver).Nodup then none
    else some ⟨0, .failedPrecondition, .setupEnvelope "duplicate_receiver"⟩

/-- Every receive declaration names a subscriber whose row can actually serve it. The row has
endpoint slots with at least one active publisher slot, carries its `Q`, `N` and `Kc` bounds, and
its per-connection submission capacity `Q` supports the route's declared depth
(`req~binding-iceoryx2-service-depth-created~2`,
`def~binding-iceoryx2-service-depth-compatibility~1`). A row without endpoint slots covers no
receive route, so an all-zero envelope cannot stand for a live one. The envelope check validates
the bounds and both storage products for each row. -/
def checkCoverage (d : RouteDeclaration) (env : SetupEnvelope) : Option ProfileDiagnosis :=
  if !d.direction.hasReceiver then none
  else if !env.receivers.any (·.receiver == d.receiver) then
    some ⟨d.route.number, .failedPrecondition, .setupEnvelope "missing_receiver"⟩
  else if env.receivers.any fun e =>
      e.receiver == d.receiver && (e.endpointsS == 0 || e.activeEndpoints == 0) then
    some ⟨d.route.number, .failedPrecondition, .setupEnvelope "endpoint_slots"⟩
  else if env.receivers.any fun e => e.receiver == d.receiver && e.queueBounds.isNone then
    some ⟨d.route.number, .failedPrecondition, .setupEnvelope "independent_return_queues"⟩
  else if env.receivers.any fun e =>
      e.receiver == d.receiver && e.queueBounds.any (fun q => q.1 < d.route.depth) then
    some ⟨d.route.number, .failedPrecondition, .setupEnvelope "queue_depth"⟩
  else none

/-- Check external runtime and physical-resource composition obligations. -/
def checkExternalEvidence (ext : ExternalSetupEvidence) : Option ProfileDiagnosis :=
  if !ext.runtimeModeAdmitted then
    some ⟨0, .failedPrecondition, .externalObligation "runtime_mode_admission"⟩
  else if !ext.externalResourcesProvisioned then
    some ⟨0, .failedPrecondition, .externalObligation "external_physical_resources"⟩
  else
    none

/-- Check the normalized plan, collecting detector errors by route before applying defaults.
The same plan is retained on success. -/
def checkPlan (plan : List Prepared) (c : Capability) (bq : BindingQosCapability)
    (env : SetupEnvelope) (ext : ExternalSetupEvidence) (bindingMin : Option Nat) :
    Option ProfileDiagnosis :=
  let ds := plan.map Prepared.input
  let detector := ds.findSome? fun d => checkDetector ds d.route.number
  let single := plan.findSome? fun p =>
    (checkEndpoint p.input bq p.qos).orElse fun _ =>
      (checkPrepared p c bindingMin).orElse fun _ => checkCoverage p.input env
  detector.orElse fun _ =>
    single.orElse fun _ =>
      (checkPlanConflicts plan).orElse fun _ =>
        (checkSetupEnvelope env).orElse fun _ => checkExternalEvidence ext

/-- Validate all endpoints, shared forms, receiver reservations and external obligations. -/
def setupTransportProfile (decls : List RouteDeclaration) (c : Capability)
    (bq : BindingQosCapability) (env : SetupEnvelope) (ext : ExternalSetupEvidence)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Option ProfileDiagnosis :=
  checkPlan (decls.map (prepareDeclaration · defaults)) c bq env ext bindingMin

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
  /-- Normalized operational routes, preserving declaration order. -/
  plan : List Prepared
  /-- Inputs and operational projections cannot diverge. -/
  prepared : plan = declarations.map (prepareDeclaration · defaults)
  /-- Dependent proof that full integrated transport setup succeeded with zero refusals. -/
  admitted :
    checkPlan plan capability bindingQos envelope external bindingMin = none

/-- Admit an integrated transport setup only when every route, QoS rule, multi-route
conflict check, finite setup envelope, and external obligation passes. -/
def admitIntegratedSetup (decls : List RouteDeclaration) (c : Capability)
    (bq : BindingQosCapability) (env : SetupEnvelope) (ext : ExternalSetupEvidence)
    (bindingMin : Option Nat := none) (defaults : QosDefaults := {}) :
    Except ProfileDiagnosis IntegratedSetupHandle :=
  let plan := decls.map (prepareDeclaration · defaults)
  match h : checkPlan plan c bq env ext bindingMin with
  | some diag => .error diag
  | none => .ok ⟨decls, c, bq, env, ext, bindingMin, defaults, plan, rfl, h⟩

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
