# Transport from validation to release

This chapter uses the sealed up-spec tree
`1563402e7290b88b8e19908e86b6adb57441df1e` (v0.5.0). Start with the
[executable rules](../UPProtocol/Spec/Transport.lean),
[proofs](../UPProtocol/Thm/Transport.lean),
[worked traces](../UPProtocol/Examples/Transport.lean), and the Profile Layer
[profile transport specs](../UPProtocol/Spec/Profile.lean),
[profile proofs](../UPProtocol/Thm/Profile.lean), and
[profile traces](../UPProtocol/Examples/Profile.lean).
Import `UPProtocol.Spec.Transport` to evaluate the model. Run `./scripts/verify.sh` from the
Lean project root to build the traces and audit theorem dependencies. A `#guard` checks one
calculation. A theorem covers its stated premises. Neither establishes SDK conformance.

## Classic delivery and binding projections

Follow the [validation and listener traces](../UPProtocol/Examples/Transport.lean#L37).
[Message.valid](../UPProtocol/Spec/Transport/Message.lean#L239) distinguishes absent payload
from present empty bytes. The encoding must agree with presence. Raw `commstatus` is modeled
as `Option Int32`, preserving negative and unrecognized signed values verbatim across MQTT 5
and CloudEvents while `providerReply` requires a canonical `UCode` (`0..16`).
[Classic.gate](../UPProtocol/Spec/Transport/Classic.lean#L147) checks validation before any
earlier contractual destination refusal (`rejectMissingRemoteSink`), intrinsic mapping domain,
authority and negotiated limits. Without an earlier contractual refusal, sinkless or
local-authority-sink remote D2D MQTT messages fail with `.domain` (`OutOfRange`) rather than
`InvalidArgument` or local-authority substitution.
A successful asynchronous completion establishes handover. An error can follow exposure.
Pull scans in arrival order. Unregistration waits for other running invocations; the caller
can finish its own callback after successful unregistration.

The [binding vectors](../UPProtocol/Examples/Transport.lean#L91) check signed CloudEvents
limits, content type, MQTT 5 User Properties (preserving the three-way distinction among
absent `none`, explicit empty `some ""`, and non-empty strings for `token` and `traceparent`),
TTL conversion and resubscription. Zenoh uses one buffer with version byte 1 followed
immediately by the protobuf attributes. The 40-byte framing fixture tests framing in both
directions using a supplied codec. Classic iceoryx2 derives the method name from the sink.
Its shared-memory type and release evidence comes from the deployment. Authentication,
complete protobuf codecs, discovery, broker operation and QoS scheduling remain external
inputs.

## Ownership, crossings and teardown

A [route handle](../UPProtocol/Spec/Transport/Routes.lean#L289) carries setup evidence.
Owned native routes use `size` (not `maxBytes`) as their `producibleExtent`, and zero-size
native routes require `zeroLength = true` at setup.
The [copy adapter](../UPProtocol/Spec/Transport/Adapter.lean#L127) preserves the source on
local refusal. This implementation consumes the source on crossing, ends a lost downstream
copy and reports the original downstream outcome. The
[Owned traces](../UPProtocol/Examples/Transport.lean#L174) distinguish this choice from a
lost acknowledgement on direct send, which can expose a copy while permitting a retry.
[consume_once](../UPProtocol/Thm/Transport/Custody.lean#L183) bounds the number of successes
on the same handle. Releasing a frame ends its read authority; `Owned.revoke` and
`Owned.completeDeferred` separate read revocation from deferred physical cleanup.

In the [loan traces](../UPProtocol/Examples/Transport.lean#L307), recording one byte in an
eight-byte grant leaves seven bytes to initialize or surrender. Shortening transfers the
suffix to the binding, which zeroes it here. `send_initialized` covers every writable index.
Fixed sizing requires the recorded present length to equal the request even on a rounded
grant. A 64-byte grant can carry a 48-byte request recorded as 48.
[submit](../UPProtocol/Spec/Transport/ZeroCopy.lean#L232) exposes only the logical body.
Before exposure, link failure frees the grant for reuse on the same open route.

A pool binds its route and capability. Generations are unbounded, with an epoch and tag
projection. Logical byte addresses pair a route arena with a relative offset. Logical offsets
start one stride in, so they are not zero-based byte offsets. `physicalByte` subtracts the
leading stride and adds the backing base, and `physical_in_backing` shows that every mapped
byte lies in the admitted backing. A concrete
embedding must allocate disjoint arenas and avoid reusing a live identity. A stale route
fails lookup. An unknown receiver on an open route gives `InvalidArgument`.
Pending cleanup and each remaining receiver ticket keep backing pinned through close.

[raw_history_pins](../UPProtocol/Thm/Transport/ZeroCopy.lean#L456) preserves the borrowed
callback invariant through raw events.
[callback_progress](../UPProtocol/Thm/Transport/ZeroCopy.lean#L196)
proves that a running borrowed return commits and moves its ticket to pending.
`history_consistent` covers the full ledger on checked `advance`. Inspect `outcome` to distinguish
a rejected successor from an unchanged state. `cooperative_schedule` supplies one cleanup
sequence under its premises. Fairness and real memory isolation require separate evidence.

## Physical samples, metadata and Profile Layer bindings

The binding first validates the physical envelope. Only metadata bytes and the verified
physical length cross the
[transfer boundary](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L59).
The selected format requires explicit payload presence and wire, family and layout identifiers.
[admission](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L131) checks decoding, required
fields, physical presence, route compatibility and filters in that order. A failed decision
cannot yield a payload view. The decoder is external. Counts identify the binding or the
element.

The [LoLa traces](../UPProtocol/Examples/Transport.lean#L433) exercise the 24-byte header,
alignment, UTF-8 hints, whole-sample retention and later delivery. Receive and revisit use
the same setup. Hints can steer retention. Metadata determines the delivered addresses.
The neutral profile allows shortening.
[rust_length](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L39)
ties Rust emission to the acquired request, including the distinction between absent and
empty, and
[setup_enforces_return_covers_owners](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L51)
enforces `ownerLimit ≤ returnLimit` on Profile LoLa setup.

The [iceoryx2 neutral header traces](../UPProtocol/Examples/Transport.lean#L477) use a
40-byte native-order header. Neutral `Iceoryx2.Limits` accepts arbitrarily long aligned
metadata-to-payload gaps unless `enclosingMax` is explicitly configured; Profile Layer
`profileLimits` installs `enclosingMax = some (M + P + A - 1)` and `metadataRequired = true`,
and `grantTransmit`/`writeTransmit`/`publishTransmit` fix layout at grant time, construct the
full `L`-byte region, and atomically consume the `ZeroCopy.Pool` writer slot on publication.
[configure](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L268) checks uniform queue
storage for S endpoints, submission capacity Q, publisher slots N and completion capacity
Kc ≥ N, with 64-bit bounds on the modeled arithmetic, while
[provisionEndpoints](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L314) enforces
`S = A + E` (`A` active, `E ≥ 2 * H` vacant reserve), retained per-route owner budgets within
shared `H`, exact duplicate-route reporting, and exact queue-envelope failure diagnostics.
Endpoint memory mappings, allocator overhead, activation resources, ABI and the release pin
for iceoryx2 0.9.3 require external evidence.

T debits H (and any configured route budget) before reservation and pins the endpoint before
removing the queue head.
[receiveHead](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L719) checks the route's
retained owner budget before popping, binds the route debit to the cell until repayment, and
assumes the supplied frame lookup is immutable for the sample identity. A refusal counts once
and publishes READY with the pin, route debit and credit intact. The lower-level `pop` event
models custody alone. The worker commits the return, releases producer authority, disarms,
removes the pin and publishes DONE in separate steps. Collection frees a publisher position.
The 32-bit tally wraps independently of the tenure. Histories record observations outside the
finite queues.

[grantee_commit_succeeds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L685) proves
the checked commit updates both records given real lookups, matching tenure and grant, and a
valid bank (deriving completion room directly from `valid b`). `commit_valid` proves
preservation before the final check. Raw proposal histories preserve
[repayment uniqueness](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L780),
[queue bounds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L855), active endpoint
ceiling `A`, per-route owner budgets, and
[per-incarnation occupancy](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L1505).
`history_valid` covers the full checked machine. These are atomic interleaving results.
They assume the stated visibility of events and do not establish eventual scheduling.

## SOME/IP

Follow the [wire traces](../UPProtocol/Examples/Transport.lean#L508) for one deployed address.
[deploy](../UPProtocol/Spec/Transport/Correlation.lean#L315) checks actual delivery support,
an explicit RPC reuse boundary and identifier tables. Answer affinity selects association.
The deployed direct identifier joins any sibling uses supplied by the deployment before
collision checks. Request preparation requires a checked deployment. The lower-level `assign`
operation isolates session choice: row-6 holds and exclusions (`row6Blocked`) precede row-7
peer/connection unavailability, which precedes assignment-only serialization
(`assignedUnsettled`). A held candidate blocks the call without skipping.

The first four bytes identify an SD candidate before application framing. The SD header
precedes the stack's remaining checks. Only an admitted subscription NACK is counted.
Stack checks, reassembly, association identity, monotonic observations of Unix time and
transfer outcomes are inputs. Inbound Publish always omits the sink. Event priority defaults
to CS1 and request priority to CS4. Notification requires peer availability and subscription
before session advance. Publish permits zero subscribers.

Each activation fixes a deadline and retains its prepared `Contract`; reverse responses check
contract identity, incoming expiry uses the stored contract's `expiry`, and forward answers
check matchability / lost association before contract mismatch.
[unregisterPush](../UPProtocol/Spec/Transport/Translator.lean#L61) preserves committed `owed`
push invocations until dispatched or expired and waits for other running calls while exempting
the reentrant caller. `retry_claims` demonstrates two live attempts for one UUID.
`cycle_counterexample` demonstrates aliasing after an explicitly chosen cycle restart with lost
sequence state. [settleRequest](../UPProtocol/Spec/Transport/Translator.lean#L301) and `tick`
both drain a pending FW11 offer through actual delivery. A full FIFO gives one counted
failure. [timeout_not_retried](../UPProtocol/Thm/Transport/SomeIp.lean#L319) proves that a
second offer for that tenure leaves the resulting service unchanged.

## Binding edge cases and specification dispositions

Paths below are relative to `up-l1/` unless a safety prefix is specified. Each Lean module
header also lists exact `oft-sid` references:

- **UnregisterListener invalid vs absent filters** — `utransport.adoc` scopes `NotFound` to valid
  filter pairs (`dsn~utransport-unregisterlistener-error-notfound~2`). Invalid filter pairs always
  yield `InvalidArgument`, never `NotFound`; see
  [invalid_unknown_overlap and valid_unknown](../UPProtocol/Thm/Transport/Classic.lean#L152).
- **MQTT 5 three-way string presence** — `up-l1/bindings/mqtt_5.adoc` preserves explicit empty
  `token` and `traceparent` as distinct from absent fields (`none` vs `some ""` vs `some s`).
  See [empty_string_preserved and mqtt_strings](../UPProtocol/Thm/Transport/Classic.lean#L297).
- **SOME/IP reconnect claim at equality** — `up-l1/bindings/someip/reverse-entry-lifecycle.adoc`
  permits a reconnect claim at equality under cycle or bound D. Expiry requires a strictly later
  observation.
- **iceoryx2 pre-pop debit rollback** — Under `safety/requirements/up-rust/up-l1/bindings/iceoryx2/`,
  `pre-pop-and-drop-publication.adoc` debits H first. An empty pop rolls back without DONE.
- **CloudEvents explicit zero TTL** — `up-l1/bindings/cloudevents.adoc` preserves explicit zero
  TTL when known. An implicit proto3 zero maps to omission.
- **MQTT 5 sinkless Publish** — `up-l1/bindings/mqtt_5.adoc` conditions formatting on presence. A
  sinkless Publish omits property 4.
- **iceoryx2 method resource zero** — `up-l1/bindings/iceoryx2.adoc` uses source resource zero for
  a specific method.
- **Owned unsupported direct call on missing route** — `up-l1/utransport-owned/receive-and-teardown.adoc`
  leaves unsupported direct calls on missing routes outside mandatory status rules. This binding
  uses `Unimplemented`; the Library checks missing routes first.
- **LoLa envelope checks** — `up-l1/bindings/lola/routing-hints-and-general-rules.adoc` requires
  envelope checks independently of steering. A short header always fails.

## Selected source anchors

- `basics/uattributes.adoc:830` · `def~umessage-send-validation-set~2`
- `up-l1/utransport.adoc:271` · `dsn~utransport-send-refusal-order~1`
- `up-l1/bindings/common.adoc:94` · `req~binding-lending-initialized-extent~2`
- `up-l1/bindings/zerocopy.adoc:732` · `req~binding-lending-loan-surrendered-zeroed~1`
- `up-l1/bindings/zenoh.adoc:66` · `dsn~up-transport-zenoh-attributes-version-order~2`
- `up-l1/bindings/someip/uuids.adoc:642` · `dsn~up-transport-someip-boundary-missing-refused~1`
- `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc:449`
  · `req~ssr-metadata-checks-ordered~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc:166`
  · `req~ssr-binding-iceoryx2-completion-queue-bound~1`

## Codec, binding, and route invariants

* Codecs return a typed `CodecFailure`. Every wrapper reports its exact status:
  `ResourceExhausted` for a failed allocation, `OutOfRange` for a codec-reported overflow and
  `InvalidArgument` otherwise. This follows the serialized wire map.
* `typedSend` and Zero-Copy `encode` check route ownership (`routeKnown`) before
  checking the size or calling the codec. `exact_oversize` requires a known open route.
* `releaseSender` is a route-checked sender release that can be used once, copies
  nothing and works after a refused send (`sender_release_final`). On success, `send`
  disposes of the sender as a Library step.
* `replacePayload` is a client step. `borrowed_stable` shows that every history of
  binding control steps leaves a borrowed receiver block unchanged, including a self-close.
* `settle` and `endOffer` take the generated offer's outcome as a separate argument.
  `timeout_incoming_counts` counts expiry once, adds exactly one failure count for a failed
  offer, and never retries.
* Each attempt keeps the `Contract` it was prepared under. A different contract
  cannot claim it (`alternate_contract_refused`).
* `deploy` takes a `Declared` record: the promises, the forwarding route inventory
  and the admitted encodings. Setup errors name the affected scope. Express affinity with a
  conflicting explicit reuse boundary is rejected.
* Zenoh maps the effective priority, so an unspecified priority becomes `DATA_LOW`
  like CS1. The attachment keeps the original metadata.
* `mqttDomain` is shared by the gate and `mqtt`. A concrete authority with `+`, `#`,
  `/` or NUL is OutOfRange with no handover (`dsn~up-transport-mqtt5-segment-authority-value~2`).
* Setup refuses a path whose Library subset names an unproducible index
  (`requiredExtent`). `admitted_realizable` proves every selected path can run.
* `encodeAttempt` gives a serialized encoder exactly the requested span. Overflow is
  OutOfRange, with one return and no publication (`req~sdk-lending-encoder-region-bound~1`).
* The association registry is kept independently of request success. Restart fences
  every registered association (`restart_fences`).
* `sendEventCtx` returns a singleton delivery context for a Notification. Delayed
  subscription state does not establish absence
  (`dsn~up-transport-someip-result-row7-unavailable~3`).
* Registrations carry generations. Unregistration cancels queued work of the ending
  generation and waits only for its other running calls (`unregister_cancels`,
  `no_start_after`, `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`).

## Additional transport and profile checks

See [neutral transport checks](../UPProtocol/Examples/Transport.lean) and
[profile transport checks](../UPProtocol/Examples/Profile.lean) for executable
machine-checked scenarios covering:

* MQTT 5 three-way presence (`none` / `some ""` / `some s`) for `token`
  and `traceparent` (`empty_string_preserved`, `mqtt_string_three_way_round_trip`).
* Remote D2D MQTT returning `OutOfRange` without local-authority substitution on
  sinkless or local-authority-sink messages unless an earlier contractual refusal is enabled.
* `Message.status : Option Int32` preserving negative and non-canonical `commstatus`
  values across MQTT 5 and CloudEvents (`raw_status_representable`,
  `canonical_status_round_trip`).
* SOME/IP translator push unregistration (`unregisterPush`) preserving committed `owed`
  invocations until dispatched or expired and waiting for other running calls.
* SOME/IP reverse response validating `e.draft.contract == c` and timeout/RV10 using
  the stored contract's `expiry`.
* SOME/IP `forward` checking matchability / lost association before contract mismatch.
* SOME/IP `assign` separating `row6Blocked` from `assignedUnsettled` so row 7
  `Unavailable` is never masked by assignment-only serialization.
* Profile `iceoryx2` `grantTransmit`/`writeTransmit`/`publishTransmit` fixing layout at grant
  time, validating metadata/attributes/presence/length, building the full `L`-byte region, and
  atomically consuming the `ZeroCopy.Pool` writer slot.
* Profile LoLa setup enforcing `ownerLimit ≤ returnLimit`.
* Profile Owned setup enforcing `receiverLimit ≤ returnLimit` and separating
  read revocation (`Owned.revoke`) from deferred physical cleanup (`Owned.completeDeferred`).
* Profile ReturnBank enforcing `S = A + E` with vacant reserves and active ceiling `A`,
  retaining and enforcing per-route owner budgets at `.debit` and `receiveHead`, reporting the
  actual repeated route via `firstDuplicate`, and preserving exact `EnvelopeFailure` diagnostics.
* Owned native routes using `size` as `producibleExtent`.
* Zero-size native routes requiring `zeroLength`; Profile routes enforcing
  numeric `senderMin` and binding `ProfileHandle.core.route = effectiveRoute ...` dependently.
* Neutral `Iceoryx2.Limits` accepting long aligned gaps while Profile `profileLimits`
  enforces `enclosingMax = some (M + P + A - 1)` and `metadataRequired = true`.
* `dsn~up-transport-someip-result-row7-unavailable~3` and `dsn~up-transport-someip-results~3`:
  Row 7 for an RpcResponse depends only on the selected entry's stored client connection;
  when `Runtime.closedClients` names it, the claim returns `Unavailable`, counts one refused
  response and leaves the entry unchanged (`reverse_client_present`,
  `reverse_refusal_unchanged`).
* `dsn~up-transport-someip-commstatus-mapping~2` matching `reverseWire`: an absent status is
  `Ok` and mapping happens only after the pre-transfer checks.
* `req~binding-lending-handoff-waits-binding-fact~2` matching `ready`, which checks only the
  binding's complement indices.
* `req~sdk-owned-frame-pull-admitted-frame-delivered~1`: `Owned.pullFirstAdmitted`
  models FIFO pull scanning, releasing rejected frames once and ending with the first admitted
  frame as its frame outcome (`pull_admitted_delivered`,
  `pull_skips_rejected_delivers_first_admitted`).
* SOME/IP-SD shared-target late Ack exception (`up-l3/usubscription/v4/someip-sd.adoc`):
  `SomeIp.sdLateAckDecision` attributes a late Ack to its originating request alone and emits
  zero stops when another subscribed request still uses the target
  (`sd_late_ack_shared_target_no_stop`, `sd_late_ack_unshared_target_emits_one_stop`).
* Every transport SID and `path:line` citation resolves identically in
  `1563402e7290b88b8e19908e86b6adb57441df1e`.
