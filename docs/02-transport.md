# Transport from validation to release

This chapter uses the Stage 5 sealed up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba` (v0.6.0). Start with the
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

Follow the [validation and listener traces](../UPProtocol/Examples/Transport.lean#L35).
[Message.valid](../UPProtocol/Spec/Transport/Message.lean#L273) distinguishes absent payload
from present empty bytes. The encoding must agree with presence. Raw `commstatus` is modeled
as `Option Int32`, preserving negative and unrecognized signed values verbatim across MQTT 5
and CloudEvents while `providerReply` requires a canonical `UCode` (`0..16`).
[Classic.gate](../UPProtocol/Spec/Transport/Classic.lean#L298) checks validation before any
earlier contractual destination refusal (`rejectMissingRemoteSink`), intrinsic mapping domain,
authority and negotiated limits. Without an earlier contractual refusal, sinkless or
local-authority-sink remote D2D MQTT messages fail with `.domain` (`OutOfRange`) rather than
`InvalidArgument` or local-authority substitution. The MQTT 5 intrinsic domain also covers the
whole PUBLISH (`dsn~up-transport-mqtt5-attributes-mapping~6`): every mapped UTF-8 string, the
Topic Name and Content Type must be at most 65,535 encoded bytes without `U+0000`, and the
Remaining Length must not exceed 268,435,455 (`mqttWireOk`, `mqtt_wire_limits_out_of_range`,
`mqtt_packet_wire_ok`). A smaller broker-negotiated limit stays in-domain and fails at step 4.
Host substitution is never exempted by the send path: every emitted address that needs it
(source, sink and method-only request names on `mqttLocal`, `mqttRemote`, Zenoh and the
iceoryx2 service name) must use the checked host name (`substitutedAddresses`,
`substitutionOk`, `hostNameOk`). `gate`, `mqtt`, `zenoh` and the `Option`-valued `serviceName`
refuse instead of emitting an empty segment (`emitted_segment_nonempty`,
`missing_host_refused`), and `configure` refuses a segmented mapping without a host
(`configured_host_nonempty`). Remote D2D eligibility is judged on the original sink before any
substitution. Omitted-sink matching (`localName`) stays optional (`gate_ignores_local_name`).
A successful asynchronous completion establishes handover. An error can follow exposure.
Pull scans in arrival order. Unregistration has two barriers. An outside caller completes only
after every running invocation of the ending generation has returned, including invocations
that have themselves called `unregisterListener`
(`dsn~utransport-unregisterlistener-completes-after-inflight~2`, `outside_waits_for_marked`,
`outside_drains_marked_and_old_gen_free`). A call from inside an `onReceive` of that
registration never waits for itself or for another invocation that has itself called
`unregisterListener` (`dsn~utransport-unregisterlistener-no-self-wait~2`,
`self_unregister_marks`), so two callbacks that unregister their own registration cannot wait
for each other (`mutual_self_unregister_completes`).

The [binding vectors](../UPProtocol/Examples/Transport.lean#L91) check signed CloudEvents
limits, content type, MQTT 5 User Properties (preserving the three-way distinction among
absent `none`, explicit empty `some ""`, and non-empty strings for `token` and `traceparent`),
TTL conversion and resubscription. `uncloud` and `unmqtt` are the receive inverses under an
explicit trusted text-parser contract (`TextParser`). Every mapped CloudEvents attribute must
occur at most once across the string and integer collections and in its declared kind
(`ceAttrsWellTyped`), so a duplicate or wrong-kind mapped attribute is refused while unrelated
extensions pass. Negative `ttl`/`plevel` are refused before unsigned conversion. Binary data is
present exactly when an integer `pformat` in `0`–`65535` is. `datacontenttype` is not a binary
discriminator: it must be unique, but valid binary data keeps its exact octets and encoding
identifier whether the media type is `application/octet-stream`, different or absent. Only a
typed payload variant is refused, at the parser boundary (`CloudInput`, `uncloudInput`;
`up-l1/bindings/cloudevents.adoc:473-486`). `unmqtt` reconstructs TTL through `restoreTtl`: a
unique valid TTL User Property governs whatever the Message Expiry Interval says, including `0`
(`dsn~up-transport-mqtt5-ttl-receiver-expiry~1`). A zero interval without the property, and any
malformed, non-positive or duplicated property, is rejected with no fallback
(`dsn~up-transport-mqtt5-ttl-receiver-zero-interval~2`). The round trips
`cloud_round_trip` and `mqtt_round_trip` hold for the values the parser inverts, including
absence versus present-empty strings, signed `commstatus` and implicit TTL normalization. Zenoh
uses one buffer with version byte 1 followed
immediately by the protobuf attributes. The 40-byte framing fixture tests framing in both
directions using a supplied codec. Classic iceoryx2 derives the method name from the sink.
Its shared-memory type and release evidence comes from the deployment. Authentication,
complete protobuf codecs, discovery, broker operation and QoS scheduling remain external
inputs.

## Ownership, crossings and teardown

A [route handle](../UPProtocol/Spec/Transport/Routes.lean#L342) carries setup evidence.
Owned native routes use `size` (not `maxBytes`) as their `producibleExtent`, and zero-size
native routes require `zeroLength = true` at setup.
The [copy adapter](../UPProtocol/Spec/Transport/Adapter.lean#L127) preserves the source on
local refusal. This implementation consumes the source on crossing, ends a lost downstream
copy and reports the original downstream outcome. The
[Owned traces](../UPProtocol/Examples/Transport.lean#L204) distinguish this choice from a
lost acknowledgement on direct send, which can expose a copy while permitting a retry.
[consume_once](../UPProtocol/Thm/Transport/Custody.lean#L195) bounds the number of successes
on the same handle. Releasing a frame ends its read authority; `Owned.revoke` and
`Owned.completeDeferred` separate read revocation from deferred physical cleanup.
`Owned.pullFirstAdmitted` is total: its examination budget is internal and proved sufficient
(`pullFirstAdmitted_never_exhausted`). The fuel-explicit `Owned.pullScan` reports an intentional
early stop as `ResourceExhausted`, never as the empty outcome (`pull_early_stop_reports_code`).
Teardown checks the outside callback barrier before the closed-route no-op: an outside repeat
close of an already closed route still waits while a callback runs, in both storage models
(`closed_outside_close_waits`, `entry_points_share_barrier`), a self-close never waits for itself
(`self_close_never_waits`), and a successful outside close implies quiescence
(`outside_close_ok_quiescent`).

In the [loan traces](../UPProtocol/Examples/Transport.lean#L335), recording one byte in an
eight-byte grant leaves seven bytes to initialize or surrender. Shortening transfers the
suffix to the binding, which zeroes it here. `send_initialized` covers every writable index.
Fixed sizing requires the recorded present length to equal the request even on a rounded
grant. A 64-byte grant can carry a 48-byte request recorded as 48.
[submit](../UPProtocol/Spec/Transport/ZeroCopy.lean#L244) exposes only the logical body.
Before exposure, link failure frees the grant for reuse on the same open route.

A pool binds its route and capability. Generations are unbounded, with an epoch and tag
projection. Logical byte addresses pair a route arena with a relative offset. Logical offsets
start one stride in, so they are not zero-based byte offsets. `physicalByte` subtracts the
leading stride and adds the backing base, and `physical_in_backing` shows that every mapped
byte lies in the admitted backing. A concrete
embedding must allocate disjoint arenas and avoid reusing a live identity. A stale route
fails lookup. An unknown receiver on an open route gives `InvalidArgument`.
Pending cleanup and each remaining receiver ticket keep backing pinned through close.

[raw_history_pins](../UPProtocol/Thm/Transport/ZeroCopy.lean#L463) preserves the borrowed
callback invariant through raw events.
[callback_progress](../UPProtocol/Thm/Transport/ZeroCopy.lean#L203)
proves that a running borrowed return commits and moves its ticket to pending.
`history_consistent` covers the full ledger on checked `advance`. Inspect `outcome` to distinguish
a rejected successor from an unchanged state. `cooperative_schedule` supplies one cleanup
sequence under its premises. Fairness and real memory isolation require separate evidence.

## Physical samples, metadata and Profile Layer bindings

The binding first validates the physical envelope. Only metadata bytes and the verified
physical length cross the
[transfer boundary](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L124).
The selected format requires explicit payload presence and wire, family and layout identifiers.
[admission](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L221) checks decoding, required
fields, physical presence, route compatibility and filters in that order. A failed decision
cannot yield a payload view. The decoder is external. Counts identify the binding or the
element.

The [LoLa traces](../UPProtocol/Examples/Transport.lean#L461) exercise the 24-byte header,
alignment, UTF-8 hints, whole-sample retention and later delivery. Receive and revisit use
the same setup. Hints can steer retention. Metadata determines the delivered addresses.
The neutral profile allows shortening.
[rust_length](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L39)
ties Rust emission to the acquired request, including the distinction between absent and
empty, and
[setup_enforces_return_covers_owners](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L51)
enforces `ownerLimit ≤ returnLimit` on Profile LoLa setup.

The [iceoryx2 neutral header traces](../UPProtocol/Examples/Transport.lean#L505) use a
40-byte native-order header. Neutral `Iceoryx2.Limits` accepts arbitrarily long aligned
metadata-to-payload gaps unless `enclosingMax` is explicitly configured; Profile Layer
`profileLimits` installs `enclosingMax = some (M + P + A - 1)` and `metadataRequired = true`,
and `grantTransmit`/`writeTransmit`/`publishTransmit` fix layout at grant time, construct the
full `L`-byte region, and atomically consume the `ZeroCopy.Pool` writer slot on publication.
The transmit state is indexed by the admitted R02 `ProfileHandle` and the selected
`MetadataDecoder`, so a swapped codec is a type error. `grantTransmit` refuses a route without a
sender. `writeTransmit` requires an actual round trip `decode metaBytes = some decoded`, the
bound sender minimum and `ProfileHandle.acceptsSend` (`writeTransmit_rejects_wrong_format`,
`writeTransmit_rejects_short_payload_under_floor`, `published_frame_self_admits`).
[configure](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L296) checks uniform queue
storage for S endpoints, submission capacity Q, publisher slots N and completion capacity
Kc ≥ N, with 64-bit bounds on the modeled arithmetic, while
[provisionEndpoints](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L342) enforces
`S = A + E` (`A` active, `E ≥ 2 * H` vacant reserve), retained per-route owner budgets within
shared `H`, exact duplicate-route reporting, and exact queue-envelope failure diagnostics,
including `Kc ≥ N` and separate `S * Kc` completion storage (`provision_completion_queue`).
Retired membership is counted separately from physical occupancy and never exceeds `E`:
retirement is refused at bounded preflight once `E` retired endpoints exist
(`retire_blocked_at_capacity`, `raw_retired_limit_history`).
Endpoint memory mappings, allocator overhead, activation resources, ABI and the release pin
for iceoryx2 0.9.3 require external evidence.

T debits H before reservation and pins the endpoint before removing the queue head. On a
receiver with retained route budgets every debit names a configured route
(`debit_requires_route`, `debit_unknown_route_refused`), so every charged owner, including a
refused or forgotten one, stays attributed to exactly one route until repayment and the route
charges partition `used` (`routeAttributed`, `route_charges_partition`).
[receiveHead](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L765) checks the route's
retained owner budget before popping, binds the route debit to the cell until repayment, and
assumes the supplied frame lookup is immutable for the sample identity. A refusal counts once
and publishes READY with the pin, route debit and credit intact. The lower-level `pop` event
moves custody only; it cannot create an unattributed owner because the debit already bound the
route. [pullCall](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L869) is the bounded
call-level loop: each examined sample consumes one unit of work (`pullCall_no_peek`), a refused
sample keeps its charge and the call advances while work, the route budget and genuine `H`
remain (`pullCall_refusal_advances`), and exhaustion at entry or after a refusal took the last
credit is an error carrying `ResourceExhausted`, distinct from the empty and work-bound outcomes
(`pullCall_entry_exhaustion`, `pullCall_route_exhaustion`, `exhaustion_distinct`). When both
credits are available but no FREE cell exists, `prepareCell` reclaims the first DONE cell
through the checked transport reclaim transition before acquiring an owner, with no second
repayment and no work unit spent (`prepareCell_reclaims_done_once`,
`r04_done_reclaimed_delivers_second_sample`). `hExhausted` is reserved for a failed `H` credit
check (`pullCall_hExhausted_implies_no_credit`, `valid_hCredit_has_free_or_done`). The worker
commits the return, releases producer authority, disarms,
removes the pin and publishes DONE in separate steps. Collection frees a publisher position.
The 32-bit tally wraps independently of the tenure. Histories record observations outside the
finite queues.

[grantee_commit_succeeds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L735) proves
the checked commit updates both records given real lookups, matching tenure and grant, and a
valid bank (deriving completion room directly from `valid b`). `commit_valid` proves
preservation before the final check. The results have three distinct scopes:

* Arbitrary raw proposal folds (no ledger check) preserve
  [repayment uniqueness](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L830) from a
  provisioned bank, and, from any bank satisfying the respective predicate,
  [queue bounds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L905), the active endpoint
  ceiling `A` (`raw_active_limit_history`), the retired capacity `E`
  (`raw_retired_limit_history`) and per-route owner budgets (`raw_route_budget_history`).
* [Per-incarnation occupancy](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L1670) is a
  one-step result: a single raw proposal from a VALID predecessor keeps occupancy within `N`.
  No raw-fold occupancy result is claimed, because a raw successor need not be valid.
* `history_valid`, `occupancy_preserved_history`, `history_attributed` and
  `history_retired_bound` cover folds of the checked `step`, which rolls back any invalid
  successor.

These are atomic interleaving results. They assume the stated visibility of events and do not
establish eventual scheduling.

## SOME/IP

Follow the [wire traces](../UPProtocol/Examples/Transport.lean#L536) for one deployed address.
[deploy](../UPProtocol/Spec/Transport/Correlation.lean#L334) checks actual delivery support,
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
[unregisterPush](../UPProtocol/Spec/Transport/Translator.lean#L96) preserves committed `owed`
push invocations until dispatched or expired. It records the marks of live running callers
even when it must wait, so two sequential single-caller unregistrations still make progress
(`sequential_unregister_push`). An outside caller drains every running call, and only a live
inside caller skips itself and already-marked peers (`push_unregister_waits_for_other_running`,
`push_unregister_many_exempts_all_callers`). `retry_claims` demonstrates two live attempts for
one UUID.
`cycle_counterexample` demonstrates aliasing after an explicitly chosen cycle restart with lost
sequence state. An FW8 refusal is re-offered on its own schedule, without backdating, once per
due time until a terminal outcome or the deadline
(`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`, `fw8_reoffer_stops_on_terminal`,
`fw8_reoffer_schedule_terminates`, `ingest_tick_reoffers`). FW11 stays one-shot:
[settleRequest](../UPProtocol/Spec/Transport/Translator.lean#L439) and `tick` both drain a
pending FW11 offer through actual delivery. A full FIFO gives one counted failure. [timeout_not_retried](../UPProtocol/Thm/Transport/SomeIp.lean#L333) proves that a
second offer for that tenure leaves the resulting service unchanged.

## Binding edge cases and specification dispositions

Paths below are relative to `up-l1/` unless a safety prefix is specified. Most Lean module
headers list the `oft-sid` references that their declarations cite, grouped under the file that
defines each SID; some headers list only files, so a header is a navigation aid, not a complete
trace:

- **UnregisterListener invalid vs absent filters** — `utransport.adoc` scopes `NotFound` to valid
  filter pairs (`dsn~utransport-unregisterlistener-error-notfound~2`). Invalid filter pairs always
  yield `InvalidArgument`, never `NotFound`; see
  [invalid_unknown_overlap and valid_unknown](../UPProtocol/Thm/Transport/Classic.lean#L181-L189).
- **MQTT 5 three-way string presence** — `up-l1/bindings/mqtt_5.adoc` preserves explicit empty
  `token` and `traceparent` as distinct from absent fields (`none` vs `some ""` vs `some s`).
  See [empty_string_preserved and mqtt_strings](../UPProtocol/Thm/Transport/Classic.lean#L422-L437).
- **SOME/IP reconnect claim at equality** — `up-l1/bindings/someip/forward-entry-lifecycle.adoc:1012`
  (`dsn~up-transport-someip-reconnection-claim-permitted~1`) permits a reconnect claim at
  equality (`t_current <= t_deadline`) under cycle or bound D. Expiry requires a strictly later
  observation (`forward-entry-lifecycle.adoc:1023`).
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

- `basics/uattributes.adoc:1036` · `def~umessage-send-validation-set~2`
- `up-l1/utransport.adoc:334` · `dsn~utransport-send-refusal-order~1`
- `up-l1/bindings/common.adoc:935` · `req~binding-lending-initialized-extent~2`
- `up-l1/bindings/zerocopy.adoc:895` · `req~binding-lending-loan-surrendered-zeroed~1`
- `up-l1/bindings/zenoh.adoc:81` · `dsn~up-transport-zenoh-attributes-version-order~2`
- `up-l1/bindings/someip/uuids.adoc:927` · `dsn~up-transport-someip-boundary-missing-refused~1`
- `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc:619`
  · `req~ssr-metadata-checks-ordered~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc:191`
  · `req~ssr-binding-iceoryx2-completion-queue-bound~2`

Each `path:line` above is the `oft-sid` declaration line in the Stage 5 sealed tree.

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
  (`requiredExtent`). `admitted_realizable` is conditional byte readiness only: IF a message of
  the producible extent is accepted, its filled sample is ready for every selected path. Setup
  does not imply realizability: an admitted route whose source is a concrete method address with
  no sink accepts no message (`method_source_sinkless_unrealizable`), while a topic route accepts
  a valid Publish and allocates it (`topic_route_realizable`). No setup refusal is mandated.
* `encodeAttempt` gives a serialized encoder exactly the requested span. Overflow is
  OutOfRange, with one return and no publication (`req~sdk-lending-encoder-region-bound~1`).
* The association registry is kept independently of request success. Restart fences
  every registered association (`restart_fences`).
* `sendEventCtx` returns a singleton delivery context for a Notification. Delayed
  subscription state does not establish absence
  (`dsn~up-transport-someip-result-row7-unavailable~3`).
* Registrations carry generations. Unregistration cancels queued work of the ending
  generation at the first call. An outside caller then waits for every running call of that
  generation, including marked ones (`outside_waits_for_marked`). A call from inside skips only
  itself and calls that have themselves called `unregisterListener` (`unregister_cancels`,
  `no_start_after`, `self_unregister_marks`,
  `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`,
  `dsn~utransport-unregisterlistener-completes-after-inflight~2`,
  `dsn~utransport-unregisterlistener-no-self-wait~2`).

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
  invocations until dispatched or expired, persisting caller marks while waiting and
  draining every running call for an outside caller (`sequential_unregister_push`).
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
* Profile ReturnBank enforcing `S = A + E` with vacant reserves, active ceiling `A` and retired
  capacity `E`, requiring a configured route at every budgeted `.debit` and keeping exact route
  attribution, enforcing per-route owner budgets at `.debit` and `receiveHead`, reporting the
  actual repeated route via `firstDuplicate`, preserving exact `EnvelopeFailure` diagnostics,
  and running the bounded call-level `pullCall` loop (refusal advance, `H` and route exhaustion,
  work-bound stop, empty queue).
* Owned native routes using `size` as `producibleExtent`.
* Zero-size native routes requiring `zeroLength`; Profile routes enforcing
  numeric `senderMin` and binding `ProfileHandle.core.route = effectiveRoute ...` dependently.
* Protected native extents carried by the neutral `Route.extents` (`bounded`, `single`,
  `dual`): the PA5 response route admits exactly the 48-byte header-only answer and the
  64-byte Value (`r02_protected_extents_operational`,
  `dual_extent_owned_allocate_both_lengths`), and when `H = E` only an explicit header
  selector picks the branch (`r02_e_eq_h_requires_header_selector`).
* Neutral `Iceoryx2.Limits` accepting long aligned gaps while Profile `profileLimits`
  enforces `enclosingMax = some (M + P + A - 1)` and `metadataRequired = true`.
* `dsn~up-transport-someip-result-row7-unavailable~3` and `dsn~up-transport-someip-results~4`
  (rows apply in table order; row 1 wins first, `prepare_row1_first`):
  Row 7 for an RpcResponse depends only on the selected entry's stored association. The
  claim returns `Unavailable`, counts one refused response and leaves the journal and the
  entry unchanged when `Runtime.closedClients` names the stored connection, or, for
  connectionless traffic with no stored connection, when the stored remote client endpoint
  is known unreachable. An unrelated unreachable endpoint does not refuse
  (`reverse_client_present`, `reverse_client_endpoint_present`,
  `reverse_connectionless_unreachable_refused`, `reverse_refusal_unchanged`).
* `dsn~up-transport-someip-commstatus-mapping~3` matching `reverseWire`: an absent status is
  `Ok` and mapping happens only after the pre-transfer checks. The whole default return-code
  table is quantified by `commstatus_defaults_all` (all 17 canonical codes, both
  `legacyReady` settings); `commstatus_defaults` is its six-case corollary.
* SOME/IP correlation cache: a full cache refuses assignment (`assign_full_refused`,
  `dsn~up-transport-someip-entry-lifecycles~3`), a transfer refused before exposure is dropped
  without a release or exclusion (`refused_transfer_not_release`), and restart loses every open
  entry because no retention is declared (`restart_loses_open_entries`,
  `restart_fences_associations`, `dsn~up-transport-someip-restart-open-entries-lost~3`).
* `req~binding-lending-handoff-waits-binding-fact~2` matching `ready`, which checks only the
  binding's complement indices.
* `req~sdk-owned-frame-pull-admitted-frame-delivered~2`: `Owned.pullFirstAdmitted`
  models FIFO pull scanning, releasing rejected frames once and ending with the first admitted
  frame as its frame outcome (`pull_admitted_delivered`,
  `pull_skips_rejected_delivers_first_admitted`), with a proved-sufficient internal budget
  (`pullFirstAdmitted_never_exhausted`).
* Zero-Copy setter after consumption (`req~utransport-zerocopy-loan-set-length-after-consume-refused~1`,
  `req~utransport-zerocopy-loan-clear-after-consume-preserved~1`): an in-range update or clear
  after the earliest consuming operation is refused with `FailedPrecondition` and leaves the
  slot unchanged (`set_length_after_consume_refused`, `clear_after_consume_preserved`).
* SOME/IP-SD shared-target late Ack exception (`up-l3/usubscription/v4/someip-sd.adoc`):
  `SomeIp.sdLateAckDecision` attributes a late Ack to its originating request alone and emits
  zero stops when another subscribed request still uses the target
  (`sd_late_ack_shared_target_no_stop`, `sd_late_ack_unshared_target_emits_one_stop`).
* Every transport SID and `path:line` citation in this chapter resolves in the Stage 5 sealed
  tree `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`.
