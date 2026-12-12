# Execution guide

Start with the [executable scenarios](../UPProtocol/Examples/Execution.lean). Then use the
[specification](../UPProtocol/Spec/Execution.lean) and [proofs](../UPProtocol/Thm/Execution.lean)
to change a clock or an event order and see which hypothesis matters. The model covers finite
traces against frozen up-spec tree `c3ac9583e4410d10fb414bd87de44a0c53325c8e`.
It gives zero SDK credit. All paths in the source key are relative to that tree.

## How to read the evidence

| Modeled transition | Proved guarantee | Caller or environment assumption | Illustrative policy | Outside the proof |
| --- | --- | --- | --- | --- |
| [RPC](../UPProtocol/Spec/Execution/Rpc.lean) creation, submit, dispatch, response | [prepared, terminal_trace, failed_send](../UPProtocol/Thm/Execution/Rpc.lean) | Decoded URIs, genuine handoff and protection results | One handler, two slots, signed microseconds, monotonic ms | Transport delivery or executor fairness |
| RPC wake, retirement, cleanup | [isolation, no_lost_wake, abandoned_once, drain](../UPProtocol/Thm/Execution/Rpc.lean) | A progress step occurs and each ready owner is offered for release | Atomic register and recheck, latched signal, generation-tagged timer | Concurrent memory ordering or a physical latency bound |
| [Carrier](../UPProtocol/Spec/Execution/Carrier.lean) checks, conversion, placement | [transfer_faithful, context_required, expiry_first](../UPProtocol/Thm/Execution/Streamer.lean) | Activated immutable route and decoded header | Count envelope fields, model declared layouts and direct slot copies | Binding ABI, opaque byte access or allocation measurements |
| [Streamer](../UPProtocol/Spec/Execution/Streamer.lean) loss and gate processing | [trace_invariant, rpc_partition, attempt_partition](../UPProtocol/Thm/Execution/Journal.lean) | One writer per route and one reserved reverse slot | Stable admission ordinal, explicit worker release | Physical exactly-once delivery, monitor threshold calibration |
| Park, start, return | [retain_iff, scheduled_drain, containment](../UPProtocol/Thm/Execution/Retry.lean) | Enough dedicated start-return pairs with a returning transport | Amended discard policy for the drain theorem | Independent arrivals need never schedule a retry |
| [Subscription](../UPProtocol/Spec/Execution/Subscription.lean) membership, fanout, retries | [applicable_success, retry_simulates, remaining_prevents_stop](../UPProtocol/Thm/Execution/Subscription.lean) | One topic, authenticated client IDs, serialized clock ticks, normalized time | Lifetime and rate handled per holder, command journal survives restart | Storage engine, SOME/IP-SD translation, deployment discovery |
| [Relay](../UPProtocol/Spec/Execution/SubscriptionWire.lean) and [wire values](../UPProtocol/Spec/Execution/Wire.lean) | [relay_exact, v3_reserved, v4_fields](../UPProtocol/Thm/Execution/Subscription.lean) | Valid host grammar and protobuf input widths checked during decoding | Explicit defaults, nonnegative normalized timestamps | Complete protobuf parser or descriptor negotiation |
| [Discovery](../UPProtocol/Spec/Execution/Discovery.lean) visit, finish, replicate, reconcile | [no_partial_return, unique_keys, authorized, other_child, snapshot_complete](../UPProtocol/Thm/Execution/Discovery.lean) | Authenticated parent/root events, child rights, invocation and receipt clocks | Local-first selection, conservative re-export, atomic batch option | Network topology verification and scheduler liveness |
| [uTwin](../UPProtocol/Spec/Execution/Twin.lean) receipt, restore, batch lookup | [latest_arrival, key_integrity, get_key, field_round_trip](../UPProtocol/Thm/Execution/Twin.lean) | Managed set, publisher identity and caller rights | Stale threshold, optional fallback, strict set or positional list | General wire decoding. The round trip is on decoded protobuf fields |

## What changes the result

### RPC

In `Calls.setup`, a one-microsecond invocation at 100 rounds up to a deadline of 101.
Accepting at 101 and observing at 120 succeeds. Accepting at 102 fails. A provider's empty
result still has present zero-length bytes. A generic consumer can receive an absent body
and interprets absent commstatus as OK. Diagnostic decoding takes a parsed candidate and
checks its code and canonical serialization. Handler unregister blocks new dispatches.
An admitted handler can still finish.

The registration token consists of slot, tenure and replacement serial. An early event
latches until registration. A wake triggers a recheck. Only response acceptance can return
a payload. A lost handle pins its owners. Explicit abandonment retires callbacks, leaves
submitted traffic intact and lets eligible owners drain across multiple passes. Cleanup
counts each request, result and callback within its slot tenure. There is no RPC cancel
extension in this model.

### Streamer

* **A04-S01–S04.** For an expired request on a closed route, dispatcher order yields
  `DeadlineExceeded`, gate order yields `Unavailable`, and check order can select a limit
  first. Admission, resubmission and gate drain sample the supplied wall clock. UUIDv7
  bits supply creation time. The no-message case records only a fault. A recognizable
  unreserved request always skips the reverse submission. The code of a generated answer
  in that case is internal policy and cannot reach the wire.
* With spare retention and a last transient failure, literal mode stops in `conflict`.
  The amended policy records exhaustion or ineligibility as a loss. Capacity parking before
  first send preserves that first opportunity. Retry scheduling charges two actions per
  opportunity. Refuse-newest and atomic refusal coincide for one receiver. Eviction counts
  the old ticket. Selecting tickets by ordinal permits overtaking and does not guarantee
  the ordering and priority recommendations.
* A gate change latches the cause. A worker drains each unsent ticket separately. Invoked
  tickets wait for return. Choose gate first on ties. An interlock suppresses physical
  success after closure. A weak transport or lost acknowledgment gives the counterexamples
  `overlap` and `duplicate_physical`. Reverse reservation lasts until `reverseDone` on success.
  The immutable journal is proof history. Exact counts are folds over ordinals, including
  primitive counts once. The fixed-width diagnostic projection saturates at UInt32 maximum.
  An occurrence key abstracts allocation of a fresh response UUID.

### Shared subscriptions

* **A04-S05–S08, S13–S17, S23–S25.** In `Directory.renew`, a superseded stop still lacks
  confirmation. Both starts 2 and 3 remain actionable. A timely success fans out to every
  remaining holder in that episode. Reversing disagreeing replies changes the last status.
  `newestOnly` models a proposed change. The default keeps both. Once no holders remain,
  their calls retire. Unconfirmed stops still eligible for replies retain their IDs.
  Ended unconfirmed stops collapse to a conservative debt bit until reset.
* V3's topic-level stop can tear down coverage for a second holder. Compare `memberOnly`,
  `guarded` and the v4 last-member condition. An already refused row is still fetchable.
  The model removes it without a redundant stop. A failure ends the RPC. An optional v4
  resend, fresh-demand recovery and timeout retry are separate paths. Five minutes is the
  exact v4 deadline and the v3 minimum. A timer strictly past it can queue a fresh attempt.
* The v3 nested state defaults to unsubscribed. V4 zero, unknown states and stop confirmations
  cannot become client statuses. A representable pending success leaves idle pending work.
  V3 field 2 stays reserved despite the subscriber comment. The relay takes identity from
  source. A terminating bridge handles same-host v4 remote demand. Without termination it can
  loop. Full-rate indefinite upstream coverage avoids the first holder's short lease expiring
  for everyone. Sampling here is a dynamic consumer policy, separate from the static Streamer.
  Explicit v4 leave keeps the independent observer entitlement and publishes a saved snapshot.

### Discovery and uTwin

* **A04-S09–S12, S18–S22.** Stub restrictions precede service handling. An exact wildcard
  authority and a true recursive flag require traversal to the root under one deadline.
  Parent failure propagates. A local hit alone cannot justify a complete union. Validate,
  authorize invocation, deduplicate whole live records, then deny a restricted union.
* Recursive cache bounds use the earlier nonzero limit after converting UInt32 seconds to
  unbounded milliseconds. Receipt is a lower bound. Charging transit is selectable.
  Zero response TTL is a defensive input. A conforming producer copies positive TTL.
  Registry leases instead start at invocation. Outer zero deletes, omission retains, and
  a subsecond re-export is withheld to avoid advertising forever. Compare mixed deletion
  policies and child refresh as patch or complete snapshot. Only a child-scoped miss flushes
  matching entries on failure.
* uTwin replaces by arrival. The sequence 10, 12, 11 respects the initial timestamp floor
  and still regresses. `keepNewest` is a separate consumer view. Local and peer hits must
  match the full requested key. Strict sets reject empty or duplicate requests. Positional
  mode echoes input order. Each field 2 entry carries its own UStatus and optional message.

## Frozen source key

| Path and lines | Exact oft-sid anchors |
| --- | --- |
| `up-l2/api.adoc` 269–435 | `dsn~communication-layer-rpc-server-response-correlation~1`, `dsn~communication-layer-rpc-client-call-options-ttl~1`, `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1` |
| `basics/error_model.adoc` 112–178 and `basics/uattributes.adoc` 509–580, 684–728 | `dsn~service-error-model-failed-rpc-status-available~1`, `dsn~up-attributes-response-commstatus-default~1` |
| `up-l2/execution/notifications-abandonment-and-timers.adoc` 49–128, 269–390, 521–587, 660–682 | `req~sdk-owned-frame-async-kept-abandon-owners-at-most-once~1`, `req~sdk-owned-frame-async-kept-committed-result-stands~1` |
| `up-l2/dispatchers/README.adoc` 129–196, 313–355, 402–441 | `dsn~dispatcher-retry-bounded~1`, `dsn~dispatcher-rpc-error-commstatus-deadline-exceeded~1` |
| `up-l2/streamer/workers-and-route-gates.adoc` 390–504 | `req~up-streamer-gated-rpc-unavailable~1` |
| `up-l2/streamer/loss-accounting-and-rpc-errors.adoc` 84–105, 395–608 | `req~up-streamer-discard-only-listed~1`, `req~up-streamer-rpc-response-not-sent-counted~1` |
| `up-l2/streamer/per-frame-checks-and-filters.adoc` 256–320, 493–601, 700–736 | `req~up-streamer-limit-refusal-no-recount~1` |
| `up-l2/streamer/forwarding-and-payloads.adoc` 115–288 and `up-l2/streamer/egress-metadata-and-invariants.adoc` 520–652 | `req~up-streamer-byte-identity~1`, `req~up-streamer-overflow-policy~1` |
| `up-l3/usubscription/v3/README.adoc` 162–210, 244–279, 630–646 | `req~usubscription-v3-unsubscribe-subscribe-pending~1`, `req~usubscription-v3-subscribe-remote-response~1` |
| `up-l3/usubscription/v4/overview-and-subscriber.adoc` 323–383, 451–556 | `req~usubscription-v4-subscribe-unsubscribe-pending~1`, `req~usubscription-v4-unsubscribe-subscribe-pending~1` |
| `up-l3/usubscription/v4/topics-states-and-notifications.adoc` 146–217, 231–271 | `dsn~usubscription-v4-state-machine-remote-unsubscribe~1` |
| `up-l3/usubscription/v4/reset-objects-and-sequences.adoc` 59–94, 149–178, 302–312 | `req~usubscription-v4-remote-retry-indefinitely~1` |
| `up-l3/udiscovery/v3/client.adoc` 89–116, 139–182 | `dsn~discovery-getservicetopics-wildcard-support~1` |
| `up-l3/udiscovery/v3/service.adoc` 95–158, 185–250, 278–350 | `dsn~discovery-recursive-async~2`, `dsn~discovery-setservicetopic-remove~2`, `dsn~discovery-data-reconciliation-not-found~2` |
| `up-l3/utwin/v2/README.adoc` 96–145, 170–218 | `req~utwin-store-last-published-event~1`, `req~utwin-getlastmessages-permissions~1` |

Wire tags follow `up-core-api/uprotocol/core/usubscription/v3/usubscription.proto` 133–213,
`up-core-api/uprotocol/core/usubscription/v4/usubscription.proto` 29–69 and
`up-core-api/uprotocol/core/utwin/v2/utwin.proto` 32–70. The named examples check
actual encoded bytes for the supported subset. The encoder assumes in-range protobuf inputs.
