# Execution and core services

The entry point is [UPProtocol.Execution](../UPProtocol/Execution.lean). It imports four independent modules, each using only the shared prelude. The rules below refer to the frozen up-spec tree `c3ac9583e4410d10fb414bd87de44a0c53325c8e`.

Run `lake build UPProtocol.Execution` with Lean 4.36.0. Each module ends with executable `#guard` traces. Change one input in a scratch copy to check the boundary cases. The proofs cover **finite traces of the specified machines**. They do not establish scheduler fairness, transport delivery, real-time latency, heap behavior, or conformance of any SDK.

## RPC execution

[RpcExecution.lean](../UPProtocol/Execution/RpcExecution.lean) models one caller slot during one tenure, and one server handler slot. `prepare` checks a rounded whole-millisecond timeout and a priority. Supply only prepared requests to `submit`. Natural numbers represent validated wire IDs, resolved addresses and local callback generations. The response projection assumes upstream wire and protection checks and a monotonic clock measured from request creation.

A handler finishing returns a correlated reply to the request's reply address. The caller accepts a matching answer at or before its deadline. A timer only causes a progress check. At time 100 with deadline 100, a timer leaves the call pending and an answer can still win. At 101 a matched late answer yields a timeout. A stale generation cannot finish the call. `single_terminal_outcome` counts the actual delivery list over arbitrary races. `timely_delivery` identifies the unique payload or error on a matching, timely trace.

Abandonment before submission records no traffic. After submission it leaves the peer's effects outside caller control. On a non-waiting route, `detach` immediately removes the timer and retains all potentially waiting releases as charges. `clean` consumes only ready releases. Repeated passes preserve the sum of charged and released owners.

## Streamer

[Streamer.lean](../UPProtocol/Execution/Streamer.lean) describes an activated directional route. Use a separate state for each locked ingress/egress pair. A frame contains opaque payload bytes, presence, encoding and wire time. The input supplies the results of route checks and the prospective transfer outcome. A successful submit commits identical data at the egress. Recipient delivery remains a separate event.

- An arrival is counted at ingress, including immediate refusals. The histories are mathematical records, so their sizes are independent of runtime allocation. The FIFO of parked tickets alone consumes retained capacity.
- `trace_balanced` accepts an arbitrary weight function. Select one frame with an indicator, or count all frames with weight one as `loss_conservation` does. Then `admitted = forwarded + discarded + inFlight`. `distinct_counters` shows exactly which counter a drop changes.
- The first closure latches. The model combines this transition with the worker accounting sweep. Only parked work is charged to the sweep. `commit_atomicity` and `closed_trace` cover both orders of success and closure.
- A ticket can park only with a free slot and a positive retry allowance. Without new arrivals, `drain_after_trace` bounds retry opportunities by `slots × retryLimit`, even on repeated transient failures. Subscription command retries follow a separate rule.

The selected check order is malformed frame, known expiry, gate, unreserved address, unnamed representation, unconvertible metadata, encoding filter, payload limit, token limit, envelope limit, then unreadable clock. A positive TTL expires strictly after its deadline. TTL zero bypasses clock sampling. If checks pass, a full or transiently failing egress can park the frame. Otherwise the route drops the newest overflow or charges a send failure. For each recognizable lost RPC request, `rpcReport` chooses the corresponding status and a sent or unsent bucket. A send needs a free reserved slot, an enabled reverse gate, reported capacity and successful submit.

## Subscription fan-in

[USubscription.lean](../UPProtocol/Execution/USubscription.lean) starts after validation of a single topic and the join's expiration. The tracked client list is distinct from its common status. A refusal can leave a tracked client unsubscribed. Pending unsubscribe is a state of remote confirmation only. The model projects command behavior, omitting subscriber notifications, persistence, explicit expiry processing, reset and sample-period policy.

| Inputs from an empty remote topic | Result |
| --- | --- |
| Join 7, join 8 | One Subscribe. Both clients await its reply. |
| Then 7 leaves | V4 and guarded v3 keep the request for 8. Literal v3 sends a remote stop. |
| Then success arrives in the guarded model | Only 8 becomes subscribed. |
| Last member leaves | The client is immediately unsubscribed. The stop awaits confirmation. |
| Another accepted join with that stop unconfirmed | Send a renewal and stop retrying the old cancellation. An unconfirmed stop can force another renewal. |

`v3Text` exposes the missing guard. `v3Guarded` is a proposed correction. The no-duplicate theorem needs no outstanding earlier stop. `transition_determinism` fixes both the final state and the whole command history for a fixed profile, locality and event list. Timeout events represent completed five-minute waits. Required commands remain retryable, while the model chooses no optional v4 resend on a failure reply. Logical generations are internal and distinct from wire request IDs. `relayV3` shows the envelope URI and top-level protobuf tags. The service identity is in `UAttributes.source` and neither command uses reserved tag 2.

## Discovery and uTwin

[UDiscoveryAndUTwin.lean](../UPProtocol/Execution/UDiscoveryAndUTwin.lean) uses canonical URI keys. Validation, authorization and wildcard matching are supplied by the caller. The service receives a completed branch of local-to-root search results. `scope` includes the parent branch only for recursive requests with authority exactly `*`. `matchingKeys` deduplicates URIs and `lookup` returns the first fresh record for a key. For a valid authorized exact query, `not_found_iff` connects the status to the absence of a live record after eviction.

| Source of time bound | Unit | Zero | Omitted |
| --- | --- | --- | --- |
| Parent response `UAttributes.ttl` | ms | No limit | Use zero |
| `ServiceTopicInfo.ttl` | seconds | No limit | Use zero, including FindServices |
| `SetServiceTopicsRequest.ttl` | seconds | Remove now | Store indefinitely |

For a parent result, the shorter nonzero bound wins. A 500 ms response TTL and 60 s metadata TTL received at 100 ms give a last valid instant of 600 ms. A stale local value cannot mask a fresh parent copy. Replication models one authorized item at a time. On reconciliation failure only a child's NotFound flushes its matching records.

**uTwin uses arrival order.** The snapshot explicitly requires delayed P1 to replace P2 even when P1 was published earlier. `latest_arrival` proves that looking backward through all arrivals yields the final cache. `delayed_overwrites_newer` proves the counterexample to unconditional publication-time monotonicity. `ordered_timestamp_bound` gives the conditional guarantee. `keepNewest` is an optional consumer view with its own proof of non-overwrite. `getLastMessages` checks permission per key, then applies the supplied staleness policy and optional remote result. A denied or missing result carries no publication.

## Findings and modeling choices

The numbers match the inline `SPEC-GAP` notes. The table distinguishes protocol requirements from choices needed for a deterministic model.

| Finding | Scope | Choice or limitation |
| --- | --- | --- |
| `L04-GAP-01` | Cancellation versus a concurrent response or timeout | Serialize terminal events in acceptance order. A pending cancellation at or before the deadline delivers Cancelled. A later one delivers DeadlineExceeded. Abandonment is silent. |
| `L04-GAP-02` | Blocked release has no unconditional completion time | Count completed release opportunities. Each consumes at most one owner charge. A pending timer is detached immediately on abandonment. |
| `L04-GAP-03` | Expired and gated or filtered RPC requests | For a recognizable message at admission, known expiry wins over gate, then the documented check order applies. A gate sweep charges gated without resampling expiry. A clock read failure never implies expiry. |
| `L04-GAP-04` | Last transient failure at the retry limit | Charge the final transfer failure as sendFailure when no retry allowance remains. A capacity refusal uses full. Never manufacture expiry. |
| `L04-GAP-05` | V3 pending cancellation can tear down a shared subscription | Keep v3Text executable for members and separately model v3Guarded with the v4 guard. All profiles ignore a leave by a nonmember. only_last_leaves and remaining_client_guard explicitly exclude v3Text. |
| `L04-GAP-06` | Pending join with an older unconfirmed stop | Renew on every accepted join with outstanding stop confirmation. Prove ordinary in-flight coalescing with no outstanding stop, and the clean two-client trace unconditionally from empty. |
| `L04-GAP-07` | Late reply from a superseded Subscribe | Correlate each logical Subscribe generation and apply only a reply to the current one. A timeout retry shares its logical generation. Replies to distinct stop commands are tracked independently. |
| `L04-GAP-08` | V3 payload comments still mention subscriber identity | Use the sending core.usubscription v3 service URI in UAttributes.source. Emit only topic field 1 and optional Subscribe attributes field 3. |
| `L04-GAP-09` | Parent cache clock origin and equality | Measure cache residence from receipt in milliseconds on a monotonic timeline. Permit equality. Apply both nonzero bounds, converting metadata seconds to milliseconds. Assume the response was admitted upstream. |
| `L04-GAP-10` | Different fresh metadata for one URI along a branch | Search the entire completed branch and keep the first fresh copy in local-to-root order per key. Evict stale copies before selecting. |
| `L04-GAP-11` | Invalid, forbidden and absent discovery queries | Validate first, authorize second, then test for an empty live match set. The NotFound equivalence assumes a valid permitted query. |
| `L04-GAP-12` | Replication request TTL and nested metadata TTL | Use the outer optional TTL from invocation for the receiving registry. Reserve the inner metadata TTL for recursive cache bounds. Explicit outer zero deletes. |
| `L04-GAP-13` | Arrival order permits an older publication timestamp to replace a newer one | Use receive for normative arrival order. Prove ordered_timestamp_bound with an ingress-order premise and separately prove newer_timestamp_preserved for the opt-in consumer view keepNewest. The counterexample delayed_overwrites_newer is unconditional given a same-topic older arrival. |
| `L04-GAP-14` | Malformed frames in the RPC error table | Count malformed as a route fault. Keep the table mapping, but rpcReport issues reports only for recognizable requests. No fabricated identity is used. |
| `L04-GAP-15` | Gate transition during an outstanding submit | Treat successful return and gate closure as serialized events. Only successful-return-first commits. The gate step includes the subsequent worker accounting sweep. |
| `L04-GAP-16` | Last tracked client after a successful UNSUBSCRIBED reply | A leave removes the record locally without sending a stop when the common status is already UNSUBSCRIBED and no live subscription is held. |

## Source map

The labels below resolve to exact paths under the frozen tree. Each row groups declarations by the same source obligations. The cited obligations define the scope of the model. Some proofs derive consequences or exhibit counterexamples to stronger claims. Protobuf paths supply field definitions.

| Label | Path |
| --- | --- |
| API | `up-l2/api.adoc` |
| Async | `up-l2/execution/notifications-abandonment-and-timers.adoc` |
| Host | `up-l2/execution/scheduler-integration.adoc` |
| Wait | `up-l2/execution/operation-kinds-and-waits.adoc` |
| Hop | `up-l2/dispatchers/README.adoc` |
| Gate | `up-l2/streamer/workers-and-route-gates.adoc` |
| Check | `up-l2/streamer/per-frame-checks-and-filters.adoc` |
| Loss | `up-l2/streamer/loss-accounting-and-rpc-errors.adoc` |
| Payload | `up-l2/streamer/forwarding-and-payloads.adoc` |
| Leg | `up-l2/streamer/egress-metadata-and-invariants.adoc` |
| Route | `up-l2/streamer/route-config-and-safety.adoc` |
| V3 | `up-l3/usubscription/v3/README.adoc` |
| V4 | `up-l3/usubscription/v4/overview-and-subscriber.adoc` |
| States | `up-l3/usubscription/v4/topics-states-and-notifications.adoc` |
| Retry | `up-l3/usubscription/v4/reset-objects-and-sequences.adoc` |
| Find | `up-l3/udiscovery/v3/client.adoc` |
| Registry | `up-l3/udiscovery/v3/service.adoc` |
| Twin | `up-l3/utwin/v2/README.adoc` |
| Wire3 | `up-core-api/uprotocol/core/usubscription/v3/usubscription.proto` |
| Wire4 | `up-core-api/uprotocol/core/usubscription/v4/usubscription.proto` |
| Topic | `up-core-api/uprotocol/core/udiscovery/v3/udiscovery.proto` |
| Replica | `up-core-api/uprotocol/core/udiscovery/v3/udiscovery_replicator.proto` |
| Message | `up-core-api/uprotocol/core/utwin/v2/utwin.proto` |

### [Rpc](../UPProtocol/Execution/RpcExecution.lean)

| Lean declarations | Source and exact oft-sid |
| --- | --- |
| `Request`, `prepare`, `deadline` | API `dsn~communication-layer-rpc-client-invoke-api~1`, `dsn~communication-layer-rpc-client-call-options-ttl~1`, `dsn~communication-layer-rpc-client-call-options-ttl-invalid~1`, `dsn~communication-layer-rpc-client-request-priority~1`, `dsn~communication-layer-rpc-client-request-priority-default~1`, `dsn~communication-layer-rpc-client-request-priority-supplied~1`, `dsn~communication-layer-rpc-client-deadline-clock~1` |
| `Server`, `ServerEvent`, `serve`, `unregister_blocks_dispatch` | API `dsn~communication-layer-rpc-server-register-api~1`, `dsn~communication-layer-rpc-server-unregister-api~1`, `dsn~communication-layer-rpc-server-send-response~1` |
| `Response`, `answer`, `handler_response` | API `dsn~communication-layer-rpc-server-send-response~1`, `dsn~communication-layer-rpc-server-response-correlation~1`, `dsn~communication-layer-rpc-server-response-priority~1`, `dsn~communication-layer-rpc-server-response-ttl~1`, `dsn~communication-layer-rpc-server-response-commstatus~1`, `dsn~communication-layer-rpc-server-response-payload~1` |
| `Outcome`, `Caller`, `Event`, `step`, `Delivery`, `notify`, `emitted`, `deliveries`, `single_terminal_outcome`, `terminal_stable`, `terminal_silent` | API `dsn~communication-layer-rpc-client-invoke-result~1`, `dsn~communication-layer-rpc-client-invoke-error~1`, `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1`<br>Async `req~sdk-owned-frame-async-kept-committed-result-stands~1`, `req~sdk-owned-frame-async-kept-stale-completion~1`, `req~sdk-owned-frame-async-kept-abandon-before-submission~1`, `req~sdk-owned-frame-async-kept-abandon-after-submission~1`<br>Loss `req~up-streamer-rpc-error-response~1` |
| `matchesCall`, `completion_iff`, `timely_delivery`, `deadline_tie_commits`, `late_response_discarded`, `stale_tenure_ignored` | API `dsn~communication-layer-rpc-server-response-correlation~1`, `dsn~communication-layer-rpc-client-invoke-result~1`, `dsn~communication-layer-rpc-client-invoke-error~1`, `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1`<br>Async `req~sdk-owned-frame-async-kept-stale-completion-earlier-tenure~1`, `req~sdk-owned-frame-async-kept-committed-result-stands~1`, `req~sdk-owned-frame-async-kept-late-completion-refused~1`<br>Wait `req~sdk-owned-frame-sdk-wait-refuse-after-deadline~1`, `req~sdk-owned-frame-sdk-wait-keep-committed-result~1` |
| `progress`, `timer_is_progress`, `timerDue`, `timer_cleanup` | Async `req~sdk-owned-frame-async-kept-timer-step-only~1`, `req~sdk-owned-frame-async-kept-timer-no-other-effect~1`, `req~sdk-owned-frame-async-kept-timer-no-deadline-change~1`, `req~sdk-owned-frame-async-kept-timer-no-clock-change~1`, `req~sdk-owned-frame-async-kept-timer-no-acceptance-change~1`<br>Host `req~sdk-owned-frame-scheduler-no-outcome~1`, `req~sdk-owned-frame-scheduler-no-deadline~1`, `req~sdk-owned-frame-scheduler-no-lateness~1`<br>API `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1` |
| `abandon_pending`, `Cleanup`, `relinquish`, `clean`, `cleanup_conservation`, `abandonment_cleanup_bounded`, `cleanup_stalls_safely`, `detach`, `abandoned_while_charged` | Async `req~sdk-owned-frame-async-kept-abandon-after-submission~1`, `req~sdk-owned-frame-async-kept-abandon-owners-once~1`, `req~sdk-owned-frame-async-kept-abandon-owners-at-most-once~1`, `req~sdk-owned-frame-async-kept-abandon-owners-charged~1`, `req~sdk-owned-frame-async-kept-abandon-pending-cleanup~1`, `req~sdk-owned-frame-async-kept-stale-completion~1` |

### [Streamer](../UPProtocol/Execution/Streamer.lean)

| Lean declarations | Source and exact oft-sid |
| --- | --- |
| `Route`, `Frame`, `Transfer` | Route `req~up-streamer-route-definition-locked~1`<br>Payload `req~up-streamer-carrier-route~1`, `req~up-streamer-byte-identity~1`, `req~up-streamer-identifier-identity~1`, `req~up-streamer-carrier-presence-kept~1` |
| `Gate`, `Closure`, `closeGate`, `first_close_latches`, `closed_trace`, `no_commit_after_close` | Gate `req~up-streamer-route-gate-enabled-on-activation~1`, `req~up-streamer-route-gate-leave-enabled-causes-only~1`, `req~up-streamer-gate-no-reenable~1`, `req~up-streamer-gate-later-change-counted~1`, `req~up-streamer-gate-later-cause-state-unchanged~1`, `req~up-streamer-gated-frames-dropped~1`<br>Loss `req~up-streamer-gated-parked-dropped~1`, `req~up-streamer-gated-no-resend-parked~1`, `req~up-streamer-gated-no-forward-other~1` |
| `Cause`, `Checks`, `ttlFailure`, `refusal` | Loss `req~up-streamer-discard-only-listed~1`, `req~up-streamer-discard-ttl-clock-not-expired~1`<br>Check `req~up-streamer-frame-checked-positive-ttl-wall-ms~1`, `req~up-streamer-frame-checked-positive-ttl-always-after~1`, `req~up-streamer-frame-checked-positive-ttl-clock-refused~1`, `req~up-streamer-limit-refusal-counted-at-most-once~1`, `req~up-streamer-limit-refusal-names-limit~1` |
| `errorCode`, `expiry_precedence`, `gate_precedence`, `filter_precedence` | Hop `dsn~dispatcher-rpc-error-commstatus-deadline-exceeded~1`<br>Gate `req~up-streamer-gated-rpc-unavailable~1`<br>Loss `req~up-streamer-rpc-error-permission-denied~1`, `req~up-streamer-rpc-error-other-cause-code~1`<br>Check `req~up-streamer-limit-refusal-names-limit~1` |
| `Reverse`, `ErrorReport`, `report`, `sent_iff`, `rpcReport`, `rpc_accounted` | Loss `req~up-streamer-rpc-error-response~1`, `req~up-streamer-rpc-response-reserved-capacity~1`, `req~up-streamer-rpc-response-reverse-gate-enabled~1`, `req~up-streamer-rpc-response-reverse-reports-capacity~1`, `req~up-streamer-rpc-response-no-retry~1`, `req~up-streamer-rpc-response-counted~1`, `req~up-streamer-rpc-response-not-sent-counted~1`, `req~up-streamer-malformed-frame-refused~1` |
| `Submit`, `Observation`, `Decision`, `attempt`, `Ticket` | Hop `dsn~dispatcher-queue-unacknowledged~1`, `dsn~dispatcher-retry-bounded~1`, `dsn~dispatcher-no-discard~1`<br>Loss `req~up-streamer-discard-only-listed~1`, `req~up-streamer-retry-parked-only~1`, `req~up-streamer-retry-until-expiry~1`<br>Leg `req~up-streamer-overflow-policy~1` |
| `Loss`, `State`, `Event`, `record`, `forward`, `step`, `commit_atomicity` | Gate `req~up-streamer-gated-frames-dropped~1`, `req~up-streamer-gated-frames-counted~1`<br>Loss `req~up-streamer-dispatch-obligations~1`, `req~up-streamer-gated-parked-dropped~1`<br>Payload `req~up-streamer-byte-identity~1` |
| `total`, `Balanced`, `forward_balanced`, `step_balanced`, `trace_balanced`, `loss_conservation`, `countCause`, `distinct_counters` | Hop `dsn~dispatcher-no-silent-loss~1`, `dsn~dispatcher-loss-cause-reported~1`<br>Loss `req~up-streamer-dispatch-obligations~1`, `req~up-streamer-discard-only-listed~1`, `req~up-streamer-discard-cause-counted~1`, `req~up-streamer-discard-admission-cause-distinct~1`<br>Check `req~up-streamer-limit-refusal-counted-at-most-once~1`, `req~up-streamer-limit-refusal-no-recount~1` |
| `parking_requires_budget`, `Fits`, `forward_fits`, `step_fits`, `fuel`, `retry_decreases`, `bounded_retry_termination`, `trace_fits`, `fuel_limit`, `drain_after_trace` | Hop `dsn~dispatcher-retry~1`, `dsn~dispatcher-retry-bounded~1`, `dsn~dispatcher-retention-capacity-bounded~1`<br>Leg `req~up-streamer-park-within-budget~1`<br>Loss `req~up-streamer-retry-parked-only~1`, `req~up-streamer-retry-within-retained-budget~1`, `req~up-streamer-retry-until-expiry~1` |

### [USubscription](../UPProtocol/Execution/USubscription.lean)

| Lean declarations | Source and exact oft-sid |
| --- | --- |
| `Profile`, `ClientId`, `Status`, `Confirmation`, `wireStatus`, `pendingTag`, `status_subjects_separate`, `State`, `statusOf`, `confirmation` | V3 `dsn~usubscription-v3-state-machine-remote-unsubscribe~1`, `req~usubscription-v3-unsubscribe-remote-unsubscribed~1`<br>States `dsn~usubscription-v4-state-machine-remote-unsubscribe~1`<br>V4 `req~usubscription-v4-unsubscribe-remote-unsubscribed~1`<br>Retry `req~usubscription-v4-subscription-status~1`<br>Wire3 <br>Wire4  |
| `track`, `join`, `pending_join_no_duplicate`, `two_clients_one_request`, `unconfirmed_stop_renews`, `unique_membership` | V3 `req~usubscription-v3-subscribe-remote~1`, `req~usubscription-v3-subscribe-remote-pending~1`, `req~usubscription-v3-subscribe-unsubscribe-pending~1`, `dsn~usubscription-v3-state-subscribe-local~1`, `dsn~usubscription-v3-state-machine-remote-subscribe-pending~1`<br>V4 `req~usubscription-v4-subscribe-remote~1`, `req~usubscription-v4-subscribe-remote-establish~1`, `req~usubscription-v4-subscribe-remote-pending~1`, `req~usubscription-v4-subscribe-unsubscribe-pending~1`<br>States `dsn~usubscription-v4-state-subscribe-local~1`, `dsn~usubscription-v4-state-machine-remote-subscribe-pending~1` |
| `leave`, `only_last_leaves`, `last_pending_sends`, `remaining_client_guard` | V3 `req~usubscription-v3-unsubscribe~1`, `req~usubscription-v3-unsubscribe-last-remote~1`, `req~usubscription-v3-unsubscribe-subscribe-pending~1`, `req~usubscription-v3-unsubscribe-multiple~1`<br>V4 `req~usubscription-v4-unsubscribe~1`, `req~usubscription-v4-unsubscribe-last-remote~1`, `req~usubscription-v4-unsubscribe-subscribe-pending~1`, `req~usubscription-v4-unsubscribe-idempotent~1`<br>States `dsn~usubscription-v4-state-machine-remote-unsubscribe~1` |
| `reply`, `reply_fanout`, `outdated_reply_inert` | V3 `req~usubscription-v3-subscribe-remote-response~1`<br>V4 `req~usubscription-v4-subscribe-remote-response~1`, `req~usubscription-v4-subscribe-remote-failure-not-subscribed~1`, `req~usubscription-v4-subscribe-remote-failure-resend~1`<br>States `dsn~usubscription-v4-state-machine-remote-subscribe-confirmed~1` |
| `confirmStop`, `retry`, `no_stop_retry_with_clients` | V3 `req~usubscription-v3-remote-max-timeout~1`, `req~usubscription-v3-remote-unsubscribe-max-timeout~1`, `req~usubscription-v3-remote-retry-indefinitely~1`<br>Retry `req~usubscription-v4-remote-max-timeout~1`, `req~usubscription-v4-remote-unsubscribe-timeout~1`, `req~usubscription-v4-remote-retry-indefinitely~1`<br>V4 `req~usubscription-v4-subscribe-unsubscribe-pending~1` |
| `Command`, `Change`, `Event`, `step`, `run`, `Executes`, `execution_agrees`, `transition_determinism`, `run_executes` | V3 `req~usubscription-v3-subscribe-remote-pending~1`, `req~usubscription-v3-subscribe-remote-response~1`, `req~usubscription-v3-unsubscribe-last-remote~1`<br>V4 `req~usubscription-v4-subscribe-remote-pending~1`, `req~usubscription-v4-subscribe-remote-response~1`, `req~usubscription-v4-unsubscribe-last-remote~1`<br>Retry `req~usubscription-v4-remote-retry-indefinitely~1` |
| `ServiceUri`, `Relay`, `relayV3`, `relay_identity` | V3 `dsn~usubscription-v3-subscribe-remote-subscriber-change~1`, `dsn~usubscription-v3-unsubscribe-remote-subscriber-change~1`<br>Wire3  |

### [Discovery](../UPProtocol/Execution/UDiscoveryAndUTwin.lean)

| Lean declarations | Source and exact oft-sid |
| --- | --- |
| `Entry`, `cacheLimit`, `fromParent`, `fresh`, `parent_fresh_iff`, `evict`, `evict_idempotent` | Registry `dsn~discovery-recursive-internal~2`<br>Topic  |
| `scope`, `lookup`, `lookup_sound`, `stale_local_falls_through`, `matchingKeys`, `matches_iff`, `lookup_after_eviction` | Registry `dsn~discovery-recursive-authority-wildcard-service~1`, `dsn~discovery-recursive-local-first~1`, `dsn~discovery-recursive-central~2`, `dsn~discovery-recursive-internal~2`<br>Find `dsn~discovery-getservicetopics-wildcard-support~1`<br>Topic  |
| `status`, `not_found_iff` | Registry `dsn~discovery-getservicetopics-error-invalid~2`, `dsn~discovery-getservicetopics-error-permission~2`, `dsn~discovery-getservicetopics-error-notfound~2`, `dsn~discovery-findservices-error-notfound~2`<br>Find `dsn~discovery-client-findservices-error-notfound~1`, `dsn~discovery-client-getservicetopics-error-notfound~1` |
| `replicate`, `removal_clears`, `removal_miss` | Registry `dsn~discovery-setservicetopic-update~2`, `dsn~discovery-setservicetopic-update-forever~1`, `dsn~discovery-setservicetopic-remove~2`, `dsn~discovery-setservicetopic-error-notfound~2`<br>Replica  |
| `onFailure`, `reconciliation_scope` | Registry `dsn~discovery-data-reconciliation-not-found~2`, `dsn~discovery-data-reconciliation-failure-keeps-cache~1` |

### [UTwin](../UPProtocol/Execution/UDiscoveryAndUTwin.lean)

| Lean declarations | Source and exact oft-sid |
| --- | --- |
| `Publication`, `Cache`, `empty`, `receive`, `read_after_receive`, `other_topic_stable`, `latest_arrival`, `delayed_overwrites_newer` | Twin `req~utwin-store-last-published-event~1`, `req~utwin-client-handle-cache-miss~1`<br>Message  |
| `keepNewest`, `newer_timestamp_preserved`, `ordered_agreement`, `delayed_trace_preserves_newer`, `ordered_timestamp_bound` | Twin `req~utwin-store-last-published-event~1` |
| `MessageResponse`, `Access`, `get`, `getLastMessages`, `denied_has_no_payload`, `missing_is_not_found`, `fresh_hit` | Twin `req~utwin-interface~1`, `req~utwin-getlastmessages-permissions~1`, `dsn~utwin-getlastmessages-notfound~1`, `dsn~utwin-remote-rpc-fallback-optional~1`<br>Message  |
