# Execution guide

This finite model targets sealed W637 tree `92fa3d1590e9fcaf66719a35d1197ec89a2db983`.
Start with the [scenarios](../UPProtocol/Examples/Execution.lean), then open the
[specifications](../UPProtocol/Spec/Execution.lean) and [proofs](../UPProtocol/Thm/Execution.lean).
All source paths below are relative to the sealed tree. SDK credit is zero.

## RPC from creation to disposal

[Rpc](../UPProtocol/Spec/Execution/Rpc.lean) uses monotonic milliseconds from creation.
The `Calls.setup` trace rounds one microsecond up to one millisecond. A response at 101
can still be read at 120. A first response or peer-loss observation at 102 is too late.
A provider success includes even a zero-byte result. A generic consumer tolerates absence.
The protobuf layer supplies a trusted decode of the received bytes. `consume` checks body
presence and agreement with the error code. Reversed protobuf field order is legal.
An unprotected advisory on a protected route survives ordinary refusals in `timeoutReason`.
Protection results and decoded headers are inputs. The model supplies no cryptography.

Only `poll` and `register` return a pending wait. Each installs a timer and rechecks its
own latch atomically. Other actions are runtime events. The two-slot simulation tags timer
deliveries by tenure and serial. See [Rpc proofs](../UPProtocol/Thm/Execution/Rpc.lean)
`pending_covered`, `response_wakes`, `old_timer`, `next_progress_timeout` and `terminal_trace`.
Dropping a delivered but unread value retires the handle and preserves the decision.
`disposed_trace` excludes later reads. `drive_drain` requires a release opportunity for
each charged owner. `delivered_balance` covers arbitrary post-acceptance actions.
A genuinely lost handle can retain charges. There is no remote cancellation action.

* `up-l2/api.adoc` 303–483, `dsn~communication-layer-rpc-server-response-correlation~1`,
  `dsn~communication-layer-rpc-client-call-options-ttl~1` and
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1`.
* `up-l2/execution/notifications-abandonment-and-timers.adoc` 46–115, 275–374, 508–584,
  `req~sdk-owned-frame-async-kept-pending-notification~1`,
  `req~sdk-owned-frame-async-kept-abandon-owners-at-most-once~1` and
  `req~sdk-owned-frame-async-kept-committed-result-stands~1`.
* `basics/error_model.adoc` 166–183 and
  `up-l2/streamer/loss-accounting-and-rpc-errors.adoc` 469–484.

## Checked carriers and bounded work

[Wire](../UPProtocol/Spec/Execution/Wire.lean) assumes normalized hosts, checked scalar
widths and in-range protobuf inputs. Instance zero fails checked use even in a filter.
Service type zero is legal. [Carrier](../UPProtocol/Spec/Execution/Carrier.lean) checks
message roles, exclusive headers, UUIDv7 and trace syntax before binding limits.
See `shape_iff` and `admitted_roles` for the corresponding obligations. A Publish
may restrict the destination authority with all four numeric wildcards. Serialized data
always includes its encoding. See `basics/uri.adoc` 203–283, `basics/uattributes.adoc`
234–334, 435–447 and the message-specific rules in the validation table at 817 ff.

Metadata reuse needs valid parsing, unchanged meaning, a fit and no pending update.
Rebuild placement independently. The `Routes.collision` fixture changes byte order on
an unchanged layout. Binding observations supply conversion bytes, native held-view or
source-access admission, and changed coverage. The model checks the choice and drops a
stale protection claim. It does not prove physical storage, synchronization or ABI facts.
See `up-l2/streamer/egress-metadata-and-invariants.adoc` 24–59 and
`req~up-streamer-carrier-metadata-convert-or-refuse~1`, plus
`up-l2/streamer/forwarding-and-payloads.adoc` 664–715.

[Streamer](../UPProtocol/Spec/Execution/Streamer.lean) models a locked route, one reverse
reservation and one writer. `Route.capacity` bounds all forward slots. `Route.slots` bounds
only retention. A take charges a slot through preparation, parking, outstanding submit and
discard cleanup. Transfer or explicit release returns it. Exhaustion leaves ingress untaken.
A successful reverse call holds its own reservation until `reverseDone`. The allocation key
abstracts a fresh response UUID. See `sent_valid` and `unreserved_loss`.

* [Conservation](../UPProtocol/Thm/Execution/Conservation.lean) proves `trace_balanced` and
  `accounted` from activation. Admission history, primitive increments and reverse calls
  are independent observations. A fabricated hole fails `aligned`. The unbounded journal
  is proof history. The diagnostic counter projection saturates at UInt32 maximum.
* [Journal](../UPProtocol/Thm/Execution/Journal.lean) proves immutable decisions, gate
  latching and the parked bound. [Retry](../UPProtocol/Thm/Execution/Retry.lean) charges
  one abstract unit per worker action. `containment`, `right_turn` and `shared_slots`
  cover one interleaved pass with reserved budgets. `scheduled_drain` assumes sufficient
  dedicated start/return pairs. There is no wall-time bound or fairness guarantee.
  See `up-l2/streamer/egress-metadata-and-invariants.adoc` 525–550 and 724–759.

## Decision index for A09 and W637

Each S number below refers to the A09 specification finding. These decisions apply to the
modeled paths. A witness for a policy choice shows why an extra premise matters.

### S01–S04 · Streamer

See the [handoff proofs](../UPProtocol/Thm/Execution/Streamer.lean). Paths in this section
are under `up-l2/streamer/` except for the dispatcher chapter.

* **S01** · `per-frame-checks-and-filters.adoc` 315–334, 376 and
  `up-l2/dispatchers/README.adoc` 416–422 give expiry priority at TTL + 2 or later.
  This implementation also refuses at +1. Next come gate, source reservation, shape and
  width, metadata, payload representation or filter, payload size, token size and unreadable
  clock. `expiry_first` and `simultaneous` check the intersection. The reverse route
  independently checks reservation, generation, gate and capacity.
* **S02** · `loss-accounting-and-rpc-errors.adoc` 95–108, 282, 440–443 and
  `req~up-streamer-discard-only-listed~1` close the retry list. `retry_stop` and
  `final_retry` charge one send failure for ineligibility or exhaustion. The reason
  selects the code. A next-hop format rejection gives InvalidArgument on an open route.
  On an open route, expiry first detected at a failed return prevents parking. The send
  failure counts once and reports DeadlineExceeded. See `expired_failure` and line 103.
* **S03** · `per-frame-checks-and-filters.adoc` 52–70 distinguishes the Streamer window
  from receiver expiry. `workers-and-route-gates.adoc` 431–435 and 628 settle gate races.
  `closed_start`, `commit` and `closed_failure` distinguish a blocked start, in-flight
  success and in-flight failure. The latter counts send failure and returns Unavailable.
  The time check during a suspended submit needs transport cooperation. `late_offer`
  assumes a TTL interlock at return. `handoff_clock` records a late completed weak-leg
  transfer as physical and a violation. `duplicate_physical` exposes lost acknowledgments.
* **S04** · `loss-accounting-and-rpc-errors.adoc` 392, 445–448 and 637 exclude malformed
  frames from RPC accounting. `malformed_table` records a route fault only. An identifiable
  request with impossible correlation incurs an unsent report and zero reverse calls.
  See `dsn~dispatcher-rpc-error-response-unsent-accounted~1` in the dispatcher chapter
  and `req~up-streamer-rpc-response-not-sent-counted~1` in the loss chapter.

### S05–S08 · Shared subscriptions

[Subscription](../UPProtocol/Spec/Execution/Subscription.lean) serializes one topic with
authenticated client identities and a monotone tick before business events. The holder
and observer roles are independent. A v4 cancellation stops holder notices immediately.
Reset snapshots each role, clears storage, then notifies both, even on a tracked refusal.
See [Subscription proofs](../UPProtocol/Thm/Execution/Subscription.lean). Source paths
here are under `up-l3/usubscription/` unless qualified.

* **S05** · `v3/README.adoc` 189–204 and 281–291,
  `req~usubscription-v3-unsubscribe-subscribe-pending~1`. A pending cancellation
  sends a stop even with survivors. `shared_teardown` ignores the superseded start
  in both reply orders. A surviving client explicitly repeats after confirmation.
  `nonmember_stop` contrasts the literal topic rule with `member_guard`. V4 requires
  the last member, as `remaining_prevents_stop` proves. An exceeded v3 renewal removes
  that row immediately. Returning off is policy under `v3/README.adoc` 127–160.
* **S06** · `up-core-api/uprotocol/core/usubscription/v3/usubscription.proto` 45–48,
  99–116 and 174–209 retains stale subscriber comments. The reserved field and
  `v3/README.adoc` 162–178, 269–274 govern
  [relay bytes](../UPProtocol/Spec/Execution/SubscriptionWire.lean).
  `subscriber_comment_witness`, `identity_is_source` and `v3_reserved` locate identity in
  the source. V3 nests period field 3 inside field 3. The details helper accepts pre-encoded
  Any values. The shared relay omits producer-specific details. V4 uses direct fields.
* **S07** · `v4/overview-and-subscriber.adoc` 341–413,
  `req~usubscription-v4-subscribe-remote-response~1` and
  `v4/topics-states-and-notifications.adoc` 166–258. Admit off, pending and active.
  Malformed success grants no failure resend. `stale_episode` excludes prior episodes.
  `earlier_success` and `renewal_order` show the residual ordering choice for overlapping
  starts. By default each live reply applies to every surviving holder. `newestOnly`
  is a separate supersession experiment. `applicable_success` states the premises.
* **S08** · `v4/overview-and-subscriber.adoc` 99–112, 341. A shared service handles
  same-host bridging locally. A distinct publisher-domain instance receives the relay.
  `shared_service` and `relay_exact` check the distinction.

`past_renewal` and `rejected_reply` implement the v4 no-change rule at the peer.
See `req~usubscription-v4-subscribe-expiration-extension-past-no-update~1` and lines
298–334 of the v4 overview. The default upstream lease is indefinite. The fastest period
wins, with omission dominant. `mixed_expiry` checks two holders. Sampling is an illustrative
local consumer, separate from static route activation. Volatile cursors stay out of changes.
See `v4/topics-states-and-notifications.adoc` 274 and
`v4/reset-objects-and-sequences.adoc` 35–112, 152–214 and 307–356.

[Service](../UPProtocol/Thm/Execution/Service.lean) proves `scheduled_attempts` for any
finite retry count under continuing demand and scheduled tick, timer, queue and retry
actions, with no intervening reply or cancellation. `service_reachable` covers both kinds.
`idle_reads` demonstrates the limit. V4 uses five minutes, v3 at least five minutes.
See `req~usubscription-v4-remote-retry-indefinitely~1` and `v3/README.adoc` 687–710.

### S09–S12 · Discovery

[Discovery](../UPProtocol/Spec/Execution/Discovery.lean) takes authenticated child and
root responses. See the [search proofs](../UPProtocol/Thm/Execution/Discovery.lean).
Paths here are under `up-l3/udiscovery/v3/` unless qualified.

* **S09** · `client.adoc` 162 still names a format absent from
  `up-core-api/uprotocol/uoptions.proto` 220–290. `format_not_encoded` and
  `registry_needed` distinguish external format knowledge from the five descriptor fields.
  Check the ID against the URI. Preserve resources and optional permission. Default an
  omitted level to zero only during authorization, as local policy.
* **S10** · `service.adoc` 48–52, 99–120, 137–174 and `client.adoc` 164–212.
  Validate before permission and lookup. Search local to root even after a hit. Retain
  the closest live copy before filtering visibility. Return all visible matches and deny
  all-restricted matches. See `nearest_authority`, `authorized`, `denied_miss` and
  `no_partial_return`. Only FindServices has the recursive authority stub rejection.
  `outbound` computes a positive remaining budget. Parent scheduling is external.
* **S11** · `service.adoc` 107–120, 167–174, 201–210. Parent cache residence uses the
  shorter positive limit after converting seconds to milliseconds. Zero response TTL is
  defensive. `transit_changes_hit` compares origins. `subsecond_response` shows why
  renewing the original TTL can extend validity. `resolved_lifetime` bounds emission by
  metadata validity. Less than a whole second fails the response with Unavailable by
  policy. Replication uses invocation time and both positive limits.
* **S12** · `service.adoc` 212–240 and 315–393,
  `dsn~discovery-data-reconciliation-not-found~2`. Mixed removal returns NotFound.
  `mixed_delete` exhibits permitted rollback choices. This profile rejects repeated keys
  in an update. `snapshot_complete` and `omitted_row` replace the entire matching child
  slice. Other failures are logged. `sibling_due` preserves independent child schedules.
  `two_hops` transmits actual changes with a subtree grant. The caller drains the outbox
  in order, one record per RPC. Topology authentication and network delivery are inputs.

### S13 · uTwin

[Twin](../UPProtocol/Spec/Execution/Twin.lean) and [proofs](../UPProtocol/Thm/Execution/Twin.lean)
follow `up-l3/utwin/v2/README.adoc` 114–148, 163–217 and 228–243,
`req~utwin-store-last-published-event~1` and `req~utwin-getlastmessages-permissions~1`.
`latest_arrival` covers the raw replacement fold. Managed ingress and restore validate
the source and UUID. `presence` couples encoding to data even for present empty bytes.
`get_key` checks local and peer hits. Remote success need not be newer. Stale local reuse
after a failed lookup is configurable. `malformed_ok` rejects invalid external successes.

`batch_choices` permits one response per occurrence or distinct key, independently
accepting or rejecting the empty batch. Clients use `findResult` by topic. The decoded
field round trip and the full 74-byte `Cache.fixture` cover the untargeted Publish subset
of `up-core-api/uprotocol/core/utwin/v2/utwin.proto` 49–70 and the v1 message descriptors.
The adapter assumes a protobuf decoder. General wire parsing is outside this model.

## Additional rule anchors by proof

* `decoded_error` and `absent_status` — `dsn~service-error-model-failed-rpc-status-available~1`
  and `dsn~up-attributes-response-commstatus-default~1`.
* `scheduled_drain` and `expiry_first` — `dsn~dispatcher-retry-bounded~1` and
  `dsn~dispatcher-rpc-error-commstatus-deadline-exceeded~1`.
* `closed_failure` and `no_recount` — `req~up-streamer-gated-rpc-unavailable~1` and
  `req~up-streamer-limit-refusal-no-recount~1`.
* `copy_bound` and `trace_fits` — `req~up-streamer-byte-identity~1` and
  `req~up-streamer-overflow-policy~1`.
* `applicable_success` and `renewal_exception` —
  `req~usubscription-v3-subscribe-remote-response~1` and
  `req~usubscription-v4-subscribe-unsubscribe-pending~1`.
* `remaining_prevents_stop` and `shared_v4` —
  `req~usubscription-v4-unsubscribe-subscribe-pending~1` and
  `dsn~usubscription-v4-state-machine-remote-unsubscribe~1`.
* `nearest_authority` and `no_partial_return` —
  `dsn~discovery-getservicetopics-wildcard-support~1` and `dsn~discovery-recursive-async~2`.
* `mixed_delete` — `dsn~discovery-setservicetopic-remove~2`.
