# Execution guide

This finite model targets the frozen Stage 5 sealed up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba` (v0.6.0).
Start with the [neutral scenarios](../UPProtocol/Examples/Execution.lean) and
[profile scenarios](../UPProtocol/Examples/Profile.lean), then open the
[neutral specifications](../UPProtocol/Spec/Execution.lean),
[profile RPC specification](../UPProtocol/Spec/Profile/Execution/Rpc.lean), and their
[proofs](../UPProtocol/Thm/Execution.lean) and
[profile proofs](../UPProtocol/Thm/Profile/Execution/Rpc.lean).
All source paths below are relative to the sealed tree. SDK credit is zero.

## Rule-to-transition map

| Domain | Lean spec & proofs | Governing sealed anchors |
| --- | --- | --- |
| Neutral RPC | `Spec/Execution/Wire.lean`, `Spec/Execution/Rpc.lean`, `Thm/Execution/Rpc.lean` | `up-l2/api.adoc` (`dsn~communication-layer-rpc-client-deadline-clock~1`, `dsn~communication-layer-rpc-client-terminal-event~2`, `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`), `basics/error_model.adoc` (`dsn~service-error-model-failed-rpc~3`), `basics/uattributes.adoc` (`dsn~up-attributes-response-commstatus-unrecognized~1`), `basics/uri.adoc` (`dsn~uri-authority-name-length-reject~1`, `dsn~uri-host-only-reject~2`), `up-l1/utransport.adoc`, `up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc`, `up-l2/execution/notifications-abandonment-and-timers.adoc` |
| Rust Profile RPC | `Spec/Profile/Execution/Rpc.lean`, `Thm/Profile/Execution/Rpc.lean` | `safety/requirements/up-rust/up-l2/api/{rpc-deadlines-and-correlation,rpc-response-checks,rpc-response-admission-and-outcomes,rpc-server-requests,rpc-server-refusals-and-sets}.adoc`, `safety/requirements/up-rust/up-l1/runtime/{allocation-waits-clocks-and-qos,lease-drops}.adoc`, `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc` |
| Streamer & Carrier | `Spec/Execution/Carrier.lean`, `Spec/Execution/Streamer.lean`, `Thm/Execution/{Streamer,Journal,Retry,Conservation}.lean` | `basics/uattributes.adoc` (`dsn~up-attributes-traceparent~3`), `up-l2/dispatchers/README.adoc` (`dsn~dispatcher-loss-cause-reported~2`, `dsn~dispatcher-rpc-error-commstatus-permission-denied~3`, `dsn~dispatcher-rpc-error-commstatus-internal~3`), `up-l2/streamer/{per-frame-checks-and-filters,workers-and-route-gates,loss-accounting-and-rpc-errors,egress-metadata-and-invariants,forwarding-and-payloads}.adoc` (`req~up-streamer-refusal-cause-precedence~2`, `req~up-streamer-dispatch-obligations~2`, `req~up-streamer-rpc-error-response~3`, `req~up-streamer-carrier-metadata-conversion-meaning-preserved~1`, `def~up-streamer-gate-cause-record~1`) |
| Shared Subscriptions | `Spec/Execution/SubscriptionWire.lean`, `Spec/Execution/Subscription.lean`, `Thm/Execution/{Subscription,Service}.lean` | `up-l3/usubscription/v3/README.adoc` (`req~usubscription-v3-remote-max-timeout~1`, `req~usubscription-v3-remote-unsubscribe-max-timeout~1`, `req~usubscription-v3-remote-retry-indefinitely~1`, `req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`, lines 1055–1112), `up-l3/usubscription/v4/{overview-and-subscriber,reset-objects-and-sequences,topics-states-and-notifications}.adoc` (`req~usubscription-v4-remote-stale-stop-repair~2`, `req~usubscription-v4-remote-stale-start-repair~3`), `up-core-api/uprotocol/core/usubscription/{v3,v4}/usubscription.proto` |
| Discovery | `Spec/Execution/Discovery.lean`, `Thm/Execution/Discovery.lean` | `up-l3/udiscovery/v3/{client,service}.adoc` (`def~discovery-upward-candidate-set~1`, `dsn~discovery-query-evaluation-order~2`, `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`, `dsn~discovery-recursive-async~5`), `up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto` |
| uTwin | `Spec/Execution/Twin.lean`, `Thm/Execution/Twin.lean` | `up-l3/utwin/v2/README.adoc` (`req~utwin-interface~1`, `def~utwin-concrete-topic-uri~1`, `dsn~utwin-getlastmessages-nonconcrete-topic-rejected~1`, `dsn~utwin-getlastmessages-batch-correspondence~1`), `up-core-api/uprotocol/core/utwin/v2/utwin.proto:32-75` |

## Neutral RPC from creation to disposal

[Wire](../UPProtocol/Spec/Execution/Wire.lean) reuses the signed 32-bit wire status
representation from `UPProtocol.Spec.Basics.Proto` (`RawCode := Int32`, `ReceivedStatus`) so
unrecognized wire status codes (such as `17` or `-1`) propagate intact to callers without
collapsing to `Ok` or `Unknown`, while outbound provider codes remain canonical `UCode`.
`Wire.Uri.valid` enforces host-only authority grammar and the 128-character length limit
(`validHost`, matching `UPProtocol.Basics.UUri.hostOnly`, `Uri.valid_iff_parts`), alongside
proof-carrying `ValidHost` and `Uri.checked`.
Mismatched decoded `UStatus` candidates are exposed separately in `Delivery.mismatchedDetails`.

[Rpc](../UPProtocol/Spec/Execution/Rpc.lean) tracks logical expiry `D = r.start + r.ttl`
strictly before every other transition:

* **First-event commitment:** `drive` closes any pending tenure strictly past `D` (`now > D`)
  via `closeIfExpired` BEFORE running any action — including `.abandon` and `.lose` — separating
  handle disposal (`dropped = true`) from the immutable decision (`strict_past_deadline_always_expires`).
  `System.step` closes all due pending tenures across both slots (`closeAllDue`) before any
  other slot or server event runs. `.clockFailed` models a failed required deadline-clock read.
* **Neutral arrival classification:** `Response.arrival : ArrivalClass` separates `.terminal`
  (regular response), `.finalRefusal kind` (terminal `Aborted` tagged with `finalRefusalKind`),
  `.advisory kind` (non-terminal advisory keeping the call open and occupying the advisory
  priority slot), and `.refused reason` (admission/wire/unprotected refusal keeping the call
  open and NEVER populating `advisory`).
* **Explicit transport receipt:** `Event.receive` checks `r.start ≤ now ≤ r.start + r.ttl`
  before admitting a request into `System.received`; `Event.dispatch` dispatches ONLY requests
  previously admitted by timely transport receipt.
* **Wait and cleanup guarantees:** `pending_covered`, `response_wakes`, `async_terminal_wakes`,
  `old_timer`, `terminal_trace`, `disposed_trace`, `drive_drain`, and `delivered_balance` cover
  wait registrations, wake-before-retire, and per-owner release conservation.

## Rust Profile RPC

[Profile Execution RPC](../UPProtocol/Spec/Profile/Execution/Rpc.lean) refines neutral RPC
under the `up-rust` safety requirements (verified in
[Profile Execution RPC proofs](../UPProtocol/Thm/Profile/Execution/Rpc.lean)):

* **Dual clock domains & instant serialization:** `ClockSample` separates monotonic time
  (`mono`) from wall time (`wall`). RPC call deadlines, DC1(e) response wire age, and server
  TTL admission use `wall`. Ordinary wall-clock backward adjustments are never reinterpreted as
  monotonic rollback. A failed required wall-clock read (`wall = none`) expires every still-
  pending call once, increments `deadlineClockFailures` without adding any frame refusal count,
  keeps already-committed outcomes unchanged, and ignores later recovery. `stepInstant` runs the
  events of one instant in the caller's serialized order; there is no arrival-first phase.
  Expiry is strict, so at `wall ≤ D` no order (including `closeDue` before a completion) makes
  a timely completion lose, and a completion at exact equality `t = D` is delivered. A pending
  call expires only at `wall > D` or on a failed required read. An empty instant still observes
  its clock sample and closes due calls (`empty_instant_closes`); splitting or merging
  equal-time batches gives the same result (`stepInstant_append`). See
  `up-l2/api.adoc:731-733` (`dsn~communication-layer-rpc-client-terminal-event~2`) and
  `up-l2/api.adoc:819-821` (`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`).
* **Tenure tie first, then applicable membership, then wall-clock TTL:** `deliverIngress` is
  the ONLY external response arrival entry point (there is no `.response` slot action). Full
  tenure tie (slot, tenure, sent, request correlation, peer identity, peer incarnation) executes
  FIRST outside the slot: mismatches count `peerTieMismatch` and leave `lastOrdinary` and
  `timeoutDiag` completely untouched (`peer_tie_mismatch_leaves_slot_untouched`). After a
  successful tie, applicable pre-substitution declared-sender membership (non-explicit-only E2E
  route with empty raw source authority) runs BEFORE wall-clock/TTL checks
  (`membership_short_circuits_wall_clock`).
* **Single response TTL & wire bridge:** `ArrivalEvidence` uses `ev.response.ttl` as the sole
  response TTL. Zero TTL skips wall-clock sampling and never expires (`zero_ttl_never_expires_or_reads_clock`).
  Positive TTL uses wall time independently of call deadline (`dc1e_rejects_aged_response_before_deadline`)
  and agrees with `UPProtocol.Wires.Rpc.timeVerdict` consumed by
  `UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated` (`serialized_wire_agrees_with_profile_age`).
* **Plain and protected wire admission & unified ledger:** Plain-route non-OK responses complete
  directly; plain-route OK responses with absent payload obey `allowAbsentPayload`; plain-route
  OK responses with present payload require wire acceptance. Protected verdicts are checked for
  consistency against outer `commstatus` and body (`protectedVerdictConsistent`). Every refusal
  exit debits `IngressCounters.totalClientRefusals` by exactly 1 under its exact deciding cause
  (`deliverIngress_refusal_conservation`).
* **Ordered 4-step server admission & completion:** `ServerRequest` is distinct from outbound
  `Invocation`/`Request`. `serverAdmit` runs Step 1 (zero-TTL / unreadable clock / expired),
  Step 2 (payload admission & protected-native preflight, refusing protected empty requests),
  Step 3 (E2E wire check), and Step 4 (payload decode) in strict short-circuit order, counting
  each cause separately and recording sent or unsent answers. `serverComplete` completes active
  handlers with explicit sent/unsent answer accounting.
* **Lease ownership:** `leaseHeld = true` blocks slot reuse even after `observe` and full
  owner `cleanup` until explicit `dropLease` (`live_lease_blocks_reuse`,
  `dropped_lease_allows_reuse`).

## Streamer and Carrier

[Carrier](../UPProtocol/Spec/Execution/Carrier.lean) and
[Streamer](../UPProtocol/Spec/Execution/Streamer.lean) model one locked route, one reverse
reservation, and one writer:

* **Single-sourced traceparent validation (`dsn~up-attributes-traceparent~3`):**
  `Carrier.traceValid` delegates directly to `UPProtocol.Basics.traceValueOptional`
  (proven equivalent for all strings by `traceValid_iff_basics`, rejecting controls, spaces,
  newlines, and NUL even in later-version extensions in `traceValid_controls_and_versions`).
* **Refusal precedence (`req~up-streamer-refusal-cause-precedence~2`):** At route-scoped
  decision points (after route identification), `refusal` evaluates strictly in the order:
  (1) `expired` (`DeadlineExceeded`), (2) `clock` (`Internal`), (3) `gated` (`Unavailable`),
  (4) static `limits` (unreserved source, envelope shape/width, metadata reuse/conversion,
  native or encoding filter, payload size, token size, route authorization). Proven
  exhaustively by `refusal_precedence`. `Frame.status` uses `Option RawCode` (retaining signed
  32-bit unrecognized response codes).
* **Final-on-success submit & unified post-failure decision:** Eligibility is sampled at submit
  start. A completed `.success` is ALWAYS final (`commit`, `handoff_clock`): neither gate
  changes nor elapsed time during an in-flight submit cause loss, violations, or RPC errors.
  Failed dispositions (`.failure` and `.ackLost`) share `postFailure`: `expired` (`DeadlineExceeded`)
  -> `clock` (`Internal`) -> closed-gate `.gatedFailed status` (preserving the underlying
  next-hop failure detail, counting once in the egress send-failure bucket with zero gated
  count, and answering `Unavailable` even on format rejection;
  `closed_failure_preserves_detail_and_precedence`) -> retry eligibility.
* **Semantic metadata conversion verification:** `MetadataSemantics`, `conversionSound`,
  `limitsUnder`, `witnessedUnder`, and `faithfulUnder` relate ingress and egress meanings,
  layouts, protection contexts, and covered-input changes (`transfer_faithfulUnder`,
  `corrupt_conversion_rejected`, `metadata_c3_regression`).
* **Eviction victim & parked rescan:** `victimCause` classifies an evicted ticket under the full
  precedence order (`expired` -> `clock` -> `gated` -> `full`). `sweep` (`Event.drain`) rescans
  any non-invoked parked ticket under `expired` -> `clock` -> `gated` even on an open route.
* **Conservation, bounded work & unreserved generation evidence:**
  [Conservation](../UPProtocol/Thm/Execution/Conservation.lean),
  [Journal](../UPProtocol/Thm/Execution/Journal.lean), and
  [Retry](../UPProtocol/Thm/Execution/Retry.lean) prove `trace_balanced`, `accounted`,
  `trace_fits`, `containment`, `shared_slots`, and `scheduled_drain`. Unreserved frames are
  counted Streamer-wide by `ingest` without touching any route (`foreign_untouched`), recording
  an `UnreservedEvent` in `Streamer.unreservedLog` with explicit `GenerationResult` (correlated
  `ErrorReply` and `InvalidArgument` status on success, or `.failed` on unavailable ID source or
  unusable request attributes), zero transport calls, and one unsent report
  (`ingest_unreserved_request_generated`, `ingest_unreserved_request_gen_failed`,
  `report_id_source_unavailable`).

## Shared Subscriptions

[SubscriptionWire](../UPProtocol/Spec/Execution/SubscriptionWire.lean) and
[Subscription](../UPProtocol/Spec/Execution/Subscription.lean) model one topic across v3 and v4:

* **Membership-required v3 & v4 stops:** `stopDue` ALWAYS requires membership (`member_guard`):
  a nonmember never sends a stop or supersedes a pending start. A genuine pending v3 holder
  still sends one stop even with survivors; v4 requires the last holder.
* **Single current Subscribe attempt:** Each topic maintains at most ONE live `.start` attempt.
  Issuing a newer `.start`, issuing a `.stop`, or emptying holders supersedes earlier starts
  (moving them to `supersededStarts`), preventing superseded replies from deciding status or
  retrying. Joining checks `s.now ≤ c.due`, preventing reuse of an already-expired live flag.
* **Last v4 holder expiry teardown:** In v4, when the last holder expires in `advance` while
  residual active or pending peer interest remains (and neither a finite upstream expiration
  already ended nor a stop is already outstanding), `advance` issues ONE remote Unsubscribe.
* **Transport ordering across reset & v4 unordered-peer repairs:** `reset` clears all local and
  remote subscription tables while preserving external transport causal ordering (`seq`,
  `peerSeq`). Under `orderedPeer = true`, pre-reset in-transit commands remain strictly older
  than post-reset commands. Under `orderedPeer = false`, v4 implements all three unordered-peer
  repairs (stale stop confirmation, stale `SUBSCRIBED` after confirmed stop, and first
  qualifying stale weaker `SUBSCRIBED` with echoed-topic validation and duplicate suppression).
* **Wire relay & decoded boundary:** `issue` queues calls and transit packets ONLY when
  `encodeCall` produces a valid `Relay`; `runChecked` enforces `Policy.activate`. `Reply.success`
  validates echoed topic equality against `p.topic`. `decodeTimestamp` rejects negative values,
  out-of-range nanos, and off-grid sub-millisecond nanos. Subscriber identity in v3 is carried
  in the RPC source UUri (`usubscription.proto` lines 45–48, 179–183), not reserved field 2.
* **Topology separation for sampling:** `Policy.remoteForwarding` (cross-host or v4
  cross-transport/cross-implementation forwarding) governs downsampling independently of
  `Policy.remote` (distinct peer requiring remote RPCs), so shared-instance cross-transport
  subscriptions honor requested sampling periods without sending self-RPCs.

## Discovery

[Discovery](../UPProtocol/Spec/Execution/Discovery.lean) models recursive lookup, replication,
and child reconciliation:

* **Half-open lifetimes from creation/origin:** `fresh` (`received ≤ now < untilMs`) and
  `current` (`invoked ≤ now < expires`) are strictly half-open. `fromParent` ALWAYS bounds both
  residence and metadata from response creation time (`residence_bound`), never from receipt.
  `replicate` flushes expired replicas before existence checks.
* **Strict provenance ranking:** `unique` selects the highest-ranked record per key as an
  indivisible unit across all five provenance classes in strict order
  `localAuth > directGrantee > childReplicated > parentFresh > parentCached`. `updateSeq` is
  compared only within one `(provenance, writer)` slot, where the latest wins. Across slots the
  winner is decided by rank, then lower `branchPriority`, then lower writer ID, regardless of
  `updateSeq` (`Entry.outranks`; `up-l3/udiscovery/v3/service.adoc:389-391`). For any two
  same-key entries
  where `a.outranks b = true`, `bestForKey` selects `a` in both `[a, b]` and `[b, a]`
  (`outranks_wins_either_order`; `unique` preserves first-seen key order and equal-rank ties
  retain the later candidate). On incoming `.parent`/`.root` hops, `markFreshHop` makes EVERY
  incoming row `.parentFresh`: parent-local `.localAuth`, `.directGrantee` and
  `.childReplicated` provenance never enters the child's own branch, and older `.parentCached`
  copies are superseded.
* **Integrated budget-aware refresh:** `Search` retains original `createdAt` and `deadline`.
  `visit ... (.finish refresh)` runs `resolveWith` with the remaining call budget. When budget
  is exhausted (`remaining = 0`) on a subsecond winner, it fails with `DeadlineExceeded`. Any
  refreshed candidate MUST match key, `fresh now`, `matchesItem q`, non-stale provenance, and
  is re-checked for caller visibility (`authorized_resolveWith`).
* **Full-scope reconciliation:** `reconcile` requires `fullScope = true` before replacing a
  child slice or flushing on `NotFound`. Without full-scope visibility assurance, both
  `.success` and `.failure .notFound` log an error and preserve unexpired cached data
  (`filtered_preserves_cache`). Full-scope snapshots compute lifetimes from response `origin`.

## uTwin

[Twin](../UPProtocol/Spec/Execution/Twin.lean) models managed ingress and `GetLastMessages`:

* **Pre-lookup whole-batch validation:** `batch` checks `ks.all Uri.topic` BEFORE deduplication,
  permissions, or lookups (`batch_rejects_any_invalid`). Because `Wire.Uri.valid` enforces both
  `instanceId ≠ 0` and canonical host-only grammar + 128-character authority length (`validHost`),
  any invalid host (e.g., `"a*b"` or a 129-character authority), method URI, wildcard, or
  zero-instance key rejects the entire call with `InvalidArgument`
  (`def~utwin-concrete-topic-uri~1`, `dsn~utwin-getlastmessages-nonconcrete-topic-rejected~1`).
  Concrete keys retain configurable empty and deduplication policies (`batch_choices`).
* **Cache integrity & wire fixture:** `latest_arrival`, `key_integrity`, `get_key`, `presence`,
  `malformed_ok`, `field_round_trip`, and the 74-byte `Cache.fixture` verify the untargeted
  Publish profile.

## Proof boundaries and assumptions

* Host URI grammar and the 128-character authority limit are enforced directly at the decoded
  `Execution.Uri.valid` / `Uri.checked` boundary (delegating to `UPProtocol.Basics.UUri.hostOnly`);
  upstream scalar wire-width decoding, protobuf byte parsing, authenticated caller identities,
  and physical memory / cryptographic verification remain modeled as typed inputs at module
  boundaries (and egress metadata conversion soundness is parameterized explicitly by
  `MetadataSemantics`).
* Neutral layers (`UPProtocol/Spec/Execution/*`) never import profile or safety modules and
  never cite `safety/` requirements.
* Finite scheduler traces (`Service.scheduled_attempts`, `Retry.scheduled_drain`) prove progress
  under stated service assumptions; they do not establish platform scheduling fairness.

## Additional execution invariants

* `dsn~dispatcher-rpc-error-commstatus-permission-denied~3` and
  `dsn~dispatcher-rpc-error-commstatus-internal~3`. `Streamer.Cause.routeUnauthorized` maps
  route-only send authorization denial to `UCode.permissionDenied`, and unmapped send failures
  (such as `UCode.outOfRange`) map to `UCode.internal` while `UCode.unknown` remains
  `UCode.unknown` (`route_permission_denied_and_internal_fallback`).
* Upward discovery replication and reconciliation scoping (`def~discovery-upward-candidate-set~1`,
  `dsn~discovery-upward-replication-branch-winner~1`,
  `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
  `dsn~discovery-upward-replication-last-winner-removed~1`,
  `dsn~discovery-query-evaluation-order~2`, `dsn~discovery-getservicetopics-wildcard-support~3`,
  `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
  `dsn~discovery-recursive-async~5`). `Discovery.Provenance` models all five provenance ranks
  including `directGrantee`; `upwardCandidates`, `upwardWinner`, `upwardReplicate`,
  `reconciliationSnapshot`, `reconciliationResolve`, and `upwardRemovalNeeded` exclude
  parent-derived records while preserving local query serving (`upward_replicate_branch_only`,
  `reconciliation_snapshot_excludes_parent`, `reconciliation_stage4_scope`,
  `reconciliation_parent_only_not_found`, `parent_cache_triggers_upward_removal`). A
  child-recognized parent reconciliation `GetServiceTopics()` read (`isReconciliationRead`)
  takes precedence over `recursive`: even with `recursive = true` and `authority_name = "*"`,
  `ascends` is `false`, `outbound` is `none`, and lookup stays local-only over ranks 1–3
  (`reconciliation_precedes_recursive`), whereas an ordinary authorized recursive wildcard query
  ascends and waits for parent completion (`ordinary_recursive_wildcard_ascends`), with
  Stage 5 `dsn~discovery-recursive-async~5` requiring parent `PermissionDenied` or unassured
  parent visibility to terminate as a failed branch rather than partial success, `NotFound`, or
  stage-4 `PermissionDenied`. `visitTimed` models `t == D` non-expiry and failed deadline-clock
  expiry (`discovery_exact_deadline_and_clock_failure`).
* `req~usubscription-v4-remote-stale-stop-repair~2` and
  `req~usubscription-v4-remote-stale-start-repair~3` match the positive confirmation model
  (under Stage 5 `~3`, no-client withdrawal requires both a present matching echoed `topic` and
  admissible `SUBSCRIBED` status; omitted or mismatched echoed `topic` triggers zero stops).
* Every execution rule SID cited above resolves in the frozen Stage 5 sealed tree
  `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`; rule SIDs (not bare line numbers) serve as the
  normative traceability anchors for the execution proofs.
