# Execution guide

This finite model targets the sealed up-spec tree
`1563402e7290b88b8e19908e86b6adb57441df1e` (v0.5.0).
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
| Neutral RPC | `Spec/Execution/Wire.lean`, `Spec/Execution/Rpc.lean`, `Thm/Execution/Rpc.lean` | `up-l2/api.adoc:303-538`, `basics/error_model.adoc:112-214`, `basics/uattributes.adoc:511-582,644-792`, `up-l1/utransport.adoc:491,675`, `up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:734-742,832-848`, `up-l2/execution/notifications-abandonment-and-timers.adoc:49-128,269-390,521-587,660-682` |
| Rust Profile RPC | `Spec/Profile/Execution/Rpc.lean`, `Thm/Profile/Execution/Rpc.lean` | `safety/requirements/up-rust/up-l2/api/{rpc-deadlines-and-correlation,rpc-response-checks,rpc-response-admission-and-outcomes,rpc-server-requests,rpc-server-refusals-and-sets}.adoc`, `safety/requirements/up-rust/up-l1/runtime/{allocation-waits-clocks-and-qos,lease-drops}.adoc`, `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc` |
| Streamer & Carrier | `Spec/Execution/Carrier.lean`, `Spec/Execution/Streamer.lean`, `Thm/Execution/{Streamer,Journal,Retry,Conservation}.lean` | `up-l2/dispatchers/README.adoc:70-97,133-216,317-441`, `up-l2/streamer/{per-frame-checks-and-filters,workers-and-route-gates,loss-accounting-and-rpc-errors,egress-metadata-and-invariants,forwarding-and-payloads}.adoc` |
| Shared Subscriptions | `Spec/Execution/SubscriptionWire.lean`, `Spec/Execution/Subscription.lean`, `Thm/Execution/{Subscription,Service}.lean` | `up-l3/usubscription/v3/README.adoc:162-321,543,681-704`, `up-l3/usubscription/v4/{overview-and-subscriber,reset-objects-and-sequences,topics-states-and-notifications}.adoc`, `up-core-api/uprotocol/core/usubscription/{v3,v4}/usubscription.proto` |
| Discovery | `Spec/Execution/Discovery.lean`, `Thm/Execution/Discovery.lean` | `up-l3/udiscovery/v3/{client,service}.adoc`, `up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto` |
| uTwin | `Spec/Execution/Twin.lean`, `Thm/Execution/Twin.lean` | `up-l3/utwin/v2/README.adoc:114-261`, `up-core-api/uprotocol/core/utwin/v2/utwin.proto:32-74` |

## Neutral RPC from creation to disposal

[Wire](../UPProtocol/Spec/Execution/Wire.lean) reuses the signed 32-bit wire status
representation from `UPProtocol.Spec.Basics.Proto` (`RawCode := Int32`, `ReceivedStatus`) so
unrecognized wire status codes (such as `17` or `-1`) propagate intact to callers without
collapsing to `Ok` or `Unknown`, while outbound provider codes remain canonical `UCode`.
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
  keeps already-committed outcomes unchanged, and ignores later recovery. `stepInstant` runs all
  eligible equal-time arrivals at `t = D` before the closing phase at `D`.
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

* **Refusal precedence (`req~up-streamer-refusal-cause-precedence~1`):** `refusal` evaluates
  strictly in the order: (1) `expired` (`DeadlineExceeded`), (2) `clock` (`Internal`),
  (3) `gated` (`Unavailable`), (4) static `limits` (unreserved source, envelope shape/width,
  metadata reuse/conversion, native or encoding filter, payload size, token size). Proven
  exhaustively by `refusal_precedence`. `Frame.status` uses `Option RawCode` (retaining signed
  32-bit unrecognized response codes).
* **Final-on-success submit & unified post-failure decision:** Eligibility is sampled at submit
  start. A completed `.success` is ALWAYS final (`commit`, `handoff_clock`): neither gate
  changes nor elapsed time during an in-flight submit cause loss, violations, or RPC errors.
  Failed dispositions (`.failure` and `.ackLost`) share `postFailure`: `expired` (`DeadlineExceeded`)
  -> `clock` (`Internal`) -> closed-gate `.failed .unavailable` (`Unavailable`) -> retry
  eligibility. Both counter bucket and RPC status code derive from this single decision.
* **Eviction victim & parked rescan:** `victimCause` classifies an evicted ticket under the full
  precedence order (`expired` -> `clock` -> `gated` -> `full`). `sweep` (`Event.drain`) rescans
  any non-invoked parked ticket under `expired` -> `clock` -> `gated` even on an open route.
* **Conservation & bounded work:** [Conservation](../UPProtocol/Thm/Execution/Conservation.lean),
  [Journal](../UPProtocol/Thm/Execution/Journal.lean), and
  [Retry](../UPProtocol/Thm/Execution/Retry.lean) prove `trace_balanced`, `accounted`,
  `trace_fits`, `containment`, `shared_slots`, and `scheduled_drain`. Unreserved frames are
  counted Streamer-wide by `ingest` without touching any route (`foreign_untouched`).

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
  indivisible unit in strict order `localAuth > childReplicated > parentFresh > parentCached`,
  breaking ties by `updateSeq` (higher wins) and `branchPriority` (lower wins), invariant under
  list reordering (`outranks_wins_either_order`). Incoming `.parent`/`.root` hop rows are
  promoted to `.parentFresh` so fresh parent responses supersede older cached copies.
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
  permissions, or lookups (`batch_rejects_any_invalid`). Any method URI, wildcard, or zero-
  instance key rejects the entire call with `InvalidArgument`. Concrete keys retain configurable
  empty and deduplication policies (`batch_choices`).
* **Cache integrity & wire fixture:** `latest_arrival`, `key_integrity`, `get_key`, `presence`,
  `malformed_ok`, `field_round_trip`, and the 74-byte `Cache.fixture` verify the untargeted
  Publish profile.

## Proof boundaries and assumptions

* Host URI grammar, scalar widths, protobuf wire decoding, authenticated caller identities,
  and physical memory / cryptographic verification are modeled as typed inputs at module
  boundaries rather than derived from platform or hardware implementations.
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
  `dsn~discovery-recursive-async~4`). `Discovery.Provenance` models all five provenance ranks
  including `directGrantee`; `upwardCandidates`, `upwardWinner`, `upwardReplicate`,
  `reconciliationSnapshot`, `reconciliationResolve`, and `upwardRemovalNeeded` exclude
  parent-derived records while preserving local query serving (`upward_replicate_branch_only`,
  `reconciliation_snapshot_excludes_parent`, `reconciliation_stage4_scope`,
  `reconciliation_parent_only_not_found`, `parent_cache_triggers_upward_removal`). A
  child-recognized parent reconciliation `GetServiceTopics()` read (`isReconciliationRead`)
  takes precedence over `recursive`: even with `recursive = true` and `authority_name = "*"`,
  `ascends` is `false`, `outbound` is `none`, and lookup stays local-only over ranks 1–3
  (`reconciliation_precedes_recursive`), whereas an ordinary authorized recursive wildcard query
  ascends and waits for parent completion (`ordinary_recursive_wildcard_ascends`). `visitTimed`
  models `t == D` non-expiry and failed deadline-clock expiry
  (`discovery_exact_deadline_and_clock_failure`).
* `req~usubscription-v4-remote-stale-stop-repair~2` and
  `req~usubscription-v4-remote-stale-start-repair~2` match the positive confirmation model.
* Every execution SID and `path:line` citation resolves identically in
  `1563402e7290b88b8e19908e86b6adb57441df1e`.
