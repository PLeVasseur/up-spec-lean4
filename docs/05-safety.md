# 05 · A protected Publish route

Start with the [executable scenarios](../UPProtocol/Examples/Safety.lean). The push receiver
has one queue slot. A frame created at wall time 10 with TTL 5 is still timely at 15. At 16
it expires before enqueue, leaving room for the next frame. The application receives 8.
On pull, the binding can report the first arrival before the element discovers expiry at
acquisition. The monitor and the application therefore observe different events.

The [definitions](../UPProtocol/Spec/Safety.lean) and [proofs](../UPProtocol/Thm/Safety.lean)
model a serialized Publish receiver with one publisher, private snapshots and a separate
decoded-owner pool. The tutorial decoder maps empty bytes to zero and `[1, x]` to octet `x`.
Native traffic, RPC delivery, multi-publisher operation and allocator implementations lie
outside this composition. The request window below is an independent comparison.

## Setup and evidence

[Startup](../UPProtocol/Spec/Safety/Startup.lean) checks one transport. Its endpoint keys must
be unique. Endpoints sharing a route ID must agree on reliability, overflow choice and history
(`entry_consistent`, `entry_shared`). `SharedDecl.resolve` fills omitted shared settings from
the supplied defaults. The route comparison uses resolved values and models drop-oldest and
drop-newest. Depth, priority and deadline are checked against each endpoint's own offer.
See `req~ssr-qos-consistent-declarations~2` and `req~ssr-qos-consistent-overflow~2`.

### What each mode changes

[Strict mode](../UPProtocol/Spec/Safety/StrictMode.lean) runs ordinary checks in every mode.
The table assumes enough report storage wherever reporting applies.

| Mode | Local policy | Effect of a forbidden or denied finding |
| --- | --- | --- |
| Off | Skipped | No policy finding or stored report |
| Report | Recorded | Appears in the report without a policy refusal |
| Enforce | Enforced | Names the refusal and stores the report |
| Locked | Enforced with the image selection fixed | Same refusal and reporting as Enforce |

Warnings never block. An ordinary failure can still refuse a Report or Off build.
`buildRoute` selects an ordinary cause first. A setup also records enforcing policy
refusals alongside ordinary failures (`buildErrors`). For example, removal of the package
offer from the claim-free `functional` example permits a build in Off and Report. Off
skips the finding. Report records it. Enforce and Locked refuse on that exact finding.
The RF2 and RF3 examples put a denial on a route. The non-route denial passed directly
to `dispatch` is synthetic (`denied_is_declared`, `req~ssr-strict-init-only~1`).

### Claims and packages

In every mode, **a successful build implies established support for each required timing
or assurance claim**. The [policy proofs](../UPProtocol/Thm/Safety/StrictMode.lean) give
the singleton implication in `admitted_claims_established` and `admitted_claims_bound`,
and its peer-aware form in `admitted_claims_established_in` and `admitted_claims_bound_in`.
The `zeroDepth` example passes both support checks and still fails with `.depth`.
See `req~ssr-claim-admitted-on-evidence~1`.

* `ClaimSupport.missing` checks the record, its source and the cited configuration.
  An absent installed configuration revision yields `Missing.uninstalled` when the earlier
  checks pass. Certification binds the request, support, linked parts and execution contexts.
  Timing also requires phases, reset domain and fault sets. `Setup.resolve` adds helper
  components and contexts before builds. Timing support stays local. Assurance also covers
  the other resolved endpoints on that route. A peer cannot supply a missing local citation.
* In active modes `inspectRoute` runs `packageTriggers` on the exact revisions in sources
  and requested claim configurations. Conflicting disclosures for the same revision are
  ambiguous in either order (`resolvePackage_perm`, `ambiguous_package_refused`).
  The package checks cite `req~ssr-strict-rule-package-unoffered~1`,
  `req~ssr-strict-rule-package-releaser-missing~1` and
  `req~ssr-strict-rule-package-compat-missing~1`.
* Compare the two assured negative controls in `ElementConfigurations`. The `partOnly`
  route still cites package 7 revision 2 in its claim. Removing it from the route sources
  makes the record stale and triggers an inventory finding in active modes. The `uncited`
  route has no package in either place. It lacks a mandatory configuration in all modes.
  For such an assured route `part_only_assured_refused` establishes a forbidden unoffered
  finding in active modes and build refusal in Enforce and Locked. The finding itself
  cannot block Report, and Off skips it. Neither mode waives the mandatory claim.
* The releaser's compatibility statement must cover participating revisions and contexts,
  including setup-wide adapter work. Installation checks the actual package context
  (`installed_context_covered`). `admitted_context_coverage` concerns a successful assured
  singleton build in Enforce or Locked. The [aggregate examples](../UPProtocol/Thm/Safety.lean)
  vary the releaser, part revision and execution context separately.

### Deadlines and detection budgets

Declaring a deadline and `event_only()` on one endpoint fails in every mode. The shared
refusal lists both settings and all offending keys (`deadline_and_event_only_refused`,
`req~ssr-qos-deadline-and-event-only~2`). Omitted event-only defaults to false.
If any endpoint declares a detector, the route requires deadlines and forbids event-only
on every receive endpoint, including on QM transports. `detectorRefusal` collects event-only
keys independently of missing deadlines (`detector_event_only_refused`).

For a non-detector route on an ASIL transport, `neitherTriggers` checks for endpoints with
neither choice. The transport level controls this rule independently of process status.
With the original package and certificates, the `neitherRoute` example isolates key 19
on route 12. Off accepts silently. Report accepts with exactly one forbidden finding under
`req~ssr-qos-neither-asil-reported~2`. Enforce and Locked select the policy error under
`req~ssr-qos-neither-asil-refused~2`. Its `Finding.requirements` includes the classification
`req~ssr-qos-neither-asil-refusal-forbidden~1`. The valid deadline and event-only controls
both pass. With two omissions, the report lists keys 19 and 21 once in sorted order
(`asil_neither_reported`, `asil_neither_forbidden_refused`).

`routeBudget` takes the smallest declared duration in nanoseconds, including budgets from
endpoints without a deadline. A budget on such an endpoint is already in nanoseconds.
For a route with a budget, a deadline endpoint fails if its detection bound is unavailable
or exceeds the budget after conversion. Equality passes. A deadline-less endpoint cannot
fail this test. A budget alone makes no mandatory finite timing claim.

`budgetFindings` returns nothing in Off or for routes without failures. In active modes
each failing route gets one forbidden finding with the budget and all failing endpoint keys
in sorted order, including D, L, r, optional J, tick scale and bound or explicit absence.
The shared finding reaches each build and appears once in the setup report. Report records
`req~ssr-detection-bound-reported~2` without refusing on it. Enforce and Locked refuse under
`req~ssr-detection-bound-refused~2`. See `budget_build_refused`, `budget_dispatch`,
`budget_no_escape`, `mem_failing` and `req~ssr-detection-bound-finding-names-endpoint~2`.

## Report capacity and contents

For **one setup** in Report, Enforce or Locked, `requiredCapacity` computes a conservative
bound `C` in logical rows before checks begin. Below `C`, `prepare` returns only
`(.setup, .storage)`, with no builds or report. At `C` or above it stores the complete
report even on refusal. The example with a failed provider check shows both sides of this
boundary. Off skips storage preflight. At zero capacity the valid setup still produces
one build, no errors and no report.

The [lifecycle proofs](../UPProtocol/Thm/Safety/Startup.lean) separate the size bound
(`report_fits`) from storage (`report_written`). `capacity_boundary` covers `C − 1` and
`C`. `capacity_shortage` and `shortage_entry` give the shortage result and its effect on a
fresh handle. See `req~ssr-strict-report-capacity-preflight~2` and
`req~ssr-strict-report-capacity-shortage-refused~1`.

### Group entry

`enterGroup` uses a separate bound. The caller supplies a bounded inventory partitioned
into ordered members and omitted live setup IDs, including those in disjoint memories.
The caller also supplies the group's own repository and item status snapshot.
The model checks uniqueness and mode consistency. Inventory completeness is a caller
obligation. In active modes both the member slices and the group allocation must fit
before the first attempt. A shortage leaves no member outcomes or partial report.
Off skips both capacity checks and emits no group report.

`requiredGroupCapacity` reserves one outcome plus each member's full single-setup bound,
two rows for final status and observation limits, 14 unconditional duties, 15 citation
statuses and two rows per inventory ID for a possible finding and named refusal.
`group_shortage` and `group_report_fits` concern this group bound. `group_obligation`
binds duties and citations to the group snapshot even for an omitted-only call.

At the group bound, `partialCall` starts member 1. Member 2 fails its provider check
and gets a fresh handle. Member 3 keeps its untouched handle (`partial_group`). Finalization
names survivors 2, 3 and omitted setup 4 (`survivor_named`). Report records a failed final
check and findings without adding survivor refusals. Enforce and Locked add named refusals.
A failed member prevents group success in every mode. These counts do not establish a Rust
memory layout or physical storage bound.

### Reading a stored report

* `ReportObligation` determines the report (`stored_obligation`, `report_obligation_unique`).
  Removing a finding, a clean result, a prerequisite skip or an unconditional reminder
  breaks it (`erased_findings_fail`, `erased_check_fails`, `erased_skip_fails`).
  Each check key identifies its invocation. Only executed, passed predicates earn credit.
  Both single and group reports include eleven limits on qualification, assessment,
  assumptions of use, classification and resource guarantees. `statusAt` uses the
  repository, SID and revision. Absent or conflicting status data defaults to Draft.
  Integrator choices leave those rows unchanged (`adoption_independent`).
* A missing graph differs from an empty graph. Locked and ASIL prerequisites are checked
  separately. Linked membership comparison requires both graph and inventory. Independent
  role checks can still run. Declared role, actual use, admission, selection and phase
  matter separately. Missing ASIL helper and adapter declarations trigger
  `req~ssr-strict-rule-helper-declaration~1` and `req~ssr-strict-rule-adapter-declaration~1`.
  Active checks retain issue reach through used parts and claim records. Omitted source
  citations or missing participants in a supplied inventory can trigger
  `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`. The early-clock warning
  needs an available UTC reading strictly before release midnight. Absent UTC fails the
  core clock check.
* `resolveAckTarget` handles bundled IDs first, then missing IDs. For a single ID,
  `ackMatches` counts active deviations after source qualification. Zero, one or multiple
  matches yield `zeroTargets`, `resolved` or `sourceCollision`. `AckRow` separates revision
  status from validity. Only a known superseded lower revision is stale. An unknown lower
  revision is unmatched. Neither discharges a deviation. A valid current acknowledgement
  can reduce a reached deviation to a warning. It cannot clear a known failure. See
  `ack_target_resolution_precedence`, `ack_single_entry_count`, `ack_collision_unmatched`,
  `ack_resolution_order_independent`, `stale_or_unmatched_cannot_discharge`,
  `req~ssr-strict-report-ack-target-resolution~1` and `req~ssr-strict-report-ack-freshness~3`.
* Claim rows preserve endpoint results, configuration and evidence. A refusal naming the
  route, setup or transport prevents admission. The supplied assessment remains visible.
  A route stays unassessed without admitted assurance. Process assessment requires ASIL
  process scope and a matching process certificate for an admitted ASIL B claim covering
  the resolved route contexts (`processUnassessed`). Fields distinguish `undeclared`,
  `missing` and `unavailable` from a declared `notApplicable` domain. See
  `req~ssr-strict-report-claims-phases~2`,
  `req~ssr-strict-report-claims-domain~3`, `req~ssr-strict-report-claims-fault-sets~2`
  and `req~ssr-strict-report-claims-evidence-state~2`.
* The report retains raw package disclosures separately from route and helper combination
  rows. An unoffered revision retains its requested identity with no applicable offered ID
  or version. A missing helper selection has a separate classification. Conflicting
  selections retain both identities (`AdmissionRegression.competing_selections`).
  A blank extension name differs from an omitted name. Missing credentials lead to
  a named failure or a prerequisite skip (`AdmissionRegression.unexecuted_package`).
* Each selected assured helper or adapter requires recovery and cleanup. Explicit
  dependencies also count. A live admission or claim activates additional dependencies
  from matching contracts and packages. A passive disclosure alone activates none.
  Dependency rows preserve the consumer, helper, revision when resolved, guarantee,
  package choice and admission. A refused consumer gets no shared-helper credit.
  Contract, route, package and operation evidence can fail independently.
* Each scope in `guaranteeScopes` has four rows. A unique declaration must cover the
  actual linked inventory, contexts, exact message and reachable operations with evidence
  bound to the releaser. A conflicting declaration cannot establish the guarantee.
  `GuaranteeFields` preserves agreement on individual fields, marks omissions as missing
  and differences as ambiguous. See the two orders in
  `Regression.fieldwise_report_preserves_common`. Required, established and admitted
  are separate. A refused route can show `(true, true, false)`. See
  `helper_guarantee_refused`, `missing_operation_not_established`,
  `req~ssr-strict-report-rg-transitive-closure~2` and `req~ssr-strict-report-rg-admitted~1`.

## Admission and wire checks

[ProtectedTopic](../UPProtocol/Spec/Safety/ProtectedTopic.lean) uses
[Basics](../UPProtocol/Spec/Basics/UAttributes.lean) to validate Publish metadata, including
UUIDv7, source, optional authority-only routing sink and payload/encoding presence. The sink
stays outside the Publish identity. The private agreement assigns `0xf001` to the wrapper,
`0xf002` to the inner format, `0xf003` to the native counterpart and `0xf004` to another
wrapper. `carriedId` checks the 16-bit range before conversion. Origination also requires
an agreement and a distinct wrapper (`req~wire-e2e-serialized-distinct-encoding-id~1`).

[Wires identity](../UPProtocol/Spec/Wires/Identity.lean) checks receiver declarations before
sender traversal. A missing locality differs from explicit none. For an empty source
authority, raw membership precedes substitution. The receiver and publisher each have a
configured authority independent of the locality declaration. Configuration mismatches
differ from a conflict between localities (`receiver_authority_mismatch_refused`,
`peer_authority_mismatch_refused`, `locality_conflict_separate_from_config`).
A shared receiver error retains all affected senders, the receiving role and receiver
origin through `installChecked`. A sender-relation error retains its own role and sender.
The successful channel has one publisher (`install_checked_shared_senders`,
`ready_single_publisher`). See `req~ssr-e2e-authority-context-checked~1`,
`req~ssr-e2e-locality-agreement-checked~1` and `req~ssr-e2e-receiving-contexts-compared~1`.

### Push and pull

* Push checks size, metadata and membership before wall time, then checks protection before
  queue admission (`pushCheckTrace`). Positive TTL is valid at equality. A prequeue expiry
  records no arrival (`prequeue_expiry_no_arrival`). A push take rechecks TTL and protection
  and skips preflight. On success it reaches the decode stage once
  (`push_take_passing_stages_once`, `push_take_skips_preflight`).
* Pull checks physical size and the metadata byte limit at the queue boundary. A take runs
  the full receive path. Both `takeSampleTrace` and `receiveTrace` stop at the deciding stage.
  Expiry prevents a header check. After earlier checks pass, absent payload without an
  identifier or a different format yields `unprotected`. Present but empty protected bytes
  reach framing and fail as corrupt. The receiver charges one category per loss. E2E
  refusals share a loss counter and keep the precise step reason. A failed owner poll
  consumes no sample.
* `Input.offer` handles storage, overflow and loss in queue order. Storage and discard at
  entry each consume the next occurrence index for the installation. Push records the
  arrival immediately. Pull keeps the actual tick pending even across eviction or a take.
  `Input.report` models one occurrence per report. It requires the matching installation,
  index and tick, with emission no earlier than the actual tick, latest queue boundary
  or current monitor time. The report consumes the credit once. Reusing it cannot reset
  the gap (`report_provenance`, `credit_consumed`, `stale_credit_suppressed`).
* In the two-offer example the overflow at tick 11 is reported at 12, then the retained
  frame from tick 10 is reported at 13. Each emission advances the monitor once.
  `Step.reporting` distinguishes reordering of actual ticks from a missed latency promise.
  A fresh late report also resets the gap (`report_recording`, `arrival_recorded`).
  A report incurs a fixed charge and preserves the queue, owner cells and loss counts
  (`report_preserves_queue`).
  With no intervening take, drop-newest keeps the first frame and drop-oldest the second,
  regardless of report order.

See `req~ssr-qos-arrival-pull~2`, `req~ssr-binding-arrival-evidence~2`,
`req~ssr-e2e-unprotected-topic~1`, `req~ssr-qos-ttl-checked-at-arrival~1`,
`req~ssr-qos-ttl-checked-at-take~1`, `req~ssr-qos-ttl-one-cause~1` and
`req~ssr-qos-ttl-refused-no-e2e-header-check~1`.

### Identity and integrity

`decodeSample` derives one expected Data-ID from the raw source. The examples deliver
equivalent IPv6 and IPvFuture spellings. `checkBlock` compares extent and CRC before the
header ID, declared ID and expected ID. A matching ID provides no authentication.
[Checksum](../UPProtocol/Spec/Safety/Checksum.lean) reuses the wire encoding and CRC-64/XZ.
The [CRC proof](../UPProtocol/Thm/Safety/Checksum.lean) derives `single_octet_detected` from
`Wires.E2E.single_byte_detected`. The [publisher and delivery proofs][topic] connect the
fault model to a prior encode. Contention consumes no counter. A later encode failure
consumes one. Exhaustion persists. The caller must supply fresh incarnation samples and
thread the unique returned sender state through serialized attempts.

## Replay and diagnostics

[Replay](../UPProtocol/Spec/Safety/Replay.lean) and [its proofs][replay] reuse the wire
window, epoch and bounded observation history. For configured limits see
`replay_eq_wires_dispatch` and `pending_eq_wires_pending`. Replay commits before the
inner decoder runs. A second copy after inner decoder failure can therefore be a duplicate.

* A declared increasing sender with a different incarnation above the stored high-water
  mark restarts immediately (`increasing_restart`). The retired incarnation is blocked
  while retained. In `displaced_retirement`, A → B → C displaces A, which can then return
  through a run. Without the increasing declaration there is no such retirement.
* With no increasing declaration, take a different incarnation and a positive limit `k`.
  If the run is empty or for another candidate, `ordered_arrivals` gives exactly `k` stale
  refusals and then adoption on `k + 1` strictly increasing arrivals. Those refusals
  finalize no losses. At limit two, 0, 2, 1 leaves one increase and high 2. Counter 3
  completes the run (`reordered_run`).
* Encoding fails at 5 between deliveries 4 and 6. Deliveries through 68 leave the hole
  pending. Counter 69 finalizes it. A reference change also flushes holes. The separate
  late-copy control needs an actual copy. At most 63 holes are pending (`pending_bound`).
  The FG7 sequence 4, 68, 30 changes the gauge from 0 to 63 to 62. A request accepts
  the fill. Publish records a late frame.
* Only a run adoption (`.resync`), including re-adoption, produces a new stamped publication.
  `remember` uses evidence from before insertion. Joins and immediate restarts retain any
  prior publication and contribute zero (`no_adoption_unless_resync`, `join_not_adoption`).
  At counter `c`, `missingPrefix` subtracts the distinct retained lower counters of this
  incarnation from `c`. Full prefix coverage proves exact zero even after loss markers
  overflow. With incomplete coverage, an unresolved loss in this prefix or an unlocalized
  loss makes the contribution unknown. Losing a redundant duplicate or a localized stamp
  of another incarnation alone does not (`full_prefix_zero`, `incomplete_unknown`,
  `fg26_prefix_controls`).
* Counts reaching `M = 2^32 − 1` saturate. The `edgeAdoption` example has one predecessor
  at `M − 1` and adopts at `M`. Undelivered saturates, while missing and cumulative
  never-arrived are exactly `M − 1` (`seeded_saturation`, `saturation_distinct`).
  The separate adoption at `M + 2` with two predecessors saturates both figures.
  The cumulative never-arrived count has independent sticky saturation and incompleteness
  flags. From `M − 2`, contributions 5, unknown and 2 leave a capped value of `M` with
  both flags set (`saturated_sticky`, `unknown_sticky`, `unknown_preserves_count`).

See `req~ssr-e2e-adoption-not-delivered~2`, `req~ssr-e2e-never-arrived-reported-at-adoption~2`,
`req~ssr-e2e-never-arrived-unknown~2`, `req~ssr-e2e-cumulative-incomplete~2`,
`req~ssr-e2e-saturation-not-exact~1` and `req~ssr-e2e-lost-history-safe~1`.

## Timing and bounded waits

In the [timing model](../UPProtocol/Spec/Safety/Timing.lean), D is the deadline, L the
reporting latency, r the measurement step and J the publication allowance from the end of
the tolerance band. A gap can go uncounted at `D + L + r`. `dispatch_counterexample`
shows why starting J only at dispatch would omit a tick before nine ticks of work.
The conservative detection bound from true arrival is `D + 2L + r + J`. In the example
it is 1084 ticks. Reading and reaction get a further 20 and 30 ticks. Without J the monitor
can count misses but `Timing.detection` gives no finite bound. See `req~ssr-qos-deadline~4`
and `req~ssr-qos-detection-bound-stated~3`.

An ordered completed receive (`.received`) checks and publishes without adding an arrival.
With the gap starting at 12, a service point at 1063 exposes a miss on the read at 1064.
A bare `.take` does not perform that service (`service_point_publishes`).
`installed_reaction` requires a genuine emission within L, a finite J and an ordered
schedule satisfying the service contract for a silent interval. The separate
[generation watchdog](../UPProtocol/Spec/Safety/Watchdog.lean) has its own reuse bounds.
The platform must establish scheduling and clock assumptions.

### One blocking non-idle wait

`admitWait` requires both interruption absorption and bounded, non-spinning finalization
at equality. Each capability defaults to false. The examples disable each in isolation
and accept both together (`wait_setup_refuses_unsupported`,
`req~ssr-wait-time-only-unsupported-refused~3`).

1. For `W = 2`, `waitFlood` uses one initial check, two notification re-entries, one
   switching check and one resumption. The [timing proofs][timing] bound the pass counter
   (`wait_passes_bounded`). For an admitted trace, `passes_count_rechecks` and
   `admitted_rechecks_bounded` also bound the actual rechecks by `W + 3`.
2. In the time-only continuation, `.signal` and `.timerInterrupt` have no clock reading
   and cost no pass. An early false `.timerResume` holds the successful reading without
   spending a pass (`early_false_timer_resume_absorbed`). A still-false `.wake` or `.check`
   strictly before D on a successful read is an inadmissible recheck
   (`time_only_filters_signals_rejects_rechecks`). The interruption example observes
   readiness at 9 after fifty interruptions. A qualifying peer death or terminal send
   failure can still end the wait (`time_only_filters_wakes_preserves_peer_death`).
3. On successful reads, `resumeTimeOnly` charges one resumption for a wake, check or
   timer resumption finding readiness or reaching D. Readiness through D succeeds.
   The first such decision after D expires. See `time_only_resumption_spellings` for
   the three cases at D and D + 1. A false result at D ends deliberate waiting and
   permits one bounded finalization, including a terminal event at D. Another still-false
   equality check is rejected (`repeated_equality_check_rejected`,
   `finalization_steps_le_one`).
4. `stepWait` compares a monotonic reading with the held reading of that `DeadlineClock`
   before deciding readiness. A rollback becomes `.clockFail` and expires a pending wait.
   Ordinary wall adjustment is permitted. A committed outcome survives later failures
   (`monotonic_rollback_expires`, `wall_adjustment_not_rollback`, `done_immutable`).
   `no_early_expiry` requires timely events and `successfulReads` from the initial clock.

See `req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`,
`req~ssr-wait-returns-on-wake~4`, `req~ssr-wait-wake-pass-limit-time-only~1`,
`req~ssr-wait-returns-on-peer-death~4`, `req~ssr-platform-monotonic-rollback~1`,
`req~ssr-clock-failure-expired~1` and `req~ssr-clock-wall-adjustment-not-rollback~1`.

## What the installed trace proves

[Installation](../UPProtocol/Spec/Safety/EndToEndFFI.lean) checks the versioned package,
image, provider, clock evidence, placement, graph, settings and reaction budget. The owned
receiver requires a matching independent setup path in every mode. In active modes a
successful installation stores that path (`checked_path_stored`). Off emits no report.

`Route.endingPath` uses `endingPathField` on the effective route. Selected or running
serialized adapters count toward ownership, including setup-wide uses. Only a route
without owned values can report `inapplicable`. For an owned route a present setup
declaration takes priority. An omitted path or an inapplicable marker there yields
`undeclared`. With no setup record, an available reporting record can supply a path
or yield `missing`. With neither record the result is `unavailable`
(`ending_path_absence_states_distinct`, `ending_path_absence_precedence`).
A reporting fallback cannot authorize entry.
An unbound serialized adapter can also block setup. See `receiverReady`, `group_endings`,
`install_requires_ending` and `req~ssr-strict-report-routes-ending-paths~2`.

The [trace proofs](../UPProtocol/Thm/Safety/Trace.lean) connect each successful installed
take to an earlier authorized offer, acquired bytes, ID, CRC and decoded octet
(`delivery_provenance`). The binding releases its private snapshot as the application
acquires a charged owner cell. In the [composition proofs][ffi],
`freedom_from_interference` preserves both ledgers, bounds replay evidence and limits
the next operation's charge after any mixed trace from installation.

`work_refinement` reconstructs logical work from the prior state, input and observable
result. `text_bytes_charged` counts UTF-8 bytes of the traceparent, token and source and
sink authorities. `preflight_fits` bounds their total on success. `admitted_text_within_bytes`
specializes to traceparent. A validated push take reaching decode charges the source
authority again for Data-ID derivation (`queued_id_bounded`, `delivery_charge`). With the
example tariff, two probes and 34 frame bytes cost 48 ticks. Adding 17 authority bytes
gives 65 ticks. TTL expiry stops before that charge. A successful pull take charges the
full metadata extent. These logical charges establish no machine-time bound.

### Cleanup and restart

[Isolation](../UPProtocol/Spec/Safety/Isolation.lean) checks the supplied dependency graph
and access declarations. The [cleanup model](../UPProtocol/Spec/Safety/PendingCleanup.lean)
selects an ending path for peer-death and peer-restart work shared with a heap-class-`none`
route. A waiting-tolerant route moves every such ending to a later eligible operation of
the same route (`waiting_route_peer_failure_always_later_op`). A non-waiting route sends
heap-releasing endings to the release service. A zero-heap ending can execute inline here
only with proof of non-waiting release (`nonwaiting_route_peer_failure_heap_split`).
A mandatory service trigger requires scheduler isolation
(`trigger4_both_subruns_require_isolation`).

See `req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`,
`req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
`req~ssr-destruction-inline-permitted~2`, `req~ssr-nonwaiting-drop-ineligible-context-handoff~2`,
`req~ssr-peer-failure-no-shared-work-release~1`, `req~ssr-peer-restart-no-shared-work-release~1`,
`req~ssr-async-unisolatable-refused~3` and `req~ssr-async-unisolatable-refused-layer~4`.

The [cleanup proofs](../UPProtocol/Thm/Safety/PendingCleanup.lean) retain charges on
waiting, failed and forgotten returns. An external wait must name the correct owner,
slot and approved dependency. An unapproved wait records a contract failure
(`unapproved_recorded`, `nothing_approved`). Service can start destruction without another
application call (`autonomous_dispatch`). In the installed trace, `fair_release` allows a
finite prefix before the first dispatch for that slot and requires a matching normal return.
Only that return restores credits (`normal_completion`, `no_replay`). An approved dependency
can stall indefinitely (`stalled_forever`, `no_eventual_return`). See
`req~ssr-nonwaiting-release-service-starts-autonomously~1` and
`req~ssr-nonwaiting-release-service-destroys~3`.

Same-backing reinstallation requires an empty queue, free owner slots and matching
monitor and acquisition counts. Every pending pull credit must be reported. Reinstallation
advances the serial. Old tokens cannot submit, forget or complete a cell
(`reinstall_fresh`, `foreign_token`, `req~ssr-restart-backing-preserved~1`).
Fresh serials, exclusive backing, complete inventories, snapshot stability, peer identity,
atomic publication and physical completion need independent evidence.

## Verification boundary

This model targets the sealed Stage 5 up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. The Safety examples check proof dependencies
by defining module, including private and generated declarations. The
[project verifier](../scripts/verify.sh) separately checks source policy, import coverage,
the full build, fresh kernel replay and declaration dependencies. Supply the sealed tree
for the pinned SID check. The results concern the stated Lean properties and grant no SDK
or certification credit.

[topic]: ../UPProtocol/Thm/Safety/ProtectedTopic.lean
[replay]: ../UPProtocol/Thm/Safety/Replay.lean
[timing]: ../UPProtocol/Thm/Safety/Timing.lean
[ffi]: ../UPProtocol/Thm/Safety/EndToEndFFI.lean


## Coverage of the sealed specification

Counting the requirement and design references in the Lean sources and documentation
gives 677 distinct identifiers among 4,102 declarations in 111 documents in the basics
and three protocol layers, excluding the XCDRv2 family. Of those, 611 occur in the
specification modules themselves. Twenty-four documents have no such reference.
Including definitions and assumptions of use brings these figures to 710 overall,
641 in the specification modules and 23 documents without a reference.

These counts measure citations. The companion controls check particular historical
behaviors and mutations. A control without a direct reference needs its individual
declaration, witness and refinement chain to justify any claim of coverage.

## Shared deployment checks in v0.11.2

[StrictWitness](../UPProtocol/Spec/Safety/Startup.lean) supplies route coverage, reset
participants, status identifiers, bounded wait facilities, release slots and timing.
`strictIssue` checks these inputs before the strict helpers are used. Its 72-byte
header requirement describes this deployment profile. Use `limits` and `limitsNative` for complete
envelope admission. The `Under` helpers assume that the native representation
identifier already fits. Budget comparison requires a positive clock period.
A slot inventory must have at least one slot. The positive and negative
[fixtures](../UPProtocol/Thm/Safety/Startup.lean) exercise this predicate independently
of the deployment's responsibility to establish the full isolation graph.
