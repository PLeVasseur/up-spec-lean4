# 05 · A protected Publish route

This v0.6.0 model targets the sealed Stage 5 up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. Start with the
[executable scenarios](../UPProtocol/Examples/Safety.lean). In the push example a sample
created at 10 with TTL 5 expires at wall time 16. A fresh sample then occupies the sole
queue slot and the application receives 8. The pull example records a binding arrival
before the element can discover expiry on acquisition.

The [executable definitions](../UPProtocol/Spec/Safety.lean) and
[proofs](../UPProtocol/Thm/Safety.lean) cover one serialized Publish receiver, one publisher,
a private contiguous snapshot and a separate decoded-owner pool. The inner tutorial schema
decodes empty bytes to zero and `[1, x]` to the octet `x`. Native, RPC, multi-sender and
allocator implementations are outside this composition. The request window in FG7 is a
separate cross-check. This model grants zero SDK or certification credit.

## Setup and evidence

[Strict mode](../UPProtocol/Spec/Safety/StrictMode.lean) distinguishes the shared route
identifier from the endpoint key. Reliability, discard policy and history must agree on
one transport. Each endpoint checks its own depth, required priority and deadline against
its offered capability. Omitted reliability or overflow settings resolve to their documented
defaults before order-independent comparison, and overflow comparison covers canonical policy
kind and parameters; this profile uses only drop-newest and drop-oldest. See
`safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc`,
`req~ssr-qos-consistent-declarations~2` and `req~ssr-qos-consistent-overflow~2`.

[Startup](../UPProtocol/Spec/Safety/Startup.lean) applies core checks in every mode.
Duplicate endpoint keys fail normalization. Repeated policy records are reported separately.
Off skips local strict checks. Report records them. Enforce and Locked also block forbidden
and denied findings. ASIL and strict-build graph prerequisites are distinct. A declared
empty graph differs from a missing one. Selection, admission, declared role, actual use
and execution phase can each matter at the same site. A site retains any supplied
replacement. Its rule names the requirement. A current acknowledgement can change the
severity of a reached deviation. It cannot clear a known failure.

* [Policy proofs](../UPProtocol/Thm/Safety/StrictMode.lean) cover RF2, RF3 and placement.
  Production denials arise on routes. Non-route denials are synthetic dispatcher inputs.
  See `safety/elements/up-rust/strict-mode/severities-and-refusals.adoc` and
  `how-checks-run.adoc`, `req~ssr-strict-init-only~1`.
* [Lifecycle proofs](../UPProtocol/Thm/Safety/Startup.lean) show that every pair of
  admitted endpoints on one route agrees on the shared settings. Before any check runs,
  `requiredCapacity` computes the complete-report capacity `C` from setup data alone.
  Storage below `C` fails setup at once with only a storage cause, no builds and no report
  (`capacity_shortage`, `shortage_entry`). Storage of `C` rows or more receives the one complete
  report, even on refusal, and `report_fits` proves the report never exceeds `C`
  (`capacity_boundary` covers `C − 1` and `C`). Each requested claim records its endpoint
  result, phases, domain, fault sets, configuration and evidence. A missing value keeps its
  actual absence state, `undeclared`, `missing` or `unavailable`, and a declared
  `not applicable` domain differs from all three. A request is admitted only when its endpoint
  build passed and no setup refusal names its route, the setup or the transport. Package
  disclosures include supplier authority. Every route and covered helper scope gets four
  guarantee rows with the full declaration and separate required, established and admitted
  fields. A refused scope admits nothing, so `(true, true, false)` is reachable. Each row also
  carries a field-wise projection (`GuaranteeFields`): a field on which matching declarations
  agree is reported verbatim, a field on which they disagree is `ambiguous` on that field only,
  and an omitted field stays `missing`; a conflicting row is never admitted
  (`fieldwise_report_preserves_common`, `req~ssr-strict-report-rg-transitive-closure~2`).
  Installation requires the package's actual execution context to be one of the route's
  declared contexts and covered by the releaser-bound compatibility record
  (`installed_context_covered`, `admitted_context_coverage`). Each acknowledgement has a
  current, stale or unmatched status, separate from its validity. A lower revision is stale
  only when it is in the deviation's known superseded history; an unknown lower revision is
  unmatched, and neither discharges the deviation (`stale_or_unmatched_cannot_discharge`,
  `req~ssr-strict-report-ack-freshness~3`). `ReportObligation` also requires every expected finding, refusal, build and record,
  so erasing content cannot satisfy it (`erased_findings_fail`). See
  `report-claims-and-packages.adoc` in the same directory,
  `req~ssr-strict-report-claims-evidence-state~2`, and `how-checks-run.adoc`,
  `req~ssr-strict-report-capacity-preflight~2` (covering all applicable sections, findings,
  named refusals, prerequisite skips and group-call survivor capacity). Counts are logical rows.
  Fixed Rust layout,
  inline capacity, graph completeness and supplier authority need independent evidence.

## Admission and wire checks

[ProtectedTopic](../UPProtocol/Spec/Safety/ProtectedTopic.lean) uses
[Basics](../UPProtocol/Spec/Basics/UAttributes.lean) for UUIDv7, bounded TTL, concrete
Publish source, optional authority-only sink and payload/encoding presence. The routing
sink stays outside the Publish identity. A private deployment agreement assigns the wrapper
`0xf001`, inner format `0xf002`, native counterpart `0xf003` and a different wrapper `0xf004`.
The checked conversion rejects values beyond 16 bits before narrowing. Opaque carried
identifiers do not confer permission to originate a format. See
`up-l1/wires/e2e/headers-and-records.adoc`, `req~wire-e2e-serialized-distinct-encoding-id~1`.

[Wires identity](../UPProtocol/Spec/Wires/Identity.lean) provisions the sending relation
and checks explicit locality declarations separately from the independently configured
receiver and publisher deployment authorities (`Channel.receiverConfigured`,
`Channel.peerConfigured`), so configuration-versus-declaration mismatches
(`receiver_authority_mismatch_refused`, `peer_authority_mismatch_refused`) stay distinct from
sender-versus-receiver locality conflicts (`locality_conflict_separate_from_config`). An empty
source needs exact raw membership before substitution. Explicit none differs from missing. The
element derives one numeric expected ID per wire invocation. ID14/15 and ID16/17 exercise
equivalent IPv6 and IPvFuture names through delivery. The wire compares extent and CRC first,
then declared and expected numbers. A colliding ID offers no authentication. See the E2E files
under `safety/requirements/up-rust/up-l1/wires/e2e/` including `data-id-derivation.adoc`,
`req~ssr-e2e-authority-context-checked~1`, `req~ssr-e2e-locality-agreement-checked~1`,
`receiving-declarations.adoc`, `req~ssr-e2e-receiving-contexts-compared~1`, and
`expected-data-id-and-setup.adoc`.

Push checks physical size, metadata, raw membership, wall time and protection before queue
admission, recording the exact short-circuiting admission stages (`pushCheckTrace`,
`takeSampleTrace`, `receiveTrace`) independently of whether raw metadata text byte count is
zero (`push_offer_expired_stops_at_ttl`, `push_offer_zero_meta_still_records_stages`,
`push_take_expired_stops_at_ttl`, `pull_take_expired_stops_at_ttl`). A positive TTL is valid at
equality. Take rechecks expiry: a passing push take executes exactly one TTL, one protection
and one decode stage and no preflight, and the plain take returns the traced take's receipt
(`push_take_passing_stages_once`, `push_take_skips_preflight`). Pull reports represent observed bounded queue entries and the
element runs admission at acquisition. An absent payload with no identifier or a different
format gives `unprotected` after earlier checks. Present zero-length protected bytes reach
framing and fail as corrupt. The route records one loss category. E2E wire refusals share the
E2E total, with the precise reason on the step. A failed owner poll consumes no sample. An
observable overflow still ends a gap. See `refusals-and-unprotected.adoc`,
`req~ssr-e2e-unprotected-topic~1`, and
`safety/requirements/up-rust/up-l1/route-observation/ttl-checking-and-refusal-causes.adoc`,
`req~ssr-qos-ttl-checked-at-arrival~1`, `req~ssr-qos-ttl-checked-at-take~1`,
`req~ssr-qos-ttl-one-cause~1`, and `req~ssr-qos-ttl-refused-no-e2e-header-check~1`.

[Checksum](../UPProtocol/Spec/Safety/Checksum.lean) delegates big-endian encoding and CRC-64/XZ
directly to canonical Layer 2 `UPProtocol.Spec.Wires.Profile`, and the
[CRC proof](../UPProtocol/Thm/Safety/Checksum.lean) derives `single_octet_detected` directly
from `Wires.E2E.single_byte_detected`. [Publisher and delivery proofs][topic] bind the fault to
a prior encode. A publisher retains its channel and incarnation over serialized attempts.
Contention precedes consumption. Later encode failure consumes the counter. Exhaustion
persists. The caller must thread the unique returned state and supply fresh incarnation
samples. The model does not enforce Rust ownership on arbitrary Lean terms.

## Replay and diagnostics

[Replay](../UPProtocol/Spec/Safety/Replay.lean) and [its proofs][replay] delegate replay-window
judgment (`judgeWindow`), epoch/reference dispatch (`replay`), and pending-hole accounting
(`pending`) to canonical Layer 2 `UPProtocol.Spec.Wires.Epoch` / `Wires.Window`
(`replay_eq_wires_dispatch`, `pending_eq_wires_pending`), implementing the following E2E replay
cases. A failed inner decode retains the accepted replay transition.

* Resynchronization (RR6 and RR7 in `up-l1/wires/e2e/incarnations-and-resync.adoc`).
  A declared increasing sender with a newer start is accepted immediately. For a sender
  without that declaration, let k be the configured limit. Start with an empty run or
  one for another incarnation and a different reference. Of k+1 uninterrupted qualifying
  arrivals with increasing counters, the first k are refused without finalizing any
  loss. The last is adopted. A run for the same incarnation needs only the remaining
  record highs. A finite reordered prefix need not adopt.
* Incarnation retirement (sender guidance and OI1). At limit two, 0, 2, 1 retains count
  one and high 2. Counter 3 completes the run. Retirement blocks while retained. After
  A → B → C displaces A, a non-strict route can adopt A again. Without the declaration
  there is no retirement. Strict older-request refusal belongs to RPC.
* Pending holes (SS11 in `sending-state-and-counters.adoc`). A failed encode at 5 between
  deliveries 4 and 6 opens one hole. Deliveries through 68 keep it pending. Counter 69
  finalizes it. A reference change also flushes holes. A late fill needs an actual copy.
* Arrival history (FG7 in `arrival-history.adoc`). The pending gauge has at most 63 holes.
  From 4 to 68, then a first 30, it goes from 0 to 63 to 62. A request delivers 30.
  Publish counts it late. Only a count strictly below `M = 2^32 - 1` is exact: landing on,
  crossing or incrementing at `M` is saturated, never an exact maximum
  (`saturation_distinct`). Each run adoption, re-adoption included, publishes a separate
  contribution. A join and an immediate restart are not adoptions and add nothing to either
  figure. Eviction or contention can force unknown for a nonempty prefix
  (`incomplete_unknown`). The cumulative never-arrived figure keeps a capped count with two
  independent sticky flags, `saturated` and `incomplete`: an unknown contribution keeps the
  known count and saturation and marks the figure incomplete, so from `M - 2` the contributions
  5, unknown and 2 give `{ value := M, saturated := true, incomplete := true }`
  (`saturated_sticky`, `req~ssr-e2e-cumulative-incomplete~2`).
  See `req~ssr-e2e-adoption-not-delivered~2`.
  See `req~ssr-e2e-saturation-not-exact~1` and `req~ssr-e2e-lost-history-safe~1`.

## What the installed trace proves

[Installation](../UPProtocol/Spec/Safety/EndToEndFFI.lean) checks the versioned package,
image, provider-specific clock evidence, placement, graph, settings and budget.
[Trace proofs](../UPProtocol/Thm/Safety/Trace.lean) trace a delivered octet back through
take, the acquired bytes, ID and CRC judgment and an earlier authorized offer. The binding
releases its private snapshot as the application acquires a charged owner cell.
`freedom_from_interference` in [the composition proofs][ffi] preserves both ledgers over
arbitrary mixed traces. `work_refinement` reconstructs the tariff from the input, prior
queue and observable result. Logical probes and byte extents are abstract charges.
Functional lookup chains and Lean evaluation have no proved machine-time bound.

[Isolation](../UPProtocol/Spec/Safety/Isolation.lean) checks the supplied dependency
graph and protected-copy declarations. [Cleanup](../UPProtocol/Thm/Safety/PendingCleanup.lean)
retains charges on waiting, failed or forgotten returns. A wait must be labelled with the owner,
slot and a policy-named dependency. Any other wait is a contract failure with the charge kept
(`unapproved_recorded`, `nothing_approved`). The platform must allocate a
fresh serial and exclusive backing for each installation. Same-backing restart requires
quiescence and advances the serial. Foreign tokens cannot submit, forget or return a cell.
See `safety/requirements/up-rust/up-l1/runtime/setup-refusal-and-restart.adoc`,
`req~ssr-restart-backing-preserved~1`. Inventory completeness, actual snapshot stability,
peer identity, atomic publication, physical completion and scheduling remain assumptions.

Two examples show the limits of weaker assumptions:

* Detection bound (`servicing-period-and-ttl-admission.adoc` in `route-observation/`,
  `req~ssr-qos-detection-bound-stated~3`), starts J at the actual band edge and includes any
  residual wait for the first eligible service, check or arrival-path opportunity.
  [Timing](../UPProtocol/Thm/Safety/Timing.lean) admits zero at the band end.
  `dispatch_counterexample` shows that a weaker J measured only from dispatch would omit one
  tick before nine ticks of work. Under the stated contract detection fits the conservative
  bound D + 2L + r + J. Reading and reaction use separate allowances. `installed_reaction`
  requires an ordered service schedule after a genuine reported arrival. Missing J still
  permits counting. A completed receive (`.received`) is an ordered service point. It
  checks and publishes without recording an arrival (`service_point_publishes`). The
  full-width monitor and the separate [generation watchdog](../UPProtocol/Spec/Safety/Watchdog.lean)
  have different assumptions. Neither proves a deployed scheduler meets its contract.
* Conditional release completion (`safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc`,
  `req~ssr-nonwaiting-release-service-destroys~3`), makes completion depend on service,
  dependency progress and a normal return. `no_eventual_return` shows that a destructor stalled
  on an approved wait never returns its credit, which is the stated conditional completion.
  `fair_release` allows arbitrary interference before a selected dispatch and requires a
  matched normal return.

## Verification boundary

The verification script runs a full fresh `lake env leanchecker --fresh UPProtocol` kernel replay
after `lake build`, verifies that the imported `UPProtocol.*` module set exactly matches the
source files, and audits every declaration defined in those modules by kind. The Safety
examples additionally check dependencies by defining module, including generated and private
declarations, and reject empty coverage. The verifier also enforces source width (`<= 100`),
forbidden soundness-bypass and metaprogramming constructs, and the complete imported module
set. Passing these checks establishes the stated Lean properties only. Other configurations
and deployed Rust behavior need their own evidence.

[topic]: ../UPProtocol/Thm/Safety/ProtectedTopic.lean
[replay]: ../UPProtocol/Thm/Safety/Replay.lean
[ffi]: ../UPProtocol/Thm/Safety/EndToEndFFI.lean

## Additional safety invariants and alignment

* A required claim needs established support that names a revision the route uses.
  Timing claims also need their phases, reset domain, fault sets and configuration.
  `ordinary` refuses an unestablished claim in every mode, with the claim and the missing
  condition. `admitted_claims_established` proves the converse of admission.
* For a route that claims assurance, each exact package revision must have a
  disclosure, an authority and a compatibility record, and a route whose sources contain no
  composition package at all is refused as unoffered (`part_only_assured_refused`).
  Conflicting disclosures of one `(id, revision)` are ambiguous in either order
  (`ambiguous_package_refused`, `resolvePackage_perm`). The findings cite
  `req~ssr-strict-rule-package-unoffered~1`, `req~ssr-strict-rule-package-releaser-missing~1`
  and `req~ssr-strict-rule-package-compat-missing~1`.
* Declared and observed roles are checked independently for helpers and adapters.
  An ASIL helper or adapter with no declared role is reported under
  `req~ssr-strict-rule-helper-declaration~1` or `req~ssr-strict-rule-adapter-declaration~1`.
* Reach uses every part the route uses. A used part missing from the sources or
  members is reported as an inconsistent inventory, which is refused in Enforce and Locked,
  citing `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`.
* `requiredCapacity` is the capacity preflight. It reads setup data only, so a
  shortage refuses with `(.setup, .storage)` before any route-build or transition check, with
  no builds and no report. `report_fits` proves that the complete report fits `C`;
  `capacity_boundary` proves the `C − 1` refusal and the `C` success. See
  `req~ssr-strict-report-capacity-shortage-refused~1`.
* The detection budget is a route check over every endpoint. `routeBudget` takes the
  strictest budget any endpoint declares. `budgetFindings` emits one forbidden finding per route
  that lists every failing deadline endpoint, sorted by key, with D, L, r, J, its bound or an
  explicit absence, the clock units and the budget. `budget_no_escape`, `mem_failing` and
  `budget_dispatch` cover escape, order independence and Report versus Enforce. See
  `req~ssr-detection-bound-finding-names-endpoint~2`.
* `ClaimSupport.missing` refuses a backing configuration that names a revision the
  route did not install (`Missing.uninstalled`), in every mode. `admitted_claims_bound` proves
  admission against the independent `SupportBound` relation. See
  `req~ssr-claim-admitted-on-evidence~1`.
* `AckRow` separates current, stale and unmatched status from validity. An
  acknowledgement whose target is not unique is unmatched. Claim rows include shared refusals.
  `GuaranteeRow` keeps the full declaration and the required, established and admitted fields
  per route and helper scope. `ReportObligation` is quantified over every expected finding and
  refusal. See `req~ssr-strict-report-ack-freshness~3` and `req~ssr-strict-report-rg-admitted~1`.
* `remember` publishes an adoption and adds to both adoption figures only for a run
  adoption. `no_adoption_unless_resync` and `join_not_adoption` cover joins and restarts.
* `metadataWorkBytes` charges UTF-8 bytes. `text_bytes_charged` and
  `admitted_text_within_bytes` bound each inspected text field by the charge and the limit.
* Shared peer-death and peer-restart cleanup by release mode
  (`req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`,
  `req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
  `req~ssr-destruction-inline-permitted~2`, `req~ssr-nonwaiting-drop-ineligible-context-handoff~2`,
  `req~ssr-peer-failure-no-shared-work-release~1`, `req~ssr-peer-restart-no-shared-work-release~1`,
  `req~ssr-async-unisolatable-refused~3`, `req~ssr-async-unisolatable-refused-layer~4`):
  [PendingCleanup.lean](../UPProtocol/Spec/Safety/PendingCleanup.lean) models `PeerFailureKind`,
  `ExecContext.peerFailureSharedHeapNone`, `EndingPathChoice`, `excludedForMode`,
  `inlinePermitted`, `mustHandoffToReleaseService`, `selectEndingPath`, `AsyncCleanupTrigger`,
  and `asyncCompositionAdmitted`. On a waiting-tolerant allocating route, every drop or ending
  in peer-death or peer-restart work shared with a heap-class-`none` route is excluded
  regardless of whether it frees heap storage and runs on an independent later eligible
  operation of the same route (`waiting_route_peer_failure_always_later_op`,
  `waiting_route_eligible_and_no_service`). On a non-waiting route, heap-releasing endings in
  that shared work go to the release service while proven zero-heap endings remain eligible
  inline (`peer_heap_none_forbids_inline_requires_handoff`,
  `nonwaiting_route_peer_failure_heap_split`, `inline_and_handoff_disjoint`,
  `trigger4_both_subruns_require_isolation`).
* `req~ssr-strict-report-routes-ending-paths~2`: `Route.endingPath : Field EndingPath`,
  `Report.endingPaths`, and `endingPathField` record the exact 3-way absence state
  (`undeclared`, `missing`, `unavailable`) distinct from `inapplicable`, with `undeclared` >
  `missing` > `unavailable` precedence (`ending_path_absence_states_distinct`,
  `ending_path_absence_precedence`).
* `req~ssr-strict-report-ack-target-resolution~1`: `resolveAckTarget` applies record-level
  precedence (`multiTarget` > `missing` > active-match count across part and package records via
  `ackMatches`: `0` `zeroTargets`, `1` `resolved`, `> 1` `sourceCollision`), proved in
  `ack_target_resolution_precedence`, `ack_single_entry_count`, `ack_collision_unmatched`, and
  `ack_resolution_order_independent`.
* `req~ssr-qos-deadline-and-event-only~2`: omitting `event_only()` means `false`, and one
  endpoint that declares both a deadline and `event_only()` is refused in every mode, naming
  its route, both settings and the endpoint keys (`deadline_and_event_only_refused`); detector
  event-only keys are collected independently of deadline absence
  (`detector_event_only_refused`).
* `req~ssr-qos-neither-asil-refusal-forbidden~1`: `neitherTriggers` emits a `Severity.forbidden`
  finding for ASIL non-detector receive routes declaring neither a deadline nor `event_only()`
  (`asil_neither_forbidden_refused`).
* `req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-wake~4`,
  `req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-time-only-unsupported-refused~3`,
  and `req~ssr-wait-returns-on-peer-death~4`: `WaitLoop` / `stepTimeOnly` / `stepWait` /
  `runWait` / `admitWait` in [Timing.lean](../UPProtocol/Spec/Safety/Timing.lean) prove the
  `W + 3` recheck-pass ceiling, attained with equality in the interruption walkthrough
  (`W = 2`, exactly 5 passes), with interruption-absorbing time-only continuation (absorbing
  early false `timerResume` strictly before `D` without premature expiry or pass consumption),
  no repeated equality check at `t = D` and at most one bounded finalization step
  (`repeated_equality_check_rejected`, `finalization_steps_le_one`). An observed ready recheck
  `.wake t true` at `t ≤ D` returns ready with no later rescue event, while a first ready
  observation after `D` expires; false wakes are filtered without granting readiness. Setup
  refuses backends lacking either interruption absorption or bounded non-spinning deadline
  finalization (`WaitSetup.boundedFinalization`, which defaults to `false` and must be
  declared), prompt peer-death and terminal
  send-failure return (`WaitEvent.sendFail` / `WaitOutcome.sendFailed`), `t = D` non-re-entry,
  and temporal outcome correctness (`wait_passes_bounded`, `time_only_absorbs_interruptions`,
  `early_false_timer_resume_absorbed`, `early_resume_preserves_peer_death`,
  `wait_setup_refuses_unsupported`, `time_only_filters_wakes_preserves_peer_death`,
  `exact_deadline_commits_nothing`, `done_immutable`, `no_early_expiry`,
  `late_terminal_expires`).
* `req~ssr-nonwaiting-release-service-starts-autonomously~1` and
  `req~ssr-nonwaiting-release-service-destroys~3`: `autonomous_dispatch` shows the service
  starts destruction with no further application call; `normal_completion` and `no_replay` show
  single completion under normal return; `stalled_forever` / `no_eventual_return` keep
  completion conditional on policy-named dependency progress.
* Claim fields keep their exact 3-way absence state (`req~ssr-strict-report-claims-phases~2`,
  `req~ssr-strict-report-claims-domain~3`, `req~ssr-strict-report-claims-fault-sets~2`,
  `req~ssr-strict-report-claims-evidence-state~2`) and `req~ssr-qos-deadline~4` matches
  `Timing.detection`, `arrival_recorded`, and `prequeue_expiry_no_arrival`.
* Every cited SID resolves identically in `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`.
