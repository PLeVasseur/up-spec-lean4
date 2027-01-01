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

## Strict-mode policy algebra and one-way `ModeLock` initialization

[StrictMode](../UPProtocol/Spec/Safety/StrictMode.lean) models build-time strict-mode locking
without prose report schemas. `Mode` enumerates the four policy states (`off`, `report`,
`enforce`, `locked`), and the build-indexed family `Selection : Bool → Type` makes weaker
selections unrepresentable when `locked = true` (the sole constructor of `Selection true` is
`.locked`).

| Build flag (`locked`) | `request : Option Mode` | `selectMode locked request` |
| --- | --- | --- |
| `true` | `none` or `some .locked` | `some .locked` |
| `true` | `some .off`, `some .report`, `some .enforce` | `none` |
| `false` | `none` or `some .off` | `some .off` |
| `false` | `some .report` / `some .enforce` | `some .report` / `some .enforce` |
| `false` | `some .locked` | `none` |

`compatible locked m` is `(selectMode locked (some m)).isSome`. The
[strict-mode proofs](../UPProtocol/Thm/Safety/StrictMode.lean) establish:

* `locked_selection_unique`: every `Selection true` equals `.locked` with `s.mode = .locked`.
* `selectMode_locked_rejects_weaker`: a locked build rejects every explicit request `m ≠ .locked`.
* `selectMode_some_mode` and `selectMode_compatible`: every accepted explicit request preserves
  the requested mode and satisfies `compatible locked s.mode = true`.
* `compatible_iff_locked`: `compatible locked m = true ↔ (locked = true ↔ m = .locked)`.

Executable ground checks for every `(locked, request)` pair live in
[StrictMode examples](../UPProtocol/Examples/Safety/StrictMode.lean) (including
`selectMode_unlocked_rejects_locked`).

### One-way `ModeLock` lifecycle

[Startup](../UPProtocol/Spec/Safety/Startup.lean) wraps `selectMode` in a generic one-way
initialization state machine `ModeLock α` parameterized by the accepted runtime configuration
type `α` and an admission predicate `allow : Mode → α → Bool`:

* `Phase α` progresses monotonically through `.init` (`rank = 0`), `.running mode config`
  (`rank = 1`), and terminal `.stopped mode config` (`rank = 2`).
* `ModeLock α` carries the immutable build flag `locked`, a linear initialization handle counter
  `nextToken`, and `phase`. `ModeLock.initial α locked` starts at `⟨locked, 0, .init⟩`.
* `ModeLock.step allow s a` handles `.enter token request config`, `.traffic`, and `.stop`,
  returning the next state and an optional typed `Refusal` (`.staleToken`, `.lockConflict`,
  `.admissionFailed`, `.invalidPhase`, `.alreadyStopped`). Presenting the current `nextToken`
  in `.init` always increments `nextToken` even on lock conflict or admission failure so a
  consumed handle cannot be replayed.
* `ModeLock.run allow s xs` folds `ModeLock.step` over a finite action list, `ModeLock.Invariant`
  requires compatible mode, `allow m cfg = true`, and `0 < nextToken` once running or stopped,
  and `Reachable` gives the reflexive-transitive closure of single steps.

The [startup proofs](../UPProtocol/Thm/Safety/Startup.lean) establish preservation across
arbitrary traces:

* Single-step and multi-step monotonicity and invariant preservation: `step_mono`,
  `step_preserves_invariant`, `run_mono`, `run_preserves_invariant`, `reachable_iff_run`, and
  `reachable_from_initial`.
* Immutability and absorption: once `.running m cfg`, no trace reverts to `.init` or changes
  `(m, cfg)` (`step_running_immutable`, `run_running_immutable`); once `.stopped m cfg`, every
  action returns `.alreadyStopped` without changing state (`step_stopped_absorbing`,
  `run_stopped_absorbing`).
* Lock enforcement and linear-token consumption: `reachable_locked_enforced` proves that every
  running or stopped state reachable from `ModeLock.initial α true` runs strictly in `.locked`
  with `allow .locked cfg = true`, and `consumed_token_never_admitted` proves that any token
  presented in `.init` is permanently rejected across all subsequent traces.

Executable traces exercising stale tokens, lock conflicts, admission failures, traffic, and
one-way stop live in [Startup examples](../UPProtocol/Examples/Safety/Startup.lean).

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

[Installation](../UPProtocol/Spec/Safety/EndToEndFFI.lean) (`installChecked` and its `Option`
projection `install`) checks package equality, serial freshness, platform boundary checks,
channel validation (`checkChannel`), physical access isolation (`access`), strict-mode lock
compatibility (`selectMode p.locked request`), mandatory deadline validation (`deadlineError`),
and full package qualification (`qualified`). Refusals return typed `InstallError` causes
(`.packageMismatch`, `.staleSerial`, `.boundaryFailed`, `.channelRefused`, `.accessRefused`,
`.modeRefused .lockConflict`, `.deadlineRefused`, `.notQualified`, `.reinstallNotQuiescent`).
Both `installChecked`/`install` and `reinstallChecked`/`reinstall` accept an optional
`entryTick : Nat := 0` to initialize `monitor`, `lastBoundary`, and `lastActual` at nonzero
startup epochs (`nonzero_entryTick_no_spurious_miss`).
[Platform.Contract](../UPProtocol/Spec/Platform/Contract.lean) (`platformInstalled`) composes
`installChecked`, `admitPlatform`, and `releaseEligible` (`installed_refuses_lock_conflict`,
`installed_refuses_unlocked_on_locked`).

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
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. Run `lake --no-cache --wfail build`,
`up-lean-check spec-audit --project .`, module-wide `nanoda_bin` replay with
`"unpermitted_axiom_hard_error": true`, and theorem-scoped
`lake check --from-export ... --paranoid`. The results concern the stated Lean properties and
grant no SDK or certification credit.

[topic]: ../UPProtocol/Thm/Safety/ProtectedTopic.lean
[replay]: ../UPProtocol/Thm/Safety/Replay.lean
[timing]: ../UPProtocol/Thm/Safety/Timing.lean
[ffi]: ../UPProtocol/Thm/Safety/EndToEndFFI.lean


## Coverage of the sealed specification

Counting the requirement and design references in the Lean sources and documentation
gives a traceability index to the Stage 5 sealed specification. The companion controls check
particular historical behaviors and mutations. A control without a direct reference needs its
individual declaration, witness and refinement chain to justify any claim of coverage.
