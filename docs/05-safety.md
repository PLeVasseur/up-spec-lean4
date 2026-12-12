# 05 · ASIL B safety and freedom from interference

Import `UPProtocol.Safety`. Start at [`EndToEndFFI.freedom_from_interference`](../UPProtocol/Safety/EndToEndFFI.lean)
and its named results in `Guarantee`. The companion `example_guarantee` instantiates **every hypothesis**
for a nonempty fault trace. The model targets the `up-rust` overlay at tree
`c3ac9583e4410d10fb414bd87de44a0c53325c8e`. It establishes a conditional design result.
Actual deployment evidence, qualification, Rust behavior, platform timing and SDK conformance remain separate.

## What a receiving application gets

For one serialized Publish route, assume an independently identified dedicated sender, a continuous reference
incarnation, protected memory and scheduling within a supported package. A received body either equals
the original, or a transmission error leaves the original tag intact and changes the recomputed CRC.
Outside ports may supply arbitrary bytes. Under these conditions, every finite prefix of the modeled
interference leaves the ASIL payloads, capacity and replay history unchanged. Every subsequent accepted
sample contains the sent bytes. No replay of its counter can be delivered within the retained reference.
With a genuinely free selected slot, a new valid sample still succeeds. The release protocol gives the
credit back once physical completion occurs.

The time bound covers **one service opportunity** and, separately, reaction to a true silent gap. The
package must reserve dispatch and bound the fixed work plus per-byte cost. The theorem does not bound
the time to process an arbitrarily long list of peer events, promise a useful message from a failed sender,
or turn every corrupt arrival into silence. The installation uses a trusted port designation, clock readings,
complete policy inputs, truthful evidence and complete transitive resource footprints. Lean checks the
consequences of those inputs. Package review must establish their accuracy.

## Reading the models

1. [StrictMode](../UPProtocol/Safety/StrictMode.lean) separates policy (`off`, `report`, `enforce`,
   `locked`) from the lifecycle (`init → configuring → sealed → running → degraded / safeStop`).
   Sealing abstracts successful checks at initialization and transition. Fault and stop are supervisory
   observations. A refused trace ends at `none`. There is no reopening of the instance. Deviation facts
   are supplied per reached route. Acknowledgements already name one ID in scope and carry metadata.
   Report records reachable findings and Off produces none. A route's `required` field represents an
   explicit scope request. A label alone requests no claim. `zero_silent_downgrade` and
   `running_admission` preserve checked-policy and strict refusals even when other findings are warnings.
   The composition chooses Locked to exercise the strongest build guard.
2. [AssumptionsOfUse](../UPProtocol/Safety/AssumptionsOfUse.lean) separates an embedded panic check from
   release evidence. The release gate also checks overflow, test hooks, declared image and reviewed inventory
   changes for the element, wire and binding. All timing inputs use one monotonic tick. For a periodic
   detector with period plus jitter at most `D` and maximum reporting delay `L`, recorded gaps through
   `D + L` cannot cause a miss. Both outcomes are possible through `D + L + r` above the threshold.
   Longer gaps must count. `512r ≤ D + L`. A delayed first report can shorten a measured gap by `L`,
   so the guaranteed true-gap threshold is `D + 2L + r`. Detection and publication cost
   `D + 2L + r + J`. Read and reaction are additional. Without an established `J`, counting still works
   and timed reliance fails. A narrowed-generation thread watchdog separately protects the strict
   `2^28` call-slot and `2^22` peer-entry reuse windows.
3. [PendingCleanup](../UPProtocol/Safety/PendingCleanup.lean) gives each slot one permit, meaning
   one sample credit. A Class 2 heap permit is a static declaration. A slot already contains its deferred
   return record. Submit, dispatch and physical completion consume at most three successful transitions
   for either owner. `completed + 1 = issued + available` holds through every accepted step. Tenures
   are logical non-wrapping identifiers. The protected-resource check excludes both retention and occupation,
   including reached locks and worker capacity. Same-dependency waits are distinguished from unrelated
   returns. A blocked destructor stays charged, even indefinitely.
4. [ProtectedTopic](../UPProtocol/Safety/ProtectedTopic.lean) recomputes CRC-64/XZ over 24 big-endian header
   octets and the serialized payload, with the eight stored CRC octets excluded. It checks the `123456789`
   vector. The model starts after header decoding and Data-ID derivation. It takes `UMessage.payload` and
   the Data-ID derived from `UAttributes.source` as inputs (snapshot `up-core-api/uprotocol/v1/umessage.proto`,
   field 2, and `up-core-api/uprotocol/v1/uattributes.proto`, field 3). The topic's **delivery** decision
   needs only the high counter because even clear late bits are refused. Distinguishing late, repeated and
   lost counters for diagnostics, late RPC requests and restart adoption would require more state.
5. [EndToEndFFI](../UPProtocol/Safety/EndToEndFFI.lean) checks installation once. The runtime receives only
   the selected channel and current receiver state. `auditPrefix` tries each QM memory command and frame
   injection, failing if any frame is delivered. `prefix_isolated` proves that this failure is impossible for
   covered disturbances. `Progress` describes the next successful operation and its possible return.
   The stored-value proof checks actual byte lists. The time model charges bounded fixed work and per-byte
   cost using a prechecked extent supplied in constant time. The Lean lists describe values, not an
   allocation or runtime cost model of a Rust implementation.

## Worked checks

The running fixture uses `D = 1000`, `L = 24`, `r = 2` and `J = 10`. A recorded gap of 1024 counts
zero misses, 1026 allows either result and 1027 counts one. Detection costs at most 1060 ticks, followed
by 20 ticks to read and 30 to react. The example reaches the 1110-tick FTTI exactly. Reducing the route
budget to 1109 fails admission to the timed profile. In `trial` a cross-partition write and a replay of
counter 4 precede the valid counter 5. The two tables end holding `[1,2,3]` and `[99]` respectively.
A changed payload with the original CRC fails, while recomputing a consistent tag on wrong data exhibits
the documented residual.

## Specification findings and claim limits

| ID | Consequence for the proof |
| --- | --- |
| L05-GAP-01 | RF2/RF3 ask for unreachable denied subjects. Only the dispatcher can receive these synthetic inputs, as RF6 explains. |
| L05-GAP-02 | A recorded gap alone cannot detect every latency overrun. The external latency watchdog needs independent arrival timestamps. |
| L05-GAP-03 | In discrete time the last band tick may go uncounted. The package must charge the first strictly later check and scheduling to `J`. |
| L05-GAP-04 | CRC covers accidental changes within its fault coverage. A consistent wrong value or a collision remains possible. |
| L05-GAP-05 | Lost reference state or displaced-incarnation adoption can admit old traffic. The proof retains one reference throughout. |
| L05-GAP-06 | Shared queues and aggregate monitoring permit starvation. The profile reserves ingress, slots and service opportunities. |
| L05-GAP-07 | “Destroy later” needs a progress condition. Indefinite waits preserve ownership, and physical completion restores the permit. |

The residuals in 04–06 are explicit limits on broader claims. They are included to prevent reading the
conditional theorem as a blanket guarantee. The full findings record distinguishes them from wording issues.

## Reproducing the checks

Run `lake build UPProtocol.Safety` with Lean 4.36.0. Import `UPProtocol.Safety` in a Lean check file and
use `#print axioms UPProtocol.Safety.EndToEndFFI.freedom_from_interference` to inspect the top result.
The build evaluates the positive, boundary and negative `#guard` checks in every module.

## Source map

Names are relative to each module under `UPProtocol.Safety`. The file key gives the exact path
in the frozen tree. Each row groups declarations by the requirements they model or depend on.

The narrative overviews `safety/elements/up-rust/claims-and-scope.adoc` and
`safety/elements/up-rust/operating-modes-runtime.adoc` point to the normative items below.

| Key | Specification file |
| --- | --- |
| F01 | `safety/README.adoc` |
| F02 | `safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc` |
| F03 | `safety/elements/up-rust/strict-mode/states.adoc` |
| F04 | `safety/elements/up-rust/strict-mode/how-checks-run.adoc` |
| F05 | `safety/elements/up-rust/strict-mode/severities-and-refusals.adoc` |
| F06 | `safety/elements/up-rust/strict-mode/acknowledgements-and-deviations.adoc` |
| F07 | `safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc` |
| F08 | `safety/elements/up-rust/assumptions-of-use/target-and-toolchain.adoc` |
| F09 | `safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc` |
| F10 | `safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc` |
| F11 | `safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc` |
| F12 | `safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc` |
| F13 | `safety/elements/up-rust/assumptions-of-use/supervision-and-isolation.adoc` |
| F14 | `safety/languages/rust-assurance/element-and-wire-inventories.adoc` |
| F15 | `safety/languages/rust-assurance/binding-inventories-and-methods.adoc` |
| F16 | `safety/elements/up-rust/build/build-checks-and-classic-routes.adoc` |
| F17 | `safety/elements/up-rust/assumptions-of-use/build-configuration.adoc` |
| F18 | `safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc` |
| F19 | `safety/elements/up-rust/assumptions-of-use/e2e-senders-and-declarations.adoc` |
| F20 | `safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc` |
| F21 | `safety/requirements/up-rust/up-l1/bindings/interface/arrivals-failures-and-responses.adoc` |
| F22 | `safety/elements/up-rust/assumptions-of-use/timing-watchdogs-and-monitors.adoc` |
| F23 | `safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc` |
| F24 | `safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc` |
| F25 | `safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc` |
| F26 | `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc` |
| F27 | `safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc` |
| F28 | `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc` |
| F29 | `safety/requirements/up-rust/up-l1/runtime/lease-drops.adoc` |
| F30 | `safety/requirements/up-rust/up-l1/runtime/pending-cleanup-isolation.adoc` |
| F31 | `safety/elements/up-rust/assumptions-of-use/transport-access-and-qualified-parts.adoc` |
| F32 | `safety/elements/up-rust/assumptions-of-use/application-reactions-and-platforms.adoc` |
| F33 | `safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc` |
| F34 | `up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc` |
| F35 | `up-l1/wires/e2e/frame-checks-and-refusals.adoc` |
| F36 | `up-l1/wires/e2e/replay-window.adoc` |
| F37 | `safety/elements/up-rust/assumptions-of-use/e2e-selection-and-mechanisms.adoc` |
| F38 | `safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc` |

### [Entry point](../UPProtocol/Safety.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `UPProtocol.Safety` | F01 `req~safety-boundary-requirements-filed-under-safety~1`<br>F02 `req~ssr-element-configurations~1` |

### [StrictMode](../UPProtocol/Safety/StrictMode.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `Mode`, `Mode.enforcing`, `selectMode`, `locked_only` | F03 `req~ssr-strict-states~1`, `req~ssr-strict-default-state~1`, `req~ssr-strict-default-state-locked~1`, `req~ssr-strict-locked-follows-enforce~1`<br>F04 `req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1` |
| `Scope`, `Severity`, `Evidence`, `Finding`, `check`, `denied_is_route_scoped` | F05 `req~ssr-strict-severities~1`<br>F03 `req~ssr-strict-off-no-check~1`, `req~ssr-strict-off-no-finding~1`<br>F06 `req~ssr-strict-deviation-refused~1`, `req~ssr-strict-known-failure-refused~1` |
| `Acknowledgement`, `current`, `stale_denied` | F06 `req~ssr-strict-ack-revision~1`, `req~ssr-strict-ack-names-identifier~1`, `req~ssr-strict-ack-names-revision~1`, `req~ssr-strict-ack-not-by-type~1`, `req~ssr-strict-ack-has-reference~1`, `req~ssr-strict-ack-has-approver~1`, `req~ssr-strict-ack-has-date~1`, `req~ssr-strict-ack-raised-revision-stale~1`, `req~ssr-strict-ack-scope-bound~1` |
| `Refusal`, `refuse`, `rf2_rf3`, `synthetic_denial` | F05 `req~ssr-strict-off-report-no-refusal~1`, `req~ssr-strict-off-report-no-refusal-transport~1`, `req~ssr-strict-off-report-no-refusal-route~1`, `req~ssr-strict-enforce-refuses-transition~1`, `req~ssr-strict-severity-warning-no-refusal~1` |
| `external_ignored` | F05 `req~ssr-strict-no-refusal-external-finding~1` |
| `report`, `report_without_refusal` | F03 `req~ssr-strict-off-no-report~1`<br>F07 `req~ssr-strict-report~1`, `req~ssr-strict-report-findings~1`, `req~ssr-strict-report-findings-severity~1`<br>F05 `req~ssr-strict-severity-warning-reported~1` |
| `clear`, `unrelated_deviation`, `denied_targets_only_route`, `refusal_blocks`, `missing_ack_refused` | F05 `req~ssr-strict-enforce-refuses~1`, `req~ssr-strict-refusal-route-scoped~1`<br>F06 `req~ssr-strict-deviation-refused~1`, `req~ssr-strict-deviation-unreached-not-refused~1` |
| `Route`, `Setup`, `admit`, `zero_silent_downgrade` | F08 `aou~seooc-assurance-scope-required~1`<br>F09 `req~ssr-claim-admitted-on-evidence~1`, `req~ssr-claim-unestablished-refused~1`, `req~ssr-claim-not-requested-by-level-or-mode~1`<br>F10 `req~ssr-qos-no-silent-weakening~1`<br>F05 `req~ssr-strict-enforce-refuses~1` |
| `core_refusal` | F05 `req~ssr-strict-ordinary-refusals-hold~1`, `req~ssr-strict-ordinary-refusals-no-report-substitution~1`<br>F10 `req~ssr-qos-unhonorable-refused~1` |
| `ready`, `Certified`, `step_certified`, `run_certified`, `running_admission` | F11 `req~ssr-mode-entry-admission~1`, `req~ssr-mode-entry-route-refused~1`, `req~ssr-mode-entry-storage-placed~1`, `req~ssr-mode-entry-clock~1`<br>F05 `req~ssr-strict-enforce-refuses-transition~1`<br>F09 `req~ssr-claim-unestablished-refused~1` |
| `Phase`, `Event`, `step`, `run`, `one_way` | F11 `req~ssr-mode-entry~1`<br>F12 `req~ssr-mode-one-way~1`, `req~ssr-mode-no-readmit~1`, `req~ssr-mode-no-reenable~1`<br>F04 `req~ssr-strict-no-runtime-checker~1`<br>F13 `aou~seooc-supervisor-restarts-or-safe-state~1` |
| `exampleRoute`, `exampleSetup`, `startup` | F03 `req~ssr-strict-default-state-locked~1`<br>F05 `req~ssr-strict-severity-warning-no-refusal~1`<br>F11 `req~ssr-mode-entry~1` |

### [AssumptionsOfUse](../UPProtocol/Safety/AssumptionsOfUse.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `Inventory`, `Inventory.passes` | F14 `req~ssr-unsafe-inventory-check~1`, `req~ssr-wire-unsafe-change-detection~1`<br>F15 `req~ssr-binding-unsafe-change-detection~1` |
| `Binary`, `buildGuard` | F16 `req~ssr-asil-build-check-provided~1`, `req~ssr-asil-build-check-refuses-unwind~1`<br>F17 `aou~seooc-asil-profile~1`, `aou~seooc-asil-profile-overflow-checks~1` |
| `releaseGate`, `released_reviewed`, `reviewed`, `exampleBinary` | F14 `req~ssr-unsafe-no-failing-release~1`, `req~ssr-wire-unsafe-change-detection-release~1`<br>F15 `req~ssr-binding-unsafe-change-detection-release~1`<br>F17 `aou~seooc-image-built-from-declaration~1`, `aou~seooc-no-test-hook~1`, `aou~seooc-final-image-no-test-hook~1`, `aou~seooc-asil-profile~1`, `aou~seooc-asil-profile-overflow-checks~1` |
| `Timing`, `exampleTiming` | F18 `aou~seooc-route-semantic-traffic-declared~1`, `aou~seooc-route-deadline-declared~1`, `aou~seooc-route-reaction-budget-declared~1`, `aou~seooc-timing-budget-fit~1`<br>F19 `aou~seooc-e2e-detector-deadline~1` |
| `threshold`, `missed`, `no_early_miss`, `beyond_band` | F20 `req~ssr-qos-deadline~1`, `req~ssr-qos-miss-beyond-band-counted~1`, `req~ssr-qos-band-miss-permitted~1`, `req~ssr-qos-no-miss-under-threshold~1`, `req~ssr-qos-deadline-resolution~1` |
| `newMiss`, `once_per_gap` | F20 `req~ssr-qos-gap-counted-once~1` |
| `recordedGap`, `periodic_no_miss`, `true_gap_detected` | F20 `req~ssr-qos-deadline~1`, `req~ssr-qos-arrival-pull~1`<br>F21 `req~ssr-binding-arrival-reports~1`<br>F18 `aou~seooc-route-semantic-traffic-declared~1` |
| `watchdog`, `watchdog_detects`, `watchdog_sound` | F20 `req~ssr-qos-deadline~1`, `req~ssr-qos-miss-beyond-band-counted~1`<br>F22 `aou~seooc-allow-deadline-detection~1`<br>F21 `req~ssr-binding-arrival-latency-kept~1` |
| `detection`, `no_finite_claim` | F23 `req~ssr-qos-detection-bound-stated~1`, `req~ssr-qos-detection-bound-unestablished~1`, `req~ssr-qos-unestablished-j-monitoring-operates~1`<br>F18 `aou~seooc-no-unbounded-reliance~1` |
| `budgetEvidence`, `unfit_refused`, `timely_route` | F09 `req~ssr-detection-bound-refused~1`, `req~ssr-detection-bound-reported~1`, `req~ssr-detection-bound-finding-not-refused~1`<br>F03 `req~ssr-strict-locked-follows-enforce~1` |
| `fits`, `dual_arrival_fit` | F22 `aou~seooc-allow-l-and-j-separately~1`, `aou~seooc-allow-j-separately~1`, `aou~seooc-allow-later-read~1`<br>F18 `aou~seooc-timing-bounds-fit-ftti~1`<br>F23 `req~ssr-qos-detection-bound-stated~1` |
| `Service`, `scheduled`, `checkGap`, `completion`, `silence_progress`, `exampleService` | F22 `aou~seooc-allow-deadline-detection~1`, `aou~seooc-allow-later-read~1`<br>F18 `aou~seooc-timing-bounds-fit-ftti~1`, `aou~seooc-deployment-within-timing-package~1`<br>F20 `req~ssr-qos-miss-beyond-band-counted~1`<br>F23 `req~ssr-qos-detection-bound-stated~1` |
| `ThreadWatchdog`, `protectedReuse`, `stallAlarm`, `no_alarm_within_windows` | F22 `aou~seooc-narrowed-watchdog~1`, `aou~seooc-narrowed-watchdog-supervises-all-threads~1`, `aou~seooc-narrowed-watchdog-detects-stall~1`, `aou~seooc-narrowed-watchdog-call-slot-bound~1`, `aou~seooc-narrowed-watchdog-peer-entry-bound~1`, `aou~seooc-watchdog-reaction~1` |

### [PendingCleanup](../UPProtocol/Safety/PendingCleanup.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `Owner`, `Payload`, `Occupancy`, `Slot`, `empty`, `available`, `Balanced`, `empty_balanced` | F24 `req~ssr-pending-value-owned~1`, `req~ssr-pending-charged-element~1`, `req~ssr-pending-charged-binding~1`<br>F25 `req~ssr-return-reserved~1`, `req~ssr-return-reserved-binding~1` |
| `acquire`, `acquire_balanced`, `pending_charged` | F26 `req~ssr-exhaustion-genuine~1`, `req~ssr-exhaustion-genuine-binding~1`<br>F24 `req~ssr-stall-charged-element~1`, `req~ssr-stall-charged-binding~1` |
| `Action`, `Token`, `release`, `stale_token` | F24 `req~ssr-nonwaiting-drop-handoff~1`<br>F27 `req~ssr-ownership-passed-once~1`, `req~ssr-ownership-passed-once-binding~1`, `req~ssr-cleanup-not-replayed~1`<br>F25 `req~ssr-service-only-handed-element~1`, `req~ssr-service-only-handed-binding~1` |
| `remaining`, `cleanup`, `cleanup_accounting`, `release_accounting`, `bounded_cleanup` | F25 `req~ssr-service-work-bounded~1`, `req~ssr-service-work-bounded-binding~1`, `req~ssr-cleanup-wait-scoped~1`, `req~ssr-cleanup-wait-scoped-binding~1`<br>F28 `req~ssr-bound-work-peer-independent~1` |
| `credit_requires_completion` | F27 `req~ssr-charge-not-restored-early-element~1`, `req~ssr-charge-not-restored-early-binding~1`<br>F26 `req~ssr-release-completion-counted~1` |
| `returnPath`, `complete_once`, `round_trip` | F27 `req~ssr-charge-restored-on-completion~1`, `req~ssr-charge-restored-on-completion-binding~1`, `req~ssr-charge-restored-at-most-once-element~1`, `req~ssr-charge-restored-at-most-once-binding~1`<br>F29 `req~ssr-release-lease-drop-after-release~1` |
| `Operation`, `Need`, `Footprint`, `isolated`, `protected_paths` | F30 `req~ssr-cleanup-isolated~1`, `req~ssr-cleanup-isolated-occupy-bounded-op-element~1`, `req~ssr-cleanup-isolated-hold-bounded-op-binding~1`, `req~ssr-cleanup-isolated-occupy-bounded-op-binding~1`<br>F26 `req~ssr-cleanup-isolation-transitive~1` |
| `servicesReady`, `both_services` | F24 `req~ssr-release-service-refused~1`, `req~ssr-release-service-isolation-refused~1`, `req~ssr-release-service-isolation-refused-binding~1`<br>F25 `req~ssr-service-autonomous~1`, `req~ssr-service-autonomous-binding~1` |
| `sharesWait` | F25 `req~ssr-cleanup-wait-named-dependency-only-element~1`, `req~ssr-cleanup-wait-named-dependency-only-binding~1`, `req~ssr-cleanup-wait-isolation-element-unrelated-returns~1` |
| `Request`, `Memory`, `update`, `applyRequest`, `other_partition`, `other_slot` | F13 `aou~seooc-process-memory-protection~1`, `aou~seooc-asil-qm-coexistence-verified~1`<br>F31 `aou~seooc-peer-access~1`<br>F11 `req~ssr-mode-entry-storage-placed~1` |
| `Conserves`, `request_conserves` | F25 `req~ssr-return-reserved~1`, `req~ssr-return-reserved-binding~1`<br>F24 `req~ssr-pending-charged~1`<br>F27 `req~ssr-charge-restored-on-completion~1` |
| `peerTrace`, `qm_isolation`, `asil_progress`, `exampleMemory`, `backlog` | F30 `req~ssr-cleanup-isolated-hold-caller-recv-element~1`, `req~ssr-cleanup-isolated-occupy-caller-recv-binding~1`<br>F13 `aou~seooc-process-memory-protection~1`<br>F32 `aou~seooc-peer-rates~1`<br>F28 `req~ssr-bound-work-peer-independent~1` |

### [ProtectedTopic](../UPProtocol/Safety/ProtectedTopic.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `Port`, `outside_port` | F31 `aou~seooc-peer-access~1`, `aou~seooc-two-way-service-level~1`<br>F33 `aou~seooc-e2e-no-authentication-accepted~1` |
| `Counter`, `Body`, `Frame` | F34 `req~wire-e2e-common-profile-v1~1`, `req~wire-e2e-common-topic-header-used~1`, `req~wire-e2e-common-counter-value~1`, `req~wire-e2e-common-start-value~1`, `req~wire-e2e-common-entropy-value~1`, `req~wire-e2e-common-length-value~1` |
| `bigEndian`, `covered` | F34 `req~wire-e2e-common-header-integers-big-endian~1`, `req~wire-e2e-common-header-integers-exact-width~1`, `req~wire-e2e-common-crc-stored-crc-excluded~1`, `req~wire-e2e-common-serialized-coverage~1` |
| `crcBit`, `crcByte`, `crc` | F34 `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-crc-one-calculation~1` |
| `Channel`, `History`, `fresh` | F19 `aou~seooc-e2e-one-live-sender~1`, `aou~seooc-e2e-senders-declared~1`<br>F35 `req~wire-e2e-first-frame-delivered~1`<br>F36 `req~wire-e2e-window-highest-kept~1`, `req~wire-e2e-window-judges-frame~1`, `req~wire-e2e-window-late-topic-refused~1` |
| `Verdict`, `judge`, `Checked`, `accepted_checks` | F35 `req~wire-e2e-corrupt-first~1`, `req~wire-e2e-undeclared-before-mismatch~1`, `req~wire-e2e-identity-mismatch-refused~1`, `req~wire-e2e-detects-judges-counter~1`, `req~wire-e2e-length-crc-corrupt~1`<br>F36 `req~wire-e2e-window-repeat-refused~1` |
| `corrupt_rejected`, `CoveredFault`, `integrity` | F34 `req~wire-e2e-common-crc-compare~1`<br>F35 `req~wire-e2e-length-crc-corrupt~1`<br>F33 `aou~seooc-e2e-undetectable-faults-accepted~1`, `aou~seooc-e2e-no-authentication-accepted~1`, `aou~seooc-e2e-residuals-accepted~1` |
| `advance`, `observe`, `remains_stale`, `replay_rejected` | F36 `req~wire-e2e-window-judges-frame~1`, `req~wire-e2e-window-repeat-refused~1`, `req~wire-e2e-window-late-topic-refused~1`, `req~wire-e2e-window-below-floor-refused~1`, `req~wire-e2e-window-out-of-window-refused~1`<br>F33 `aou~seooc-e2e-residuals-accepted~1` |
| `exampleChannel`, `exampleBody`, `sealExample`, `exampleFrame`, `wrongData` | F34 `req~wire-e2e-common-profile-v1~1`, `req~wire-e2e-common-crc-parameters~1`<br>F33 `aou~seooc-e2e-undetectable-faults-accepted~1` |

### [EndToEndFFI](../UPProtocol/Safety/EndToEndFFI.lean)

| Lean declarations | File and `oft-sid` |
| --- | --- |
| `Execution`, `responseTime`, `response_bounded` | F28 `req~ssr-bound-work~1`, `req~ssr-bound-work-peer-independent~1`<br>F18 `aou~seooc-timing-budgets~1`, `aou~seooc-deployment-within-timing-package~1`, `aou~seooc-timing-bounds-fit-ftti~1` |
| `Deployment`, `installed` | F02 `req~ssr-element-configurations~1`<br>F08 `aou~seooc-assurance-scope-required~1`, `aou~seooc-route-timing-bound-required~1`<br>F04 `req~ssr-strict-lock~1`<br>F09 `req~ssr-claim-unestablished-refused~1`<br>F24 `req~ssr-release-service-isolation-refused~1` |
| `Receiver`, `receive`, `delivery` | F33 `aou~seooc-e2e-one-decoding-thread~1`<br>F37 `aou~seooc-e2e-protection-supplied~1`<br>F36 `req~wire-e2e-window-judges-frame~1`, `req~wire-e2e-window-repeat-refused~1`<br>F35 `req~wire-e2e-length-crc-corrupt~1`<br>F11 `req~ssr-mode-entry-storage-placed~1` |
| `Interference`, `Disturbance`, `disturbance_refused` | F38 `req~ssr-peer-fault-model~1`<br>F31 `aou~seooc-peer-access~1`<br>F33 `aou~seooc-e2e-undetectable-faults-accepted~1`, `aou~seooc-e2e-residuals-accepted~1`<br>F36 `req~wire-e2e-window-repeat-refused~1` |
| `auditPrefix`, `prefix_isolated` | F13 `aou~seooc-process-memory-protection~1`<br>F31 `aou~seooc-peer-access~1`<br>F32 `aou~seooc-peer-rates~1`<br>F38 `req~ssr-peer-fault-model~1`<br>F26 `req~ssr-cleanup-isolation-transitive~1` |
| `Progress`, `useful_progress` | F32 `aou~seooc-peer-rates~1`<br>F26 `req~ssr-throughput-claim-refused-element~1`, `req~ssr-recovery-claim-refused~1`<br>F27 `req~ssr-charge-restored-on-completion~1`<br>F36 `req~wire-e2e-window-repeat-refused~1` |
| `Guarantee`, `freedom_from_interference`, `example_guarantee` | F02 `req~ssr-element-configurations~1`<br>F09 `req~ssr-claim-unestablished-refused~1`<br>F05 `req~ssr-strict-enforce-refuses-transition~1`<br>F13 `aou~seooc-process-memory-protection~1`<br>F32 `aou~seooc-peer-rates~1`, `aou~seooc-peer-progress-detection~1`<br>F33 `aou~seooc-e2e-residuals-accepted~1`<br>F36 `req~wire-e2e-window-repeat-refused~1`<br>F26 `req~ssr-cleanup-isolation-transitive~1`<br>F27 `req~ssr-charge-restored-on-completion~1`<br>F28 `req~ssr-bound-work-peer-independent~1`<br>F18 `aou~seooc-timing-bounds-fit-ftti~1` |
| `exampleDeployment`, `initial`, `outsider`, `replay`, `trial` | F19 `aou~seooc-e2e-one-live-sender~1`<br>F31 `aou~seooc-peer-access~1`<br>F38 `req~ssr-peer-fault-model~1`<br>F36 `req~wire-e2e-window-repeat-refused~1`<br>F33 `aou~seooc-e2e-no-authentication-accepted~1` |
