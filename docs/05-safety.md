# 05 · A protected Publish route

This v0.3.0 model targets the sealed W637 up-spec tree
`92fa3d1590e9fcaf66719a35d1197ec89a2db983`. Start with the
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
its offered capability. This profile uses only drop-newest and drop-oldest. See
`safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc`,
`req~ssr-qos-consistent-declarations~1` and `req~ssr-qos-consistent-overflow~1`.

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
  `how-checks-run.adoc`, `req~ssr-strict-init-only~1`. This resolves A10-S01 and S04.
* [Lifecycle proofs](../UPProtocol/Thm/Safety/Startup.lean) show that every pair of
  admitted endpoints on one route agrees on the shared settings. The caller receives
  the whole logical report with sufficient rows. A short sink remains empty, entry fails and
  the diagnostic report retains the findings. Each requested claim records its endpoint
  result, phases, reset domain, fault sets, configuration and evidence. An absent record
  differs from one marked missing, failed or unknown. Package disclosures include supplier
  authority. See `report-claims-and-packages.adoc` in the same directory,
  `req~ssr-strict-report-claims-evidence-state~1`. Counts are logical rows. Fixed Rust
  layout, inline capacity, graph completeness and supplier authority need independent evidence.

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
and checks explicit locality declarations. An empty source needs exact raw membership
before substitution. Explicit none differs from missing. The element derives one numeric
expected ID per wire invocation. ID14/15 and ID16/17 exercise equivalent IPv6 and IPvFuture
names through delivery. The wire compares extent and CRC first, then declared and expected
numbers. A colliding ID offers no authentication. See the W637 files under
`safety/requirements/up-rust/up-l1/wires/e2e/` including `receiving-declarations.adoc`,
`req~ssr-e2e-receiving-contexts-compared~1`, and `expected-data-id-and-setup.adoc`.

Push checks physical size, metadata, raw membership, wall time and protection before queue
admission. A positive TTL is valid at equality. Take rechecks expiry. Pull reports represent
observed bounded queue entries and the element runs admission at acquisition. An absent
payload with no identifier or a different format gives `unprotected` after earlier checks.
Present zero-length protected bytes reach framing and fail as corrupt. The route records
one loss category. E2E wire refusals share the E2E total, with the precise reason on the
step. A failed owner poll consumes no sample. An observable overflow still ends a gap.
See `refusals-and-unprotected.adoc`, `req~ssr-e2e-unprotected-topic~1`, and
`safety/requirements/up-rust/up-l1/route-observation/ttl-checking-and-refusal-causes.adoc`,
`req~ssr-qos-ttl-checked-at-arrival~1` and `req~ssr-qos-ttl-checked-at-take~1`.

The [CRC proof](../UPProtocol/Thm/Safety/Checksum.lean) covers one substituted covered
octet with the original tag. [Publisher and delivery proofs][topic] bind the fault to a
prior encode. A publisher retains its channel and incarnation over serialized attempts.
Contention precedes consumption. Later encode failure consumes the counter. Exhaustion
persists. The caller must thread the unique returned state and supply fresh incarnation
samples. The model does not enforce Rust ownership on arbitrary Lean terms.

## Replay and diagnostics

[Replay](../UPProtocol/Spec/Safety/Replay.lean) and [its proofs][replay] implement the
following W637 cases. A failed inner decode retains the accepted replay transition.

* A10-S05 and S06 use RR6 and RR7 in `up-l1/wires/e2e/incarnations-and-resync.adoc`.
  A declared increasing sender with a newer start is accepted immediately. For a sender
  without that declaration, let k be the configured limit. Start with an empty run or
  one for another incarnation and a different reference. Of k+1 uninterrupted qualifying
  arrivals with increasing counters, the first k are refused without finalizing any
  loss. The last is adopted. A run for the same incarnation needs only the remaining
  record highs. A finite reordered prefix need not adopt.
* A10-S07 and S08 use the sender guidance and OI1. At limit two, 0, 2, 1 retains count
  one and high 2. Counter 3 completes the run. Retirement blocks while retained. After
  A → B → C displaces A, a non-strict route can adopt A again. Without the declaration
  there is no retirement. Strict older-request refusal belongs to RPC.
* A10-S09 follows SS11 in `sending-state-and-counters.adoc`. A failed encode at 5 between
  deliveries 4 and 6 opens one hole. Deliveries through 68 keep it pending. Counter 69
  finalizes it. A reference change also flushes holes. A late fill needs an actual copy.
* A10-S10 follows FG7 in `arrival-history.adoc`. The pending gauge has at most 63 holes.
  From 4 to 68, then a first 30, it goes from 0 to 63 to 62. A request delivers 30.
  Publish counts it late. Cumulative figures distinguish exact maximum from overflow.
  Each adoption publishes a separate contribution. Eviction or contention can force
  unknown for a nonempty prefix. An unknown cumulative contribution remains unknown.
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
retains charges on blocked, failed or forgotten returns. The platform must allocate a
fresh serial and exclusive backing for each installation. Same-backing restart requires
quiescence and advances the serial. Foreign tokens cannot submit, forget or return a cell.
See `safety/requirements/up-rust/up-l1/runtime/setup-refusal-and-restart.adoc`,
`req~ssr-restart-backing-preserved~1`. Inventory completeness, actual snapshot stability,
peer identity, atomic publication, physical completion and scheduling remain assumptions.

Two W637 wording qualifications remain. The proofs mark them with `SPEC-GAP`.

* A10-S02 concerns `servicing-period-and-ttl-admission.adoc` in `route-observation/`,
  `req~ssr-qos-detection-bound-stated~1`. [Timing](../UPProtocol/Thm/Safety/Timing.lean)
  admits zero at the band end. Measuring J only from dispatch can omit one tick before
  nine ticks of work. The sufficient contract includes scheduling from the band end
  through visible publication. Detection then fits D + 2L + r + J. Reading and reaction
  use separate allowances. `installed_reaction` requires an ordered service schedule after
  a genuine reported arrival. Missing J still permits counting. The full-width monitor
  and the separate [generation watchdog](../UPProtocol/Spec/Safety/Watchdog.lean) have
  different assumptions. Neither proves a deployed scheduler meets its contract.
* A10-S03 concerns `runtime/deferred-release-admission.adoc`,
  `req~ssr-nonwaiting-release-service-destroys~1`. W637 acknowledges indefinite stalls.
  Reading “destroy that value later” as unconditional completion fails for a non-returning
  destructor. `no_eventual_return` covers an all-blocked execution. `fair_release` allows
  arbitrary interference before a selected dispatch and requires a matched normal return.

## Verification boundary

The CI workflow runs on pull requests and pushes to `main`. The shared verifier audits
theorem names under the project namespace. The Safety examples additionally check
dependencies by defining module, including generated and private declarations, and reject
empty coverage. The isolated export also checks source width, forbidden constructs and
the complete imported module set. Passing these checks establishes the stated Lean
properties only. Other configurations and deployed Rust behavior need their own evidence.

[topic]: ../UPProtocol/Thm/Safety/ProtectedTopic.lean
[replay]: ../UPProtocol/Thm/Safety/Replay.lean
[ffi]: ../UPProtocol/Thm/Safety/EndToEndFFI.lean
