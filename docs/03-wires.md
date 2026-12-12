# 03 · From a physical frame to a delivered value

Use [the executable model](../UPProtocol/Spec/Wires.lean) to evaluate frames,
[the proofs](../UPProtocol/Thm/Wires.lean) to check invariants and
[the scenarios](../UPProtocol/Examples/Wires.lean) to replay the examples.
Run `./scripts/verify.sh` with Lean 4.36.0. The source baseline is the frozen
up-spec tree `c3ac9583e4410d10fb414bd87de44a0c53325c8e`. Requirement identifiers
below are exact `oft-sid` values. Paths in the table start at `up-l1/wires/`.

## Follow a request

1. Fix one receiver plan per method. Supply the actual structured source after
   envelope, peer and metadata admission. If either participating authority is
   empty, compare the five raw source fields before TTL, encoding, locality or
   expected-ID work. A failure debits the route once and transfers the owner.
   A deferred return keeps the credit charged until completion.
2. For a protected serialized request use `Serialized.receiveValue`. For native
   use `Native.assess`. The header is 32 bytes for topics and 48 for RPC.
   The CRC covers the header before its last eight bytes and the composition's
   data. Corruption precedes an undeclared number, then numerical mismatch.
   CRC and a matching 32-bit SHA-256 prefix do not authenticate the sender.
3. Keep the returned table on **every** outcome. The first lock winner establishes
   floor F and high H. With counters 4 and 6 accepted, 5 is pending. A late request
   at 5 closes that hole even if its inner decode fails. A second copy is a repeat.
   A late topic marks the hole and refuses delivery. See `SerializedCases` for the
   request trace and `Replay.byte_replay` for the verified single-epoch history.
4. For responses use `Serialized.receiveReply` or `Native.receiveReply`. A claim
   binds the check to a call generation and its method. Echo, outer status and
   protected tuple have distinct checks. An accepted advisory keeps the call
   open and wins over later ordinary refusals at TTL. There is no client replay slot.

## Where to inspect a claim

| Model and proof | Proved scope | Source |
| --- | --- | --- |
| [Profile](../UPProtocol/Spec/Wires/Profile.lean) · [proofs](../UPProtocol/Thm/Wires/Profile.lean) | One changed serialized data byte with stored CRC unchanged is refused. Reservations advance once. | `e2e-profile-v1/common-header-and-crc.adoc` · `req~wire-e2e-common-serialized-coverage~1` |
| [Identity](../UPProtocol/Spec/Wires/Identity.lean) · [proofs](../UPProtocol/Thm/Wires/Identity.lean) | Raw membership precedes derivation. Enabled numbers are distinct. | `e2e-profile-v1/sender-membership.adoc` · `req~wire-e2e-data-id-membership-exact~1` |
| [Window](../UPProtocol/Spec/Wires/Window.lean) · [proofs](../UPProtocol/Thm/Wires/Window.lean) | Each marked counter stays excluded during its reference epoch. | `e2e/replay-window.adoc` · `req~wire-e2e-window-repeat-refused~1` |
| [Epoch](../UPProtocol/Spec/Wires/Epoch.lean) · [proofs](../UPProtocol/Thm/Wires/Epoch.lean) | Bounds, sentinels, candidate count and history survive transitions under a fixed eligible policy. | `e2e/incarnations-and-resync.adoc` · `req~wire-e2e-run-extended~1` |
| [Slots](../UPProtocol/Spec/Wires/Slots.lean) · [proofs](../UPProtocol/Thm/Wires/Slots.lean) | Keyed linearization, contention and verified histories. Each posted loss is an eviction or a skipped counter already outside the mask. | `e2e/replay-window.adoc` · `req~wire-e2e-window-lost-counted~1` |
| [RPC](../UPProtocol/Spec/Wires/Rpc.lean) · [proofs](../UPProtocol/Thm/Wires/Rpc.lean) | Call release and advisory precedence. The separate Rust finality proof uses the initial incarnation and retired high water. | `e2e-profile-v1/refusals-and-responses.adoc` · `req~wire-e2e-data-id-undeclared-source-timeout-names-advisory-refusal~1` |
| [Native](../UPProtocol/Spec/Wires/Native.lean) · [proofs](../UPProtocol/Thm/Wires/Native.lean) | Released CRC offsets equal readable offsets. Geometry selects preflight before row verification. | `e2e-profile-v1/native-profile-v1.adoc` · `req~wire-e2e-native-span-exact~1` |
| [Lease](../UPProtocol/Spec/Wires/Lease.lean) · [proofs](../UPProtocol/Thm/Wires/Lease.lean) | Typed reads use live storage of the selected generation. Sending consumes a grant. | `native/frame-return-and-examples.adoc` · `req~wire-native-view-lifetime~1` |
| [Serialized](../UPProtocol/Spec/Wires/Serialized.lean) · [proofs](../UPProtocol/Thm/Wires/Serialized.lean) | Counted strings consume all bytes. Replay commit survives inner refusal. | `e2e/frame-checks-and-refusals.adoc` · `req~wire-e2e-decode-failure-advances~1` |
| [XCDR2](../UPProtocol/Spec/Wires/Xcdr.lean) · [proofs](../UPProtocol/Thm/Wires/Xcdr.lean) | Field ceiling, bounded scans, shared extraction, defaults, bit recovery and row-major index offsets. | `xcdrv2/types-and-encoding-headers.adoc` · `req~wire-xcdr2-non-profile-refused~1` and `xcdrv2/type-evolution.adoc` · `req~wire-xcdr2-more-fields-no-value~1` |

## Read the boundary cases

* **Modeled.** The header prefix used for SHA-256 belongs only to the derivation
  tuple. `Identity` validates ASCII hosts, IPv6 and IPvFuture, and distinguishes
  missing locality from explicit none. The model recomputes the plan on binding.
  Sender coherence is stricter than the mathematical receive derivation domain.
  See `e2e-profile-v1/data-id-derivation.adoc`, `req~wire-e2e-data-id-profile-v1~1`.
* **Modeled.** The example deployment fixes counted and raw version-1 encodings
  at private IDs F001 and F002. F003 is an example protected composition.
  Error and control detail grammars are independent. The 8192-byte native cap
  applies only to protected native. Native admits agreed private identifiers
  and plain contract-defined zero. The sample ABI uses fixed scalar arrays,
  recursive aggregates and equal-coverage unions with a first-arm read projection.
* **Proved.** In native replies, P=E alone selects Value and P=H alone selects
  header only. When E=H, only result and status both zero select Value. After
  preflight the closed table distinguishes six protected shapes. Plain native
  supplies a seventh label. `Native.borrow` checks a designated acceptance
  event and the direct or private-copy conditions. Use the current lease for
  each read and thread the release result into any subsequent operation.
* **Sampled.** The scenarios check all 8 PC CRC records, 5 CS arithmetic records,
  27 WV shapes and coverage streams, 26 NV corrupt causes and 3 named SB setup
  refusals from `e2e-profile-v1-frame-vectors.json`. CS01 exercises common
  arithmetic. The 38 ID records check preimages, full SHA-256 and numerical
  results. All 30 RJ inputs fail under `e2e-profile-v1-data-id-vectors.json`.
  These checks exercise Lean with supplied layouts and call observations.
* **External.** Physical ABI discovery, truthful peer and clock observations,
  cryptographic validation beyond the supplied tests, synchronization, real
  allocation, heap discipline, race freedom and target cost require independent
  evidence. The pure state transitions model serialization and credit changes.
  A caller must retain current state and discard stale snapshots. Logical counters
  and saturating diagnostic updates do not establish hardware atomicity.

The Rust specialization uses `safety/requirements/up-rust/up-l1/wires/e2e/`.
See `sending-state-and-counters.adoc` (`req~ssr-e2e-counter-per-encode~1`),
`receiving-slots-and-refusals.adoc` (`req~ssr-e2e-contended-refused~1`) and
`server-refusal-answers.adoc` (`req~ssr-e2e-final-advisory-class~1`).
The finality argument covers histories linked by the proved epoch transition rules.

## Source observations and conditional guarantees

The following witnesses preserve the frozen wording and the operative algorithms.
In the table, IR denotes `e2e/incarnations-and-resync.adoc`, FC denotes
`e2e/frame-checks-and-refusals.adoc`, and NP denotes
`e2e-profile-v1/native-profile-v1.adoc`.

| Audit and source line | Witness | Guarantee with its premise |
| --- | --- | --- |
| S01 · IR 766 | `restart_cost_counterexample` counts one stale after loss and three with duplication. | `wire_restart_cost` counts N stale for N+1 eligible increasing arrivals. |
| S02 · IR 872–874 | `adjacent_swap_counterexample` rejects all of 1,0,2 at N=2. | `recovery` needs enough representable higher counters without interference. The finite test cannot decide infinite liveness. |
| S03 · NP 81 | `geometry_counterexample` admits both layouts, with 56/45 physical/covered bytes in prose and 128/49 in WV25/26. | `coverage_length` counts the supplied in-bounds spans. Both vectors retain CRC AA31BEC9A2AEDFE4. |
| S04 · IR 284–286 | `retired_counterexample` gives strict byte 6 and ordinary byte 1. | `retirement_blocks` excludes both from run growth. |
| S05 · FC 159–161 | `initial_race` leaves the earlier attempt contended. | `first_winner` requires successful acquisition. |
| S06 · FC 263–266 | `padding_counterexample` changes one byte in the alignment gap. Both frames pass integrity. | `covered_changed` requires a single changed field octet with other slices fixed. |
| S07 · IR 16–26 | `repeated_pair_counterexample` remains below floor. | `wire_restart_cost` requires a distinct eligible candidate. |
| S08 · Rust sending-state-and-counters.adoc 298 | `retry_loss_counterexample` leaves 5 pending at H=6 and evicts it at H=69. | `evicted_exact` and `flush_pending` count only unresolved eligible holes. |
| S09 · `xcdrv2/decoding-and-validation.adoc` 283–295 | `allocation_counterexample` distinguishes byte acceptance and a failed declared resource. | `allocation_available` publishes when resources are available. |
| S10 · IR 109–113 | `upward_join_counterexample` puts 99 below a new floor of 100. | `fill_hole` requires an unseen in-floor request. |

A non-strict reference can be displaced and later readopted. The proved
`readoption_counterexample` documents this residual. No SDK, conformance,
release or safety credit follows from the model.
