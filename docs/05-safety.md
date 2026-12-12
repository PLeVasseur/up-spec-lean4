# 05 · Safety on a dedicated serialized Publish route

Start with the [executable walkthrough](../UPProtocol/Examples/Safety.lean).
The final scenario installs one route, rejects an outside writer, refuses a corrupted
frame, accepts the value 7, then returns its storage. The matching
[specification](../UPProtocol/Spec/Safety.lean) and [proofs](../UPProtocol/Thm/Safety.lean)
import only Safety, the shared prelude and Lean facilities.

## What the composition establishes

[Package and receiver](../UPProtocol/Spec/Safety/EndToEndFFI.lean) ·
[Composition proofs](../UPProtocol/Thm/Safety/EndToEndFFI.lean)

`install` compares the actual and approved packages and constructs an empty receiver
indexed by the approved package. One queue position and a separate table of owner
reservations are local choices. The application schema decodes empty inner bytes as
zero and a pair `[1, x]` as the octet `x`. The outer header is still mandatory.

* **Proved** · `freedom_from_interference` covers any finite sequence of modeled offers,
  takes and owner operations, including arbitrary samples from the authorized peer.
  It preserves charge accounting, carries release and admission evidence, separates
  deferred resources and bounds one more scheduled operation. Every retry costs another
  dispatch. An excluded writer can increment refusal statistics while leaving the queue,
  replay state and owner cells intact.
* **Proved conditionally** · `enabled_after_prefix` delivers a first valid queued value
  after excluded writers when a free slot and a scheduled take are available.
  A permitted peer can flood the queue or supply consistently wrong bytes. This model
  gives no sustained availability, authenticity, failover or useful-data guarantee.
* **Trusted** · The integrator supplies complete package records, actual graph and
  image inventories, clock and placement evidence, stable acquisition, writer identity,
  physical return events, dispatch fairness and worst-case costs. The `Boundaries`
  interface represents Basics validation, Transport isolation and the Wires SHA-256
  prefix. ID01 exercises one published hash row. There is no cross-module equivalence
  proof, hardware proof, certification, SDK evidence or measured timing result.

## Following a decision

1. [Policy](../UPProtocol/Spec/Safety/StrictMode.lean) and
   [startup](../UPProtocol/Spec/Safety/Startup.lean) implement a four-state policy.
   Off skips strict checks. Report records findings. Enforce and Locked also block
   forbidden or denied findings. Ordinary failures always apply. Only normalized
   endpoint keys enter runtime. Qualification records identify parts or packages and
   revisions. Unknown facts cannot exclude known failures. Reports retain all reached
   records and the first blocking cause per route. A short caller sink fails entry.
   The logical report models row capacity, with fixed-size representation left to the
   implementation. See [policy proofs](../UPProtocol/Thm/Safety/StrictMode.lean) and
   [lifecycle proofs](../UPProtocol/Thm/Safety/Startup.lean).
2. [Timing](../UPProtocol/Spec/Safety/Timing.lean) uses integral ticks and a positive
   nanosecond scale. Admission requires D ≥ 1,024 ns, D ≥ L and 0 < 512r ≤ D + L.
   Push requires L = 0. Pull requires arrival reports. For recorded gap g and T = D + L,
   g ≤ T gives zero misses, T < g ≤ T + r allows zero or one and **g > T + r**
   credits exactly once, subject to saturation. With ordered consecutive selected
   reports and latency within contract, **true gap > D + 2L + r** suffices.
   Aggregated reports cannot recover individual omitted arrival times.
3. [Silence proofs](../UPProtocol/Thm/Safety/Timing.lean) start at runtime entry or
   a recorded arrival. A competitor can credit the gap before the winning check.
   J covers scheduling from the end of the band through visible publication on
   every winning path. `installed_reaction` requires a silent interval, a selected
   winner and the service contract. Later read and reaction have separate allowances.
   Positive J and period plus jitter ≤ D are sufficient local restrictions. Missing
   J leaves counting active. The [narrowed watchdog](../UPProtocol/Spec/Safety/Watchdog.lean)
   has [separate proofs](../UPProtocol/Thm/Safety/Watchdog.lean) for per-entry reuse
   and restart before resume. One-word tick monitoring is outside this full-width slice.
4. [Ingress](../UPProtocol/Spec/Safety/ProtectedTopic.lean) checks physical extent,
   metadata and raw empty-authority membership before TTL and encoding. The received
   bytes contain a 24-octet prefix, eight CRC octets and the inner value.
   [Checksum](../UPProtocol/Spec/Safety/Checksum.lean) and its
   [injectivity proof](../UPProtocol/Thm/Safety/Checksum.lean) cover a single
   substituted octet at any covered position with unchanged tag.
   [Delivery proofs](../UPProtocol/Thm/Safety/ProtectedTopic.lean) tie that fault
   to an earlier encoding. A failed inner decode keeps the accepted replay update.
   [Replay](../UPProtocol/Spec/Safety/Replay.lean) and [its proofs](../UPProtocol/Thm/Safety/Replay.lean)
   distinguish holes, repeats, retirement and resynchronization. High-water monotonicity
   requires retained reference. A sender stops at exhaustion until a new instance.
5. [Isolation](../UPProtocol/Spec/Safety/Isolation.lean) checks dependency closures,
   per-slot reservations and named waits. [Isolation proofs](../UPProtocol/Thm/Safety/Isolation.lean)
   require protected copying for unknown or lower writers. The profile uses two deferred
   services. [Cleanup](../UPProtocol/Spec/Safety/PendingCleanup.lean) and
   [its proofs](../UPProtocol/Thm/Safety/PendingCleanup.lean) keep a submitted,
   blocked, failed or forgotten cell charged. A matched normal return updates both
   reporting layers once. Only the decoded owner pool is attached to the queue model.
   Binding-owned cells are exercised through the shared pool semantics. Queue entries
   are private immutable copies. Their underlying physical acquisition is trusted.

## Frozen source map

Paths and literal `oft-sid` values refer to up-spec tree
`c3ac9583e4410d10fb414bd87de44a0c53325c8e`. A proof covers the stated abstraction.
A check is executable. Trusted facts require deployment evidence.

| Scope | up-spec file | Anchor |
| --- | --- | --- |
| Trusted package identity | `safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc` | `req~ssr-element-configurations~1` |
| Checked graph | `safety/elements/up-rust/strict-mode/declared-graph-findings.adoc` | `req~ssr-strict-declared-graph-finding-unadmitted~1` |
| Proved report production | `safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc` | `req~ssr-strict-report~1` |
| Proved fresh retry | `safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc` | `req~ssr-mode-fresh-checks-again~1` |
| Proved ordinary refusal | `safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc` | `req~ssr-qos-invalid-below-arrival-latency~1` |
| Proved gap latch | `safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc` | `req~ssr-qos-gap-counted-once~1` |
| Proved restart exclusion | `safety/elements/up-rust/assumptions-of-use/timing-watchdogs-and-monitors.adoc` | `aou~seooc-watchdog-reaction~1` |
| Checked protected acquisition | `safety/requirements/up-rust/up-l1/integrity/copy-route-acquisition.adoc` | `req~ssr-integrity-copy-acquire-own-storage~1` |
| Proved return accounting | `safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc` | `req~ssr-charge-restored-on-completion~1` |
| Proved decode ordering | `up-l1/wires/e2e/frame-checks-and-refusals.adoc` | `req~wire-e2e-decode-failure-advances~1` |
| Proved retained-window rule | `up-l1/wires/e2e/replay-window.adoc` | `req~wire-e2e-window-judges-frame~1` |
| Outside scope, authentication | `safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc` | `aou~seooc-e2e-no-authentication-accepted~1` |

## Counterexamples to specification wording

Search for `SPEC-GAP [A05-S` in Safety. These are wording or test-oracle issues.
The independent assumptions and residuals above are separate. The frozen text is unchanged.

| ID and frozen location | Counterexample and conditional result |
| --- | --- |
| S01 · `safety/elements/up-rust/strict-mode/severities-and-refusals.adoc` 429–441 | Real denials name declared routes. Inject non-route denials at the dispatcher. |
| S02 · `safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc` 437–452 | One tick to dispatch plus nine to publish needs ten. Include both in J. |
| S03 · `safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc` 78–84 | Indefinite blocking retains charge. Normal return after dispatch restores it. |
| S04 · `safety/elements/up-rust/strict-mode/how-checks-run.adoc` 51–64 | Unconditional checks conflict with Off. Apply the placement rule to active policy. |
| S05 · `up-l1/wires/e2e/incarnations-and-resync.adoc` 764–766 | Losing 1 from 0,1,2 prevents default adoption. Three eligible increasing arrivals give two refusals and adoption. |
| S06 · Same file 869–874 | 1,0,2 leaves one increase. A further record high 3 completes the run. |
| S07 · `safety/elements/up-rust/assumptions-of-use/e2e-senders-and-declarations.adoc` 539 | 0,2,1,3 adopts at 3. A non-increase preserves the run. |
| S08 · `safety/requirements/up-rust/up-l1/wires/e2e/native-protection-and-sets.adoc` 823–829 | A third epoch displaces the retired value. Blocking holds while the register still matches. |
| S09 · `safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc` 637–643 | Skipping 5 opens a pending hole. A late copy fills it. Eviction at 69 or reference replacement finalizes an unfilled hole. An unobserved tail can stay invisible. |
