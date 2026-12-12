# Transport paths, ownership and response correlation

Import `UPProtocol.Transport` for the complete model. It uses only the shared prelude
and Lean 4.36.0. The source baseline is `c3ac9583e4410d10fb414bd87de44a0c53325c8e`.
Run `lake build` from the project root. The in-file `#guard` checks include success,
boundary, and fault traces. A failed guard fails compilation.

## Reading the model

**Payload paths.** `classic` checks validation, an earlier contractual refusal and
the intrinsic mapping domain, in that order. The immutable message records opaque
attribute values and separates absence from a present empty payload, following
`up-core-api/uprotocol/v1/umessage.proto` and `uattributes.proto`.
`prepare` takes named capability and backing failures from the binding. Storage
and wire choices are independent. `compatible` characterizes all successful adapter
transfers. An application-selected adapter must preserve identity, ownership,
lifetime, allocation and error reporting. If several checks fail, `cross` picks
the first true reason. The text permits any true reason. The model represents
a detached value without references and treats the adapter's capability claims
as inputs. It does not verify an allocator or a codec.

**Owned.** Follow the caller state through `attempt`, `send` and `caller`. A successful
transfer consumes that state. A failure returns the unchanged original even when
another private copy was already exposed. The receiver allocator supplies fresh
keys. `release` removes exactly one key. At the library, route lookup precedes
method support. A direct unsupported pull or attach can return `Unimplemented`
before lookup. An actual pull fault precedes both FIFO delivery and empty.
`control` describes completed sink operations. Scheduling of callbacks is external.

**Zero-Copy.** A pool index names one physical slot. The ordinary trace runs
`free → reserved → inFlight → leased → retired → free`. A private writer reserves
a fan-out before publication. Every receiver has its own ticket in the shared
slot. A drop removes read access, and deferred cleanup keeps its ticket pending.
The final return permits reclamation. A zero-reader publication can retire
immediately. The two initialization inputs stand for the library and binding
extent records. An internal `none` means the proposed step is illegal. A legal
failed send still consumes the writer. `neverReadableAgain` quantifies over
arbitrary successful histories, including later generations of the same slot.

Teardown first closes admission and resolves outstanding callbacks as required.
`boundedTeardown` then visits each slot once and cancels only unhanded deliveries.
`boundedReclamation` constructs a schedule of at most `2 × ticket count + 1`
events per published slot **if** clients release and the binding services returns.
These are event bounds. A forgotten lease remains charged indefinitely.

**Bindings.** The SOME/IP translator is separate from the two middleware profiles.

- `SomeIp` checks direct service-side identifiers and validates exception tables
  against the deployed direct uses. IN5 runs after framing and control-unit checks.
  Only wrong version and unknown method generate immediate replies. A body
  rejected at step 7 yields silence. A version failure earlier in the list wins.
  `uuidInjective` covers all caches reachable by checked insertions and removals.
  `forward` claims at the exact deadline, reconstructs the original request ID and
  swaps the addresses. Late or unmatched answers select a diagnostic without
  delivering a response. `reverseClaim` preserves the original wire IDs. Timeouts,
  stack handover and the completion of an offer are separate operations.
- `LoLa` encodes little-endian version 02. `roundTrip` proves all five numeric fields
  survive within their widths. `checkEnvelope` parses 24 bytes and uses the actual
  sample length for both bounds. The URI parser supplies hint readability. A hint
  never substitutes for metadata. `everyMapping` checks sender and receiver bases.
- `Iceoryx2` checks placement relative to the byte region, outside its 40-byte
  header. The selected safety realization adds a separate receive-side H debit.
  Only after reservation and the endpoint pin may a pop remove a sample. Empty
  rolls back both charges. Drop publishes READY, the cell's own worker claims it,
  then successful completion frees producer authority, disarms the lease, decrements
  n and publishes DONE. The last step repays H. A pre-commit fault retains custody.
  Events denote atomic boundaries. Producer arbitration, platform memory ordering
  and scheduler fairness are implementation assumptions.

## Findings and limits

The high-impact discrepancy is **L02-GAP-05**. The iceoryx2 empty-pop example
places RESERVED before H. The checked trace follows the normative H-first rule.
**L02-GAP-01** covers direct activation or detach with an unknown handle on a
pull-only binding. The model uses `Unimplemented` when this operation exists.
**L02-GAP-07** makes the neutral LoLa receive checklist a positive gate, following
the explicit safety refusals.

Four recorded proof boundaries distinguish model choices from specification defects.
**L02-GAP-02** separates delivery tickets and receiver H. **L02-GAP-03** assumes
non-wrapping generations. **L02-GAP-04** separates bounded local work and client
progress. **L02-GAP-06** preserves the documented cycle-reuse exception. The
machine-checked `cycleCounterexample` shows the same bytes failing to match an
expired record and claiming a newer one. An all-time UUID injection is impossible
under that policy.

## Source map

Each row groups the definitions and proofs for one rule family. The source keys
expand to exact snapshot paths below. The listed `oft-sid` values are anchor
rules. Each Lean module header enumerates its additional supporting items.
Private fixture names identify concrete test data.


| Key | Frozen specification file |
|---|---|
| S1 | `up-l1/payload-paths/classic-coexistence-and-crossings.adoc` |
| S2 | `up-l1/payload-paths/shared-sets.adoc` |
| S3 | `up-l1/utransport.adoc` |
| S4 | `up-l1/utransport-zerocopy/overview-slots-and-send.adoc` |
| S5 | `up-l1/utransport-owned/overview-and-send.adoc` |
| S6 | `up-l1/bindings/common.adoc` |
| S7 | `up-l1/payload-paths/crossing-refusals-and-route-forms.adoc` |
| S8 | `up-l1/utransport-owned/receive-and-teardown.adoc` |
| S9 | `up-l1/utransport-owned/wire-formats-and-library-duties.adoc` |
| S10 | `up-l1/utransport-zerocopy/wire-formats-and-library-duties.adoc` |
| S11 | `up-l1/utransport-zerocopy/receive-and-teardown.adoc` |
| S12 | `up-l1/bindings/zerocopy.adoc` |
| S13 | `up-l1/bindings/someip/stock-profile-and-identifiers.adoc` |
| S14 | `up-l1/bindings/someip/message-type-and-status.adoc` |
| S15 | `up-l1/bindings/someip/inbound-admission.adoc` |
| S16 | `up-l1/bindings/someip/uuids.adoc` |
| S17 | `up-l1/bindings/someip/entry-lifecycle-rules.adoc` |
| S18 | `up-l1/bindings/someip/reverse-entry-lifecycle.adoc` |
| S19 | `up-l1/bindings/someip/forward-entry-lifecycle.adoc` |
| S20 | `up-l1/bindings/someip/caller-results-and-notifications.adoc` |
| S21 | `up-l1/bindings/lola/profile-and-sample-envelope.adoc` |
| S22 | `up-l1/bindings/lola/closed-set-memberships.adoc` |
| S23 | `up-l1/bindings/lola/routing-hints-and-general-rules.adoc` |
| S24 | `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc` |
| S25 | `up-l1/bindings/iceoryx2.adoc` |
| S26 | `safety/requirements/up-rust/up-l1/bindings/iceoryx2/independent-return-cells.adoc` |
| S27 | `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc` |
| S28 | `safety/requirements/up-rust/up-l1/bindings/iceoryx2/pre-pop-and-drop-publication.adoc` |
| S29 | `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc` |

### [PayloadPaths](../UPProtocol/Transport/PayloadPaths.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Message` | S1 `req~sdk-owned-frame-adapter~1`<br>S2 `def~sdk-adapter-truncation-guard-set~1` |
| `classic`, `validationFirst`, `noCoercion`, `sample` | S3 `dsn~utransport-send-refusal-order~1`<br>S3 `dsn~utransport-send-refusal-order-out-of-range~1`<br>S1 `req~sdk-owned-frame-classic-apis~1` |
| `Storage`, `Wire`, `Route`, `Path`, `prepare`, `exactPreparation`, `route` | S4 `req~utransport-zerocopy-prepare-no-substitute~1`<br>S5 `req~utransport-owned-prepare-no-substitute~1`<br>S6 `req~binding-lending-producer-extent-no-weaker-path-substitute~1` |
| `Direction`, `Crossing`, `Refusal`, `reasons` | S1 `req~sdk-owned-frame-classic-no-stand-in~1`<br>S7 `req~sdk-owned-frame-adapter-native-refused~1`<br>S7 `req~sdk-owned-frame-adapter-native-from-refused~1`<br>S2 `def~sdk-pluggable-wire-adapter-full-set~1` |
| `Receipt`, `giver`, `destination`, `cross`, `noDegradation`, `exactTransfer` | S7 `req~sdk-owned-frame-adapter-refused-stays~1`<br>S7 `req~sdk-owned-frame-adapter-no-weaker-form~1`<br>S1 `req~sdk-owned-frame-adapter-no-route-form-change~1` |
| `compatible`, `nativeRefused`, `adapter` | S7 `req~sdk-owned-frame-adapter-native-refused~1`<br>S7 `req~sdk-owned-frame-adapter-native-from-refused~1`<br>S7 `req~sdk-owned-frame-adapter-properties-refused~1`<br>S7 `req~sdk-owned-frame-adapter-frame-to-classic-copy-stated~1` |

### [Owned](../UPProtocol/Transport/Owned.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Buffer`, `Fault`, `Copy`, `transfer`, `take`, `receivePrivate`, `copyCounts` | S5 `req~utransport-owned-send-one-copy~1`<br>S8 `req~utransport-owned-receive-one-copy~1`<br>S5 `req~utransport-owned-send-no-access-after~1` |
| `Result`, `Attempt`, `send`, `returnedIntact`, `caller`, `attempt`, `moveOnce`, `frame`, `lost` | S5 `req~utransport-owned-send-handed-over~1`<br>S9 `req~sdk-handoff-send-failure-frame-kept~1`<br>S9 `req~sdk-handoff-send-failure-frame-unchanged~1` |
| `Arena`, `release`, `noDoubleDrop`, `releaseIsolated`, `pair` | S8 `req~utransport-owned-release-storage-available~1`<br>S8 `req~utransport-owned-release-at-most-once~1`<br>S8 `req~utransport-owned-release-nothing-else~1` |
| `Boundary`, `Mode`, `Service`, `precheck`, `Pull`, `receive`, `faultFirst`, `oldestFirst`, `queue` | S8 `req~utransport-owned-pull-least-recent~1`<br>S8 `req~utransport-owned-pull-fault-error~1`<br>S9 `req~sdk-owned-frame-unknown-route-pull~1`<br>S9 `req~sdk-owned-frame-pull-unimplemented~1` |
| `Command`, `control`, `lookupFirst`, `controlAtomic`, `sink` | S8 `req~utransport-owned-push-second-sink-refused~1`<br>S9 `req~sdk-owned-frame-unknown-route-activate~1`<br>S9 `req~sdk-owned-frame-activate-pull-route~1`<br>S9 `req~sdk-owned-frame-attach-second-sink~1` |

### [ZeroCopy](../UPProtocol/Transport/ZeroCopy.lean)

| Lean declarations | Source and requirement |
|---|---|
| `grantCode`, `oversized`, `recordLength`, `lengthAtomic` | S10 `req~sdk-lending-loan-too-large~1`<br>S10 `req~sdk-lending-unknown-route-loan~1`<br>S4 `req~utransport-zerocopy-loan-set-length-over-capacity-refused~1`<br>S4 `req~utransport-zerocopy-loan-set-length-refusal-no-change~1` |
| `Phase`, `Ticket`, `State`, `phase`, `Slot`, `Action`, `change`, `update` | S4 `req~utransport-zerocopy-send-published~1`<br>S11 `req~utransport-zerocopy-receive-read-only~1`<br>S12 `def~p1-deferred-return~1` |
| `Event`, `advance`, `step`, `staleRejected`, `creditBeforePublish`, `sendClosed`, `closedConsumed` | S4 `req~utransport-zerocopy-send-failure-slot-back~1`<br>S11 `req~utransport-zerocopy-teardown-held-loan-send-not-found~1`<br>S6 `req~binding-lending-initialized-extent~1`<br>S6 `req~binding-lending-handoff-waits-binding-fact~1` |
| `readable`, `otherReader`, `noDoubleLease`, `noUseAfterRelease`, `staysReleased`, `pinned`, `noDoubleFree` | S12 `req~binding-lending-frame-drop-returns~1`<br>S12 `req~binding-lending-frame-drop-returns-once~1`<br>S12 `req~binding-lending-frame-drop-return-channel~1` |
| `count`, `poolStep`, `partition`, `conserved` | S4 `req~utransport-zerocopy-loan-from-route-storage~1`<br>S12 `req~binding-lending-lent-storage~1`<br>S12 `req~binding-lending-loan-apart-from-frames~1` |
| `closeSlot`, `heldSurvives`, `sweep`, `boundedTeardown`, `closeIdempotent` | S11 `req~utransport-zerocopy-teardown-queued-returned~1`<br>S11 `req~utransport-zerocopy-teardown-held-frames-valid~1`<br>S11 `req~utransport-zerocopy-teardown-held-loans-valid~1`<br>S11 `req~utransport-zerocopy-teardown-repeat-noop~1` |
| `run`, `initial`, `publishTwo`, `readers`, `releaseOne`, `retired` | S4 `req~utransport-zerocopy-send-no-receivers-published~1`<br>S12 `req~binding-lending-send-consumes~1`<br>S12 `req~binding-lending-frame-drop-return-channel~1` |
| `drain`, `drainBound`, `updateAtCursor`, `drainFrom`, `boundedReclamation` | S11 `req~utransport-zerocopy-teardown-queued-returned~1`<br>S12 `def~p1-deferred-return~1`<br>S12 `req~binding-lending-frame-drop-return-channel~1` |
| `planReaders`, `partialCapacity`, `Send`, `submit`, `consumedOnce`, `exposurePins` | S4 `req~utransport-zerocopy-send-multi-receiver-overflow~1`<br>S4 `req~utransport-zerocopy-send-no-receivers-published~1`<br>S10 `req~sdk-lending-send-failure-loan-ended~1`<br>S12 `req~binding-lending-send-ends-once~1` |
| `spent`, `monotoneGeneration`, `spentStep`, `History`, `neverReadableAgain`, `recycleWitness` | S11 `req~utransport-zerocopy-receive-read-only~1`<br>S12 `req~binding-lending-frame-drop-returns~1`<br>S12 `req~binding-lending-frame-drop-returns-once~1` |

### [SomeIp](../UPProtocol/Transport/SomeIp.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Field`, `eligible`, `methodNotEvent`, `validTable`, `directImage`, `Address`, `MessageId`, `direct`, `directSymmetry`, `client`, `server` | S13 `dsn~up-transport-someip-identifiers~1`<br>S13 `dsn~up-transport-someip-id-table-duplicate-refused~1`<br>S13 `dsn~up-transport-someip-id-table-direct-collision-refused~1`<br>S14 `dsn~up-transport-someip-sink-source-mapping~1` |
| `Request`, `Cause`, `Decision`, `early`, `judgeRequest`, `badBodySilent`, `generatedCodes`, `request` | S15 `dsn~up-transport-someip-request-list~1`<br>S15 `dsn~up-transport-someip-request-step7-order~1`<br>S15 `dsn~up-transport-someip-request-step7-body-not-admitted-no-reply~1` |
| `UUID`, `Key`, `nextSession`, `nonzeroSession`, `Boundary`, `reusable`, `boundExcludes`, `Cache`, `keyFor`, `uuidFor`, `reversible`, `insert`, `insertReversible`, `liveInjective`, `key`, `aId`, `bId` | S16 `dsn~up-transport-someip-request-correlation~1`<br>S16 `dsn~up-transport-someip-session-candidate-order~1`<br>S16 `dsn~up-transport-someip-live-uniqueness~1`<br>S16 `dsn~up-transport-someip-reuse-boundary-bound-d~1` |
| `Reachable`, `keyRecorded`, `reachableUnique`, `uuidInjective`, `twoLive` | S16 `dsn~up-transport-someip-candidate-no-second-request~1`<br>S16 `dsn~up-transport-someip-live-uniqueness~1`<br>S16 `dsn~up-transport-someip-exclusion-after-release~1` |

### [Bindings](../UPProtocol/Transport/Bindings.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Status`, `Entry`, `matchable` | S17 `dsn~up-transport-someip-active-in-handover-matchable~1`<br>S17 `dsn~up-transport-someip-claimed-or-released-not-matchable~1`<br>S17 `dsn~up-transport-someip-forward-entry-deadline-ttl~1`<br>S18 `dsn~up-transport-someip-reverse-entry-key~1` |
| `Answer`, `Response`, `Diagnostic`, `Outcome`, `forward`, `lateDrop`, `firstClaim`, `wrongKey`, `ignoreUnchanged` | S19 `dsn~up-transport-someip-fw5-entry-claimed~1`<br>S19 `dsn~up-transport-someip-fw5-response-reqid~1`<br>S19 `dsn~up-transport-someip-fw12-answer-ignored~1`<br>S19 `dsn~up-transport-someip-fw12-counted~1` |
| `Checks`, `reverseClaim`, `reverseLate`, `reverseCopies` | S20 `dsn~up-transport-someip-result-row3-not-found~1`<br>S18 `dsn~up-transport-someip-rv5-entry-claimed~1`<br>S14 `dsn~up-transport-someip-response-copy-request-id~1` |
| `call`, `answer`, `response`, `checks`, `cycleCounterexample` | S16 `dsn~up-transport-someip-cycle-residual~1`<br>S19 `dsn~up-transport-someip-fw5-entry-claimed~1` |

### [LoLa](../UPProtocol/Transport/LoLa.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Fields`, `half`, `word`, `layout`, `headerWidth`, `widths`, `readHalf`, `decode`, `halfExact`, `wordExact`, `roundTrip` | S21 `dsn~up-transport-lola-envelope-layout~1`<br>S21 `dsn~up-transport-lola-header-field-lsb-first~1`<br>S21 `dsn~up-transport-lola-envelope-version~1`<br>S22 `def~s2-n-lola-envelope-companion-items~1` |
| `encode`, `hintsRequired` | S23 `dsn~up-transport-lola-source-hint-written~1`<br>S23 `dsn~up-transport-lola-sink-hint-written~1`<br>S23 `dsn~up-transport-lola-sink-hint-empty-only~1`<br>S21 `dsn~up-transport-lola-bytes-without-encoding~1` |
| `Limits`, `fits`, `noOverlap`, `everyMapping`, `exampleHeader`, `maps` | S21 `dsn~up-transport-lola-payload-aligned~1`<br>S23 `dsn~up-transport-lola-hint-use~1`<br>S24 `req~ssr-binding-lola-check-payload-overlap~1`<br>S24 `req~ssr-binding-lola-check-limits~1` |
| `checkEnvelope`, `sampleBound`, `sampleBytes` | S23 `dsn~up-transport-lola-hint-use~1`<br>S24 `req~ssr-binding-lola-check-extents~1`<br>S24 `req~ssr-binding-lola-refused-no-reach~1` |

### [Iceoryx2](../UPProtocol/Transport/Iceoryx2.lean)

| Lean declarations | Source and requirement |
|---|---|
| `Layout`, `fits`, `bounded` | S25 `dsn~up-transport-iceoryx2-payload-aligned~1`<br>S25 `dsn~up-transport-iceoryx2-payload-gap-short~1`<br>S25 `dsn~up-transport-iceoryx2-header-version~1`<br>S25 `dsn~up-transport-iceoryx2-frame-presence~1` |
| `Endpoint`, `Owner`, `Cell`, `charged`, `pin` | S26 `req~ssr-binding-iceoryx2-cell-holds-phase~1`<br>S26 `req~ssr-binding-iceoryx2-cell-lease-pins-incarnation~1`<br>S27 `req~ssr-binding-iceoryx2-charged-phases-retain-h~1` |
| `Event`, `step`, `hBeforeReserved`, `prePop`, `emptyRollback`, `dropKeepsCharges`, `noFalseCompletion` | S28 `req~ssr-binding-iceoryx2-prepop-h-credit~1`<br>S27 `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`<br>S28 `req~ssr-binding-iceoryx2-drop-publishes-ready~1`<br>S28 `req~ssr-binding-iceoryx2-rc-acquire-claim~1` |
| `singleRepayment` | S29 `req~ssr-binding-iceoryx2-four-distinct-milestones~1`<br>S27 `req~ssr-binding-iceoryx2-done-ends-h-once~1`<br>S27 `req~ssr-binding-iceoryx2-reclaim-no-second-h-credit~1` |
| `Bank`, `claim`, `independent`, `noSteal`, `used`, `withinBudget` | S26 `req~ssr-binding-iceoryx2-owner-cells-reserved~1`<br>S26 `req~ssr-binding-iceoryx2-cell-return-context-bound~1`<br>S28 `req~ssr-binding-iceoryx2-other-workers-no-body-read~1` |
| `run`, `beforePop`, `dropped`, `done`, `bank` | S28 `req~ssr-binding-iceoryx2-emptypop-rollback-n~1`<br>S28 `req~ssr-binding-iceoryx2-install-sample-before-view~1`<br>S29 `req~ssr-binding-iceoryx2-prepub-fault-retains-pending~1` |
