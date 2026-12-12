# 03 · Wire framing, protection and replay

Import `UPProtocol.Wires` to use the contracts below. The source is the frozen
`up-spec` tree `c3ac9583e4410d10fb414bd87de44a0c53325c8e`. All declarations
live under `UPProtocol.Wires`. Run `lake build` with Lean 4.36.0 to check the
proofs and execute the embedded `#guard` examples.

## Following a frame

1. **Identify the route.** An encoding identifier names an encoding. The
   deployment supplies the type, any E2E profile and the current peer or call.
   After envelope, metadata, peer and call-tie admission, `E2E.member` checks
   the raw five-field source if the source or applicable fixed sink has an
   empty authority. Substituting locality before this check would admit aliases.
2. **Check the protected bytes.** `E2E.verify` takes the declared kind, binding,
   inner coverage function and frame bytes. Pass `id` for contiguous serialized
   coverage. The native path selects its own coverage from the agreed spans.
   Corruption precedes undeclared ID, which precedes numerical mismatch.
3. **Commit one sender transition.** For a topic or request, use
   `Replay.receive` with that sender's slot and store the returned `next` even
   on refusal. A late topic sets a bit and a pending resync updates the run.
   Early refusal or contention leaves judgment state unchanged. A subsequent
   serialized decode failure never rolls back an accepted transition.
   Responses instead check the request echo and outer status.
4. **Expose a value.** `Native.assess` returns the selected shape and any slot
   update. `Native.borrow` expresses the corresponding read capability on the
   same immutable inputs. Only Value shapes permit a view. `XCDR2.decode`
   returns owned field bits after its structural checks and Boolean validation.

### What the proofs protect

| Contract | Meaning of success |
| --- | --- |
| `E2E.verification_sound` | Whole extent, method fields, CRC, sender declaration and expected numerical ID agree. |
| `E2E.corrupted_frame_refused` | Replacing one covered octet while retaining the original CRC fails for every prefix and suffix. The reflected shift is injective because its top output bit recovers the old low bit. |
| `Replay.total_deterministic` | The disjoint receive rules identify one result, next state and diagnostic change for every byte sequence and slot observation. |
| `Replay.zero_replay` | After delivery, an arbitrary reference history either retains the arrival bit or moves the counter out of range. `start_no_replay` covers the adopting counter. |
| `Replay.bounded_resync` | For a run-eligible candidate and N in 1–255, N+1 uninterrupted increasing checked arrivals give N pending refusals followed by one adoption at the last counter. |
| `Native.view_sound` | The capability carries evidence for the same frame and deadline. `view_layout`, `ingress_checked` and `reply_checked` expose the underlying checks. |
| `XCDR2.no_overread` | Structural admission bounds the entire field-read plan by the actual input, even when a later Boolean check fails. |
| `XCDR2.decode_of_encode` and `decode_evolution` | Legal values round-trip exactly on their own schema. Every admitted compatible writer projects to the shared prefix and the reader's missing-field defaults. |

### Reading the bytes

The Profile 1 header uses big-endian integers. The common portion is Data ID
at 0–3, whole length at 4–7, counter at 8–13, Start at 14–19 and Entropy at
20–23. Topics store CRC at 24–31. RPC adds Source ID at 24–27, type at 28,
result at 29, status at 30–31, refusal kind at 32 and seven zero bytes.
RPC CRC occupies 40–47. The CRC excludes its own field. For a native Value the
inner offset is H rounded up to agreement alignment. The configured extent
includes the gap and must be at most 8,192 bytes. The meaningful-span map
excludes padding from CRC and from view reads.

For an active reference, compare c with H first. A forward arrival slides the
64-bit mask. Otherwise check c below F, age at least 64, then the arrival bit.
An unseen in-window request is delivered once. The corresponding topic is
refused as late and marked. For example, after 100 then 164, a request at 101
fills the oldest hole, 100 is too old and 99 is below the floor. A bulk slide
from 100 to 200 immediately loses 36 skipped counters plus any evicted holes.

XCDR2 starts with `00 09`, two options bytes and a little-endian 32-bit body
length. Check minimum size, identifier, exact length sum, four-byte multiple
and declared writer length before reading fields. Check every Boolean,
including skipped extensions. Other option bits and padding values are ignored
on input. The encoder writes them as zero. The old and extended examples in
the source both occupy 16 bytes, with body lengths 5 and 8. An endpoint
rejects distinct admitted field lists with the same body length at setup.

## Model boundaries

- `Source` and `Binding` are inputs from the Language Library. The model builds
  the canonical binary tuple for already validated and locality-normalized
  addresses and projects the first four SHA-256 bytes. Host syntax, locality
  agreement, SHA-256 computation and deployment collision checks remain external.
  Neither CRC nor a matching 32-bit ID authenticates a sender.
- Replay is per declared sender. The caller supplies the slot for that binding
  and the actual try-lock observation. `Stamp` uses naturals for comparison.
  The byte path gets a 48-bit counter and an 80-bit incarnation from the wire.
  Logical changes and diagnostic increments model the protocol. The code makes
  no target-specific execution-time, allocation or concurrency measurement.
- The native layout includes full field paths. A supplied schema hash is an
  optional agreement check alongside exact structural equality. No extra hash
  or type-ID bytes are added to the frame. The binding supplies immutable
  storage, tenure and synchronization facts. The type-admission input covers
  bit validity and fixed union layout. The model proves access conditional on
  those facts. It does not implement ABI discovery or an operating-system loan.
  The deadline input records the acceptance event on the appropriate clock.
- Serialized field values preserve exact little-endian two's-complement or IEEE
  bits. Arrays use row-major order. Allocation success is an explicit input.
  These are protocol proofs with no SDK conformance or release credit.

## Findings and scope


- **L03-GAP-01** — Profile 1 is route-selected. The versioned prefix belongs to the Data-ID preimage. The offset tables are consistent.
- **L03-GAP-02** — A late request can be delivered with H unchanged. Strict growth applies to forward deliveries within a reference epoch.
- **L03-GAP-03** — Restart cost needs N+1 eligible arrivals. Sending N+1 frames on an order-preserving route alone cannot guarantee adoption.
- **L03-GAP-04** — The replay guarantee lasts until reference replacement. A non-strict resync can readopt a previously displaced incarnation.
- **L03-GAP-05** — No-lockout needs an explicit progress premise. An uninterrupted descending run cannot accumulate strict increases.
- **L03-GAP-06** — The padded RPC example cites vectors with a different geometry. WV25 and WV26 pass using their published 64-byte layout.

The 104 embedded guards include published examples and negative cases.
Supplemental checks against the frozen JSON covered all 8 published CRC checks,
5 serialized frames, 27 positive and 26 negative native vectors, plus 38
canonical preimages and their 38 digest projections. For the native negative
vectors the check required the absence of an accepted shape.

## Traceability

The tables map every declaration, including private fixtures, to its governing
source. Each source key resolves to a snapshot-relative path below. Every
requirement is an exact `oft-sid`. The aggregator only imports the four modules.

| Key | Snapshot file |
| --- | --- |
| common | `up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc` |
| data | `up-l1/wires/e2e-profile-v1/data-id-derivation.adoc` |
| membership | `up-l1/wires/e2e-profile-v1/sender-membership.adoc` |
| refusals | `up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc` |
| checks | `up-l1/wires/e2e/frame-checks-and-refusals.adoc` |
| rw | `up-l1/wires/e2e/replay-window.adoc` |
| inc | `up-l1/wires/e2e/incarnations-and-resync.adoc` |
| layout | `up-l1/wires/native/layout-and-abi.adoc` |
| native | `up-l1/wires/e2e-profile-v1/native-profile-v1.adoc` |
| payload | `up-l1/wires/native/payload-types.adoc` |
| time | `up-l1/wires/native/bounded-execution-and-deadlines.adoc` |
| views | `up-l1/wires/native/frame-return-and-examples.adoc` |
| place | `up-l1/wires/native/in-place-and-bounds.adoc` |
| serialRead | `up-l1/wires/serialized/decoding-refusals-and-examples.adoc` |
| serialWrite | `up-l1/wires/serialized/format-and-encoding.adoc` |
| types | `up-l1/wires/xcdrv2/types-and-encoding-headers.adoc` |
| body | `up-l1/wires/xcdrv2/encoding-body-and-length.adoc` |
| decode | `up-l1/wires/xcdrv2/decoding-and-validation.adoc` |
| evo | `up-l1/wires/xcdrv2/type-evolution.adoc` |
| identity | `up-l1/wires/xcdrv2/identity-versioning-and-examples.adoc` |
| contention | `safety/requirements/up-rust/up-l1/wires/e2e/receiving-slots-and-refusals.adoc` |

The message kind and status numbers come from
`up-core-api/uprotocol/v1/uattributes.proto` and
`up-core-api/uprotocol/v1/ucode.proto`. Presence follows
`up-core-api/uprotocol/v1/umessage.proto`. Fixtures use
`up-l1/wires/e2e-profile-v1-frame-vectors.json` and
`up-l1/wires/e2e-profile-v1-data-id-vectors.json`.

### [E2EProfile](../UPProtocol/Wires/E2EProfile.lean)

| Lean declarations | Sources and requirements |
| --- | --- |
| `Octet`, `Bytes`, `writeLE`, `readLE`, `writeBE`, `readBE`, `length_writeLE`, `read_writeLE`, `read_writeBE`, `field` | **common** `req~wire-e2e-common-header-integers-unsigned~1`, `req~wire-e2e-common-header-integers-big-endian~1`, `req~wire-e2e-common-header-integers-exact-width~1`<br>**types** `req~wire-xcdr2-delimiter-header-lsb-first~1` |
| `bitStep`, `steps`, `feed`, `crc`, `bitStep_injective`, `steps_injective`, `suffix_injective`, `single_byte_detected` | **common** `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-crc-one-calculation~1` |
| `derivationTag`, `Source`, `uriBytes`, `canonicalTuple`, `idPrefix`, `publisher` | **data** `req~wire-e2e-data-id-profile-v1~1`, `req~wire-e2e-data-id-no-protobuf-hashed~1` |
| `resourceDomain` | **data** `req~wire-e2e-data-id-input-domain~1`, `req~wire-e2e-data-id-input-publish-route~1`, `req~wire-e2e-data-id-input-notification-sink~1`, `req~wire-e2e-data-id-input-rpcrequest-sender~1`, `req~wire-e2e-data-id-input-rpcresponse-route~1` |
| `Binding`, `member`, `empty_source_refused`, `source`, `binding` | **membership** `req~wire-e2e-data-id-membership-exact~1`, `req~wire-e2e-data-id-membership-established~1`, `req~wire-e2e-data-id-membership-before-id-derivation~1`<br>**refusals** `req~wire-e2e-data-id-undeclared-source-refused~1` |
| `Kind`, `headerSize`, `Origin`, `common`, `originHeader`, `crc_offset` | **common** `req~wire-e2e-common-profile-v1~1`, `req~wire-e2e-common-request-fields~1`, `req~wire-e2e-common-topic-header-used~1` |
| `Stamp`, `stamp`, `Call`, `echoes` | **common** `req~wire-e2e-common-counter-value~1`, `req~wire-e2e-common-start-value~1`, `req~wire-e2e-common-entropy-value~1`, `req~wire-e2e-common-response-source-id-echo~1`, `req~wire-e2e-common-response-counter-echo~1`, `req~wire-e2e-common-response-incarnation-echo~1` |
| `responseTuple`, `methodOK` | **common** `req~wire-e2e-common-profile-v1~1`, `req~wire-e2e-common-corrupt-response-tuples~1`, `req~wire-e2e-common-corrupt-reserved-octets~1`<br>**checks** `req~wire-e2e-method-fields-checked~1` |
| `sealFrame`, `covered`, `stored`, `cs01` | **common** `req~wire-e2e-common-crc-scope~1`, `req~wire-e2e-common-crc-stored-big-endian~1`, `req~wire-e2e-common-serialized-coverage~1`, `req~wire-e2e-common-crc-stored-crc-excluded~1`, `req~wire-e2e-common-no-truncation~1` |
| `Fault`, `verify`, `Intact`, `corruption_first`, `undeclared_first` | **checks** `req~wire-e2e-length-crc-corrupt~1`, `req~wire-e2e-corrupt-first~1`, `req~wire-e2e-undeclared-before-mismatch~1`, `req~wire-e2e-identity-mismatch-refused~1` |
| `verification_sound`, `wrong_id_refused`, `corrupted_frame_refused` | **checks** `req~wire-e2e-length-crc-corrupt~1`, `req~wire-e2e-identity-mismatch-refused~1`<br>**common** `req~wire-e2e-common-crc-compare~1` |

### [ReplayWindow](../UPProtocol/Wires/ReplayWindow.lean)

| Lean declarations | Sources and requirements |
| --- | --- |
| `Route`, `Route.kind`, `Cause`, `refusalKind` | **common** `req~wire-e2e-common-profile-v1~1`, `req~wire-e2e-common-refusal-kind-range~1`<br>**checks** `req~wire-e2e-refusal-named~1` |
| `Window`, `start`, `bit` | **rw** `req~wire-e2e-replay-window~1`, `req~wire-e2e-window-floor-kept~1`, `req~wire-e2e-window-bits-kept~1`, `req~wire-e2e-window-bits-set-on-reference~1` |
| `slide`, `mark`, `evicted`, `Judgment` | **rw** `req~wire-e2e-window-slides-above-highest~1`, `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-window-lost-counted~1`, `req~wire-e2e-reference-change-lost~1` |
| `judge`, `below_floor_first`, `seen_refused`, `gapWindow` | **rw** `req~wire-e2e-window-judges-frame~1`, `req~wire-e2e-window-below-floor-refused~1`, `req~wire-e2e-window-out-of-window-refused~1`, `req~wire-e2e-window-repeat-refused~1`, `req~wire-e2e-window-late-topic-refused~1`, `req~wire-e2e-window-late-request-delivered~1` |
| `high_after`, `forward_strict` | **rw** `req~wire-e2e-window-highest-kept~1`, `req~wire-e2e-window-judges-frame~1`, `req~wire-e2e-window-late-request-delivered~1` |
| `Remembered`, `delivery_marks`, `remembers_step`, `history`, `remembers_history`, `zero_replay`, `start_no_replay` | **rw** `req~wire-e2e-window-bit-set-on-arrival~1`, `req~wire-e2e-window-repeat-refused~1`, `req~wire-e2e-window-out-of-window-refused~1`, `req~wire-e2e-window-late-bit-set~1` |
| `Limit`, `configure`, `Policy`, `requests`, `strictRPC` | **inc** `req~wire-e2e-resync-frames-default~1`, `req~wire-e2e-resync-frames-checked~1`, `req~wire-e2e-run-rule-subject-to-older-refusal~1` |
| `Reference`, `Run`, `State`, `Event`, `Result`, `base` | **inc** `req~wire-e2e-receiver-reference-run~1`, `req~wire-e2e-receiver-one-run~1`, `req~wire-e2e-receiver-newest-retired~1`, `req~wire-e2e-receiver-at-most-one-retired~1`, `req~wire-e2e-newer-restart-counted-once~1`, `req~wire-e2e-run-adopted-one-resync~1` |
| `Relation`, `classify` | **inc** `req~wire-e2e-increasing-newer-delivered~1`, `req~wire-e2e-retired-stale~1`, `req~wire-e2e-run-rule-subject-to-older-refusal~1`, `req~wire-e2e-other-incarnation-stale~1` |
| `adopt`, `track`, `retain` | **inc** `req~wire-e2e-run-started~1`, `req~wire-e2e-run-extended~1`, `req~wire-e2e-run-ended~1`, `req~wire-e2e-run-adopted-newest-kept~1`, `req~wire-e2e-run-adopted-retired-kept~1` |
| `against`, `dispatch`, `restart_immediate` | **inc** `req~wire-e2e-newer-delivered-at-once~1`, `req~wire-e2e-newer-reference-retired~1`, `req~wire-e2e-newer-run-cleared~1`<br>**checks** `req~wire-e2e-first-frame-delivered~1`, `req~wire-e2e-first-frame-starts-reference~1` |
| `receive`, `ReceiveCase`, `receive_iff`, `total_deterministic`, `early_precedence`, `delivery_checked`, `demo`, `packet` | **checks** `req~wire-e2e-detects-judges-counter~1`, `req~wire-e2e-early-refusal-no-state~1`, `req~wire-e2e-mismatch-no-lock~1`<br>**rw** `req~wire-e2e-window-cost~1`<br>**contention** `req~ssr-e2e-contended-refused~1` |
| `repeat_during_run`, `replay_never_delivered` | **rw** `req~wire-e2e-window-repeat-refused~1`<br>**checks** `req~wire-e2e-detects-judges-counter~1` |
| `trace`, `run_completes`, `bounded_resync`, `away` | **inc** `req~wire-e2e-run-started-at-zero~1`, `req~wire-e2e-run-extended~1`, `req~wire-e2e-run-adopted~1`, `req~wire-e2e-run-adopted-delivered~1`, `req~wire-e2e-other-restart-cost~1`, `req~wire-e2e-no-lockout~1` |

### [NativeWire](../UPProtocol/Wires/NativeWire.lean)

| Lean declarations | Sources and requirements |
| --- | --- |
| `Span`, `Leaf`, `Layout`, `Identity`, `Agreement` | **layout** `req~wire-native-agreement~1`, `req~wire-native-complete-comparison~1`, `req~wire-native-three-identities~1`<br>**native** `req~wire-e2e-native-span-record-type-layout~1`, `req~wire-e2e-native-span-record-abi~1`<br>**payload** `req~wire-native-no-invalid-bits~1` |
| `Mode`, `header`, `offset`, `extent` | **native** `req~wire-e2e-native-profile-v1~1`, `req~wire-e2e-native-extent-limit~1`<br>**payload** `req~wire-native-size-exact~1`, `req~wire-native-alignment-declared~1` |
| `ordered`, `contains`, `complete`, `setup` | **native** `req~wire-e2e-native-span-length-positive~1`, `req~wire-e2e-native-span-end-within-size~1`, `req~wire-e2e-native-span-adjacent-merged~1`, `req~wire-e2e-native-span-exact~1`, `req~wire-e2e-native-span-unestablished-refused~1`, `req~wire-e2e-native-extent-limit~1` |
| `meaningful` | **native** `req~wire-e2e-native-crc-spans~1`, `req~wire-e2e-native-crc-spans-in-order~1`<br>**payload** `req~wire-native-padding-meaningless~1` |
| `Deadline`, `timely`, `deadline_tie`, `deadline_missed`, `expired_refused`, `event` | **time** `req~wire-native-wait-monotonic-clock~1`, `req~wire-native-rpc-ttl-wall-clock~1`, `req~wire-native-deadline-acceptance-events~1`, `req~wire-native-clock-failure-fail-closed~1` |
| `Frame`, `outerOK`, `writerOK` | **layout** `req~wire-native-agreement~1`, `req~wire-native-agreement-abi-matched~1`, `req~wire-native-incomplete-comparison-refused~1`<br>**payload** `req~wire-native-zero-size-present-payload~1`<br>**place** `req~wire-native-in-place~1`, `req~wire-native-copy-route-containment-bounds-before-exposure~1` |
| `Shape`, `Shape.value`, `select` | **native** `req~wire-e2e-native-profile-v1~1`<br>**checks** `req~wire-e2e-native-selector-evaluated~1`, `req~wire-e2e-native-selector-same-bytes~1`, `req~wire-e2e-native-selector-no-branch-given~1` |
| `sourceOK`, `protect`, `Report`, `assess` | **membership** `req~wire-e2e-data-id-membership-before-native-preflight~1`<br>**checks** `req~wire-e2e-native-corruption-checks~1`, `req~wire-e2e-native-verdict-names-shape~1` |
| `View`, `borrow`, `view_sound`, `view_layout`, `view_index_bound`, `View.read` | **views** `req~wire-native-receive-view~1`, `req~wire-native-view-read-only~1`, `req~wire-native-view-lifetime~1`<br>**layout** `req~wire-native-agreement~1`, `req~wire-native-complete-comparison~1`<br>**payload** `req~wire-native-padding-view-independent~1` |
| `ingress_checked` | **checks** `req~wire-e2e-detects-judges-counter~1`, `req~wire-e2e-native-corruption-checks~1`<br>**rw** `req~wire-e2e-replay-window~1` |
| `reply_checked` | **common** `req~wire-e2e-common-response-source-id-echo~1`, `req~wire-e2e-common-response-counter-echo~1`, `req~wire-e2e-common-response-incarnation-echo~1`<br>**checks** `req~wire-e2e-native-corruption-checks~1` |
| `padded`, `emptyType`, `binding`, `topic`, `reply`, `sample`, `wv01`, `wv02`, `wv09`, `wv10`, `wv11`, `wv25`, `wv26`, `expected`, `good`, `shifted`, `shortHashCollision` | **native** `req~wire-e2e-native-profile-v1~1`, `req~wire-e2e-native-span-exact~1`<br>**layout** `req~wire-native-short-value-selects-layout~1` |

### [SerializedAndXCDR2](../UPProtocol/Wires/SerializedAndXCDR2.lean)

| Lean declarations | Sources and requirements |
| --- | --- |
| `Failure`, `Failure.status` | **serialRead** `req~wire-serialized-refusal-cause-stated~1`, `req~sdk-serialized-status-oversize~1`, `req~sdk-serialized-status-invalid-input~1`, `req~sdk-serialized-status-unrepresentable~1`, `req~sdk-serialized-status-allocation-failed-read~1` |
| `Limits`, `send`, `send_bounded`, `limits` | **serialWrite** `req~wire-serialized-one-format~1`, `req~wire-serialized-oversize-refused~1`, `req~wire-serialized-over-storage-refused~1`, `req~wire-serialized-no-truncation~1` |
| `read`, `read_complete` | **serialWrite** `req~wire-serialized-one-value-per-payload~1`, `req~wire-serialized-empty-input-decoded~1`<br>**serialRead** `req~wire-serialized-invalid-input-refused~1`, `req~wire-serialized-decode-input-only~1` |
| `Primitive`, `width`, `Field`, `Schema`, `Value`, `size` | **types** `req~wire-xcdr2-types~1`, `req~wire-xcdr2-mapping-keeps-field-type~1`<br>**body** `req~wire-xcdr2-body-array-multidim-order~1`, `req~wire-xcdr2-body-float-bit-pattern~1` |
| `gap`, `bodyLength`, `padding`, `pack_length`, `frame_length` | **body** `req~wire-xcdr2-alignment~1`, `req~wire-xcdr2-length~1`, `req~wire-xcdr2-trailing-padding-length~1`<br>**serialWrite** `req~wire-serialized-exact-size~1` |
| `validBits`, `wellFormed`, `arity` | **body** `req~wire-xcdr2-body-boolean~1`<br>**decode** `req~wire-xcdr2-decode-boolean-byte~1`, `req~wire-xcdr2-decode-integer-exact-bits~1` |
| `validSchema` | **types** `req~wire-xcdr2-types~1`, `req~wire-xcdr2-non-profile-refused~1`<br>**body** `req~wire-xcdr2-length-unrepresentable-refused~1` |
| `signature`, `extendsSchema`, `compatible`, `Endpoint`, `writers` | **evo** `req~wire-xcdr2-evolution~1`, `req~wire-xcdr2-writer-admitted-by-declaration~1`, `req~wire-xcdr2-writer-not-from-input-bytes~1` |
| `unambiguous`, `ready`, `unique_fields`, `writer_selected` | **evo** `req~wire-xcdr2-incompatible-writer-refused~1`, `req~wire-xcdr2-ambiguous-length-refused~1`<br>**decode** `req~wire-xcdr2-decode-admitted-length~1` |
| `pack`, `unpack`, `unpack_pack` | **body** `req~wire-xcdr2-body-field-order~1`, `req~wire-xcdr2-padding-zero~1`, `req~wire-xcdr2-body-integer-lsb-first~1`<br>**decode** `req~wire-xcdr2-decode-padding-any~1`, `req~wire-xcdr2-decode-boolean-byte~1` |
| `ReadsFit`, `layout_bounded`, `no_overread`, `bodyBytes` | **decode** `req~wire-xcdr2-decode-checks-first~1`, `req~wire-xcdr2-decode-checks-no-overflow~1`, `req~wire-xcdr2-decode-length-sum~1` |
| `frame`, `encode`, `delimiter`, `trailer`, `delimiter_frame`, `trailer_frame`, `body_frame` | **types** `req~wire-xcdr2-encoding~1`, `req~wire-xcdr2-encap-id~1`, `req~wire-xcdr2-encap-options-padding-count~1`, `req~wire-xcdr2-delimiter-header-lsb-first~1`, `req~wire-xcdr2-delimiter-header-value~1`<br>**decode** `req~wire-xcdr2-decode-options-other-bits~1` |
| `structural`, `structural_sound`, `structural_frame` | **decode** `req~wire-xcdr2-decoding~1`, `req~wire-xcdr2-decode-encapsulation-id~1`, `req~wire-xcdr2-decode-length-sum~1`, `req~wire-xcdr2-decode-length-multiple~1`, `req~wire-xcdr2-decode-admitted-length~1` |
| `fallback`, `project` | **evo** `req~wire-xcdr2-fewer-fields-defaulted~1`, `req~wire-xcdr2-fewer-fields-boolean-false~1`, `req~wire-xcdr2-more-fields-skipped~1`, `req~wire-xcdr2-no-other-default~1` |
| `decode`, `unpack_valid`, `decode_checked` | **decode** `req~wire-xcdr2-decode-boolean-byte~1`, `req~wire-xcdr2-value-after-checks~1`<br>**serialRead** `req~wire-serialized-decode-failure-not-delivered~1` |
| `decode_of_encode`, `same_fields_unpack`, `decode_evolution` | **types** `req~wire-xcdr2-encoding-deterministic~1`<br>**decode** `req~wire-xcdr2-decode-complete~1`<br>**evo** `req~wire-xcdr2-evolution~1`, `req~wire-xcdr2-fewer-fields-shared-decoded~1`, `req~wire-xcdr2-more-fields-reader-decoded~1` |
| `word`, `flag`, `code`, `old`, `extended`, `oldBits`, `oldFrame`, `newFrame`, `olderReader`, `newerReader` | **identity** `req~wire-xcdr2-identity~1`<br>**evo** `req~wire-xcdr2-evolution~1` |
