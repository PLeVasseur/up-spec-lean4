# Transport from validation to release

Start with the [executable rules](../UPProtocol/Spec/Transport.lean),
[proofs](../UPProtocol/Thm/Transport.lean) or [worked traces](../UPProtocol/Examples/Transport.lean).
Use `import UPProtocol.Spec.Transport` for evaluation. Run `lake build` and
`./scripts/verify.sh` from the Lean project root to check the examples and theorem dependencies.

References use paths, line numbers and `oft-sid` values in frozen up-spec tree
`c3ac9583e4410d10fb414bd87de44a0c53325c8e`. A theorem quantifies over its stated
Lean inputs. A `#guard` checks one calculation. Some proofs, including the two retry
and restart witnesses, are also concrete calculations. Neither constitutes SDK evidence.

## Reading a trace

| Question | Executable model | Proofs | Examples |
| --- | --- | --- | --- |
| What can be handed over? | [Message](../UPProtocol/Spec/Transport/Message.lean), [Classic](../UPProtocol/Spec/Transport/Classic.lean), [Bindings](../UPProtocol/Spec/Transport/Bindings.lean) | [Classic](../UPProtocol/Thm/Transport/Classic.lean) | [Listeners and binding vectors](../UPProtocol/Examples/Transport.lean#L37) |
| Who owns the value? | [Routes](../UPProtocol/Spec/Transport/Routes.lean), [Adapter](../UPProtocol/Spec/Transport/Adapter.lean), [Delivery](../UPProtocol/Spec/Transport/Delivery.lean), [Owned](../UPProtocol/Spec/Transport/Owned.lean) | [Custody](../UPProtocol/Thm/Transport/Custody.lean) | [Transfers and callbacks](../UPProtocol/Examples/Transport.lean#L119) |
| Can storage be reused? | [ZeroCopy](../UPProtocol/Spec/Transport/ZeroCopy.lean) | [Slot invariants](../UPProtocol/Thm/Transport/ZeroCopy.lean) | [Two receivers and close](../UPProtocol/Examples/Transport.lean#L210) |
| Which bytes reach the Library? | [LoLa](../UPProtocol/Spec/Transport/LoLa.lean), [Iceoryx2](../UPProtocol/Spec/Transport/Iceoryx2.lean), [ReturnBank](../UPProtocol/Spec/Transport/ReturnBank.lean) | [LoLa](../UPProtocol/Thm/Transport/LoLa.lean), [iceoryx2](../UPProtocol/Thm/Transport/Iceoryx2.lean) | [Samples and return workers](../UPProtocol/Examples/Transport.lean#L290) |
| Which request does an answer claim? | [SomeIp](../UPProtocol/Spec/Transport/SomeIp.lean), [Correlation](../UPProtocol/Spec/Transport/Correlation.lean), [Translator](../UPProtocol/Spec/Transport/Translator.lean) | [Correlation and reuse](../UPProtocol/Thm/Transport/SomeIp.lean) | [Wire and cache](../UPProtocol/Examples/Transport.lean#L426) |

### Classic and bindings

`validate` checks decoded fields. For example, `some []` with encoding 65535 is a
present empty payload. Removing the encoding makes it invalid. `gate` applies validation,
any prior destination rule, mapping limits, authority and negotiated limits. `send` may
return a pending call. Only `complete` with a transfer event can succeed. `scan` skips
bad and expired entries in arrival order. `unregister` distinguishes owed and running
callbacks, including a caller unregistering itself.

`Bindings` covers iceoryx2 ServiceName and layout compatibility, Zenoh keys, priority
and attachments, MQTT 5 topics, properties, expiry and session resubscription, and
CloudEvents fields and signed limits. `restoreTtl` prefers the original milliseconds.
With only a positive legacy interval it selects the conservative seconds conversion.
The checks stop at those fields. They omit broker operation, complete packet codecs,
discovery, cryptography and QoS scheduling. Authentication, authorization data, local
names, decoded protobuf enums, metadata codecs and middleware events are external.

### Ownership and close

`admitRoute` returns a handle only after `setup` succeeds. `consume` checks the
requested path's initialized indices. The first consumption freezes further writes.
`Adapter.cross` uses a copy-only offer, records costs and preserves downstream losses.
`Owned.send` consumes the caller handle on success. A lost acknowledgement can expose
a copy and still leave that handle available. `consume_once` bounds successes over
retries of one handle. `release_final` proves loss of read and release authority.
The copy log counts nonempty byte transfers. Addresses, identities and codec calls
are logical observations. The model gives no allocator, compiler or hardware guarantee.

On a loan, follow `grant → edit → submit → receive → drop → complete`. After Alice
drops her ticket, Bob can still read. Pending cleanup still pins the publication.
`advance` commits an event only if the resulting ledger passes `consistent` and
`evolves`. `history_consistent` applies to that checked machine. `never_publish` and
`never_callback` apply after close, including histories with held writers. Zeroing
the surrendered suffix on every shrink and retiring a slot at its generation limit
are implementation choices. `cooperative_schedule` constructs one sequence of raw
`step` events with no queued work or running callback. It assumes cooperative drops
and cleanup and bounds ticket work, with no wall-clock latency or fairness claim.

### Envelope and return workers

LoLa emits a 24-byte header, UTF-8 URI hints, opaque metadata, padding and payload.
`envelope_round_trip` requires bounded fields, valid geometry and parsable hints.
`handBack` separately checks the metadata result. `revisit` and `discard` act on
retained whole samples. An owner shortage and an exhausted work allowance are distinct.

iceoryx2 uses a 40-byte native-order header. The writer zeroes its gap and tail.
`checkLayout` admits a wider valid gap on receipt. Only `library` decodes metadata.
In `ReturnBank`, transport T debits H before reservation, then pins the endpoint.
A worker commits, finishes, releases producer authority, disarms, decrements the pin
count and publishes DONE in separate steps. Sealing checks all pins. Replacement
requires the destruction manager's acknowledgement. H counts charged cells and S
bounds endpoint slots. The tally wraps at 32 bits. Tenures identify work independently.
`arrivals_accounted` and `repayment_unique` concern histories of checked `step`.
Arrival, return and repayment histories are proof records. The model assumes atomic
interleavings and the stated visibility of events. A scheduled grantee can commit
under `grantee_progress`. No weak-memory or eventual scheduling proof follows.

### SOME/IP

For one deployed method or event agreement, `checkContract` validates identifier
tables and slots. `ingest` dispatches a framed unit through IN1–4. `judge` handles
inbound requests at IN5. `prepare` assigns an outbound session. `activate` fixes the
deadline from the UUIDv7 Unix milliseconds and TTL. `settle` applies a transfer result.
`forward` claims an answer, `offer` attempts delivery, `endOffer` handles the outcome,
and `tick` handles expiry. `reversePreflight` checks complete addresses. The separate
`providerReply` predicate checks the provider's cross-message duties.

`retry_claims` issues one request twice, first with indeterminate transfer. Two
live keys recover one UUID and both answers can be claimed. `live_keys_unique`
proves uniqueness of scoped keys in the materialized journal. `cycle_counterexample`
decodes identical response bytes before and after a cycle-policy restart with lost
sequence state. The bytes then claim a different UUID. This is a concrete reuse
hazard under those assumptions. Runtime inputs include nondecreasing Unix milliseconds,
connection identity, discovery state, reassembly and transfer outcomes. The journal
retains historical rows for reasoning. Capacity bounds live and prepared entries.

## Frozen source map

Each module header carries further exact anchors. The entries below identify the
rules behind the main examples.

- `basics/uattributes.adoc:915` · `def~umessage-send-validation-set~1`
- `up-l1/utransport.adoc:258` · `dsn~utransport-send-refusal-order~1`
- `up-l1/utransport.adoc:471` · `dsn~utransport-receive-least-recent~1`
- `up-l1/bindings/iceoryx2.adoc:134` · `dsn~up-transport-iceoryx2-service-name~2`
- `up-l1/bindings/zenoh.adoc:159` · `dsn~up-transport-zenoh-key-expr~2`
- `up-l1/bindings/mqtt_5.adoc:258` · `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
- `up-l1/bindings/cloudevents.adoc:257` · `dsn~ce-ttl-plevel-sender-range~1`
- `up-l1/payload-paths/classic-coexistence-and-crossings.adoc:735` · `req~sdk-owned-frame-adapter-loss-not-delivery~1`
- `up-l1/bindings/common.adoc:73` · `req~binding-lending-initialized-extent~1`
- `up-l1/utransport-owned/overview-and-send.adoc:467` · `req~utransport-owned-send-one-copy~1`
- `up-l1/utransport-owned/receive-and-teardown.adoc:44` · `req~utransport-owned-receive-one-copy~1`
- `up-l1/utransport-zerocopy/overview-slots-and-send.adoc:837` · `req~utransport-zerocopy-send-multi-receiver-overflow~1`
- `up-l1/utransport-zerocopy/receive-and-teardown.adoc:716` · `req~utransport-zerocopy-teardown-held-loan-send-not-found~1`
- `up-l1/bindings/zerocopy.adoc:762` · `req~binding-lending-loan-surrendered-zeroed~1`
- `up-l1/bindings/lola/profile-and-sample-envelope.adoc:157` · `dsn~up-transport-lola-envelope-layout~1`
- `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc:61` · `req~ssr-binding-lola-envelope-checks~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc:63` · `req~ssr-binding-iceoryx2-frame-checks~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc:156` · `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc:380` · `req~ssr-binding-iceoryx2-four-distinct-milestones~1`
- `up-l1/bindings/someip/inbound-admission.adoc:366` · `dsn~up-transport-someip-request-list~1`
- `up-l1/bindings/someip/uuids.adoc:124` · `dsn~up-transport-someip-session-candidate-order~1`
- `up-l1/bindings/someip/forward-entry-lifecycle.adoc:365` · `dsn~up-transport-someip-fw4-caller-retry-permitted~1`
- `up-l1/bindings/someip/reverse-entry-lifecycle.adoc:402` · `dsn~up-transport-someip-rv8-entry-reopened~1`
- `up-l1/bindings/someip/uuids.adoc:423` · `dsn~up-transport-someip-live-uniqueness~1`
- `up-l1/bindings/someip/uuids.adoc:660` · `dsn~up-transport-someip-restart-cycle-reset~1`

## English specification issues

These A02 observations remain separate from the model corrections. The first
column locates the audited passage, including examples that have no item identifier.
The final column links the witness and the law under the stated interpretation.
The choices here leave the frozen text unchanged.

| Passage | Interpretation and limit | Checked witness and law |
| --- | --- | --- |
| A02-U01 · `safety/requirements/up-rust/up-l1/bindings/iceoryx2/pre-pop-and-drop-publication.adoc:76` | The empty-pop example reverses two steps. The normative rule requires T to debit H before RESERVED. | [`example_order_counterexample`](../UPProtocol/Thm/Transport/Iceoryx2.lean#L66) and [`reserve_requires_debit`](../UPProtocol/Thm/Transport/Iceoryx2.lean#L70) |
| A02-U02 · `up-l1/utransport-owned/receive-and-teardown.adoc:768-785` | A missing direct pull-only control has two readings. Library lookup returns NotFound for either policy. | [`unknown_control_counterexample`](../UPProtocol/Thm/Transport/Custody.lean#L92) and [`library_lookup_first`](../UPProtocol/Thm/Transport/Custody.lean#L97) |
| A02-U03 · `up-l1/bindings/lola/routing-hints-and-general-rules.adoc:295` | An unused hint can satisfy the neutral implication on an empty sample. The positive safety gate rejects every short header. | [`unused_hint_counterexample`](../UPProtocol/Thm/Transport/LoLa.lean#L86) and [`no_short_envelope`](../UPProtocol/Thm/Transport/LoLa.lean#L91) |
| A02-U04 · `up-l1/bindings/lola/profile-and-sample-envelope.adoc:561-564` | Both presence states can request zero bytes. This binding adds an intent bit and checks it against the final slot. | [`zero_presence_counterexample`](../UPProtocol/Thm/Transport/LoLa.lean#L103) and [`intent_required`](../UPProtocol/Thm/Transport/LoLa.lean#L111) |
| A02-U05 · `up-l1/bindings/someip/reverse-entry-lifecycle.adoc:698-699,740-749` | At 1500 ms the strict reconnect reading rejects the claim. The inclusive default accepts equality and expires strictly later. | [`reconnect_counterexample`](../UPProtocol/Thm/Transport/SomeIp.lean#L163) and [`reconnect_claim_tie`](../UPProtocol/Thm/Transport/SomeIp.lean#L285) and [`inclusive_partition`](../UPProtocol/Thm/Transport/SomeIp.lean#L168) |
| A02-U06 · `up-l1/bindings/iceoryx2.adoc:259-269` | The middleware wildcard example fails as an API filter. A specific method needs source resource zero. | [`wildcard_method_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L106) and [`method_filter`](../UPProtocol/Thm/Transport/Classic.lean#L110) |
| A02-U07 · `up-l1/bindings/mqtt_5.adoc:521-531,549` | Remote MQTT can yield InvalidArgument or OutOfRange. An explicit earlier destination check gives InvalidArgument. | [`destination_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L117) and [`destination_precedes_domain`](../UPProtocol/Thm/Transport/Classic.lean#L123) |
| A02-U08 · `up-l1/bindings/zerocopy.adoc:674-677` | The example conflates grant and recording. A 64-byte grant can record the requested 48 bytes exactly. | [`rounding_counterexample`](../UPProtocol/Thm/Transport/ZeroCopy.lean#L51) and [`fixed_exact`](../UPProtocol/Thm/Transport/ZeroCopy.lean#L57) |
| A02-U09 · `up-l1/utransport.adoc:629,786-806` | Waiting only for running calls can strand an owed callback. The default waits for committed work too. | [`cutoff_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L129) and [`unregister_drains`](../UPProtocol/Thm/Transport/Classic.lean#L135) |
| A02-U10 · `up-l1/bindings/cloudevents.adoc:36-37,53,64` | A proto3 scalar accessor loses explicit zero TTL. Excluding explicit zero makes the accessor invertible. | [`ttl_presence_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L142) and [`canonical_ttl`](../UPProtocol/Thm/Transport/Classic.lean#L149) |
| A02-U11 · `up-l1/bindings/mqtt_5.adoc:47,52,104-110` | MQTT drops present empty traceparent and token. The optional string projection preserves values outside that case. | [`empty_string_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L154) and [`nonempty_round_trip`](../UPProtocol/Thm/Transport/Classic.lean#L160) |
| A02-U12 · `up-l1/bindings/mqtt_5.adoc:147,152,162,172,177,182` | A sinkless Publish conflicts with unconditional property 4. The guarded mapping includes it exactly when a sink exists. | [`required_sink_counterexample`](../UPProtocol/Thm/Transport/Classic.lean#L164) and [`sink_property`](../UPProtocol/Thm/Transport/Classic.lean#L169) |
