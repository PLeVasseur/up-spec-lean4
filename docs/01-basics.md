# Basics

This guide follows a message from its wire representation to a checked send, an RPC outcome and the
release of its storage. This v0.6.0 model targets the sealed Stage 5 `up-spec` tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. Line numbers beside specification IDs locate the
declarations in that tree. Lean links point to the source of each result.

Start with the [definitions](../UPProtocol/Spec/Basics.lean), the
[proofs](../UPProtocol/Thm/Basics.lean) or the [walkthrough](../UPProtocol/Examples/Basics.lean).
Run `lake build UPProtocol.Examples.Basics UPProtocol.Spec.Basics UPProtocol.Thm.Basics` from the
project root to check these modules. The walkthrough uses concrete inputs. The linked general
theorems state their assumptions. Use `./scripts/verify.sh` for the full integration check. These
checks give no SDK credit.

## Addresses and identifiers

### Paths and registry entries

In [`Address`](../UPProtocol/Examples/Basics.lean#L28), a field value can fit its width and still
fail the rules for use. For example, instance zero fits 16 bits. A checked address rejects it.
[`short_minimal`](../UPProtocol/Thm/Basics/Hex.lean#L54) gives the minimal hex width below 65,536.
[`parse_canonical`](../UPProtocol/Thm/Basics/UUri.lean#L121) recovers the original address after
successful formatting, including the exact spelling of a bracketed IP literal.
[`raw_accepts_iff`](../UPProtocol/Thm/Basics/UUri.lean#L42) describes directional matching.
[`checked_invalid`](../UPProtocol/Thm/Basics/UUri.lean#L66) rules out a malformed candidate before
comparison.

> - `basics/uri.adoc`
>   - L614 · `dsn~uri-host-only~3`
>   - L711 · `dsn~uri-path-mapping~4`
>   - L801 · `dsn~uri-path-leading-zeros~1`
>   - L995 · `dsn~uri-pattern-matching~4`

In [`Registries`](../UPProtocol/Examples/Basics.lean#L81), entity names need a category and a name.
The first segment of a core name must be exactly `core`. A vendor cannot use a case variant of that
segment. The registry compares complete names with ASCII case folding.
[`class_iff`](../UPProtocol/Thm/Basics/Registry.lean#L63) partitions encoding IDs into contract,
registry, reserved and private use. The reserved set includes `FFFF`. For clients subject to the
installation check, [`resolved_levels`](../UPProtocol/Thm/Basics/Registry.lean#L75) compares the
platform level with every resolved target. Preinstalled clients bypass this comparison. Resolution,
logging and runtime authorization are external inputs or duties.

> - `basics/namespace.adoc`
>   - L64 · `dsn~namespace-name-hierarchical~1`
>   - L104 · `dsn~namespace-no-reserved-category~2`
> - `basics/name_number_registry.adoc`
>   - L118 · `req~up-l3-core-uentity-name-prefix~2`
>   - L127 · `req~up-l3-vendor-uentity-name-core-prohibited~2`
> - `basics/payload_encoding_registry.adoc`
>   - L143 · `req~payload-encoding-identifier-space-disjoint~1`
> - `basics/permissions.adoc`
>   - L86 · `dsn~permissions-install-level-check~1`

Service type zero is eligible for a core assignment. Eligibility alone grants no identity. Method
IDs run from `0001` to `7FFF` and topic IDs from `8000` to `FFFE`. See
`up-core-api/uprotocol/uoptions.proto:55–63,104–110,240–245`.
[`option_options`](../UPProtocol/Examples/Basics.lean#L1266) tests zero independently for service,
method and released major. [`option_roles`](../UPProtocol/Thm/Basics/UUri.lean#L165) relates
eligible triples to address roles. The concrete major range is 0–254 and releases start at 1. At 254
a breaking change requires a new identity, as shown by
[`successor_identity`](../UPProtocol/Thm/Basics/UUri.lean#L183).

> - `basics/uri.adoc`
>   - L429 · `req~uri-entity-type-id-registry-assignment~1`
> - `basics/versioning.adoc`
>   - L49 · `dsn~versioning-major-initial~1`
>   - L182 · `dsn~versioning-addressable-major~1`
>   - L191 · `dsn~versioning-successor-identity~1`

### UUIDs and issuer history

[`text_round_trip`](../UPProtocol/Thm/Basics/UUID.lean#L45) and
[`uuid_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L71) cover standalone UUIDs. The send rules
require version 7 for message and correlation IDs. In
[`Identifier`](../UPProtocol/Examples/Basics.lean#L98), a stale revision, a clock rollback and a
saturated same-millisecond counter all prevent issuance.
[`history_unique`](../UPProtocol/Thm/Basics/UUID.lean#L157) proves that a serialized sequence of
commits from empty has no duplicate packed IDs. The issuer must retain its history across restarts.
[`issuer_collision`](../UPProtocol/Thm/Basics/UUID.lean#L125) shows why two independent histories
need a separate argument for global uniqueness.

> - `basics/uuid.adoc`
>   - L29 · `dsn~uuid-spec~2`
>   - L163 · `req~uuid-hex-and-dash-read~1`
> - `basics/uattributes.adoc`
>   - L302 · `dsn~up-attributes-id~3`

## From bytes to a checked send

### Fix the descriptor before decoding

The caller chooses the URI descriptor before reading bytes.
[`descriptor_ambiguity`](../UPProtocol/Thm/Basics/Proto.lean#L84) gives one byte list with two
distinct successful interpretations. Trial decoding cannot select the generation. A separate rule
applies to conversion. The packed adapter needs all four ancestor tags, including a present
authority, even if empty. A packed identifier with a zero instance half retains zero. See
[`packed_present`](../UPProtocol/Thm/Basics/Proto.lean#L678) and the finite
[`ancestor_stage5_vectors`](../UPProtocol/Thm/Basics/Proto.lean#L664).
[`m10_twoMeanings`](../UPProtocol/Examples/Basics.lean#L1279) also drops the empty authority tag and
checks refusal. For the current descriptor,
[`uri_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L313) assumes the UTF-8 authority length fits
a signed 32-bit length.

> - `basics/uri.adoc`
>   - L220 · `dsn~uri-schema-generation-no-trial~1`
>   - L295 · `dsn~uri-schema-generation-no-default~3`

### Write and read a message

[`Encoding`](../UPProtocol/Examples/Basics.lean#L138) exercises nested UUIDs, both endpoints,
negative enum values, present zero fields and empty strings. Use
[`toDecoded`](../UPProtocol/Spec/Basics/UAttributes.lean#L289) for typed headers. The checked
writers [`writeAttributes?`](../UPProtocol/Spec/Basics/Proto.lean#L605) and
[`writeMessage?`](../UPProtocol/Spec/Basics/Proto.lean#L620) pair with
[`uattributes?`](../UPProtocol/Spec/Basics/Proto.lean#L546) and
[`umessage?`](../UPProtocol/Spec/Basics/Proto.lean#L576). Successful current-descriptor writes read
back exactly by [`writeAttributes_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L1083) and
[`writeMessage_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L1154). The writers check the sizes
of length-delimited fields. In a message, missing or empty attributes decode to the default record.
An absent payload remains distinct from present empty bytes. An omitted TTL and explicit zero have
the same wire-level meaning. [`ttl_presence_loss`](../UPProtocol/Thm/Basics/UAttributes.lean#L90)
demonstrates the lost distinction and
[`ttl_semantics`](../UPProtocol/Thm/Basics/UAttributes.lean#L94) proves equal expiry behavior. See
`basics/uattributes.adoc:28–33` and `basics/umessage.adoc:84–97`. The field layouts are in
`up-core-api/uprotocol/v1/uattributes.proto:29–73` and
`up-core-api/uprotocol/v1/umessage.proto:27–35`.

> - `basics/uattributes.adoc`
>   - L63 · `req~uattributes-data-model-proto-write~2`
>   - L72 · `req~uattributes-data-model-proto-read~2`
> - `basics/umessage.adoc`
>   - L60 · `req~umessage-data-model-impl~1`
>   - L69 · `req~umessage-data-model-proto-write~1`
>   - L78 · `req~umessage-data-model-proto-read~1`

[`unknown_fields_and_groups_skipped`](../UPProtocol/Thm/Basics/Proto.lean#L576) is a collection of
examples for `uuid?`, `uri?`, `batch?`, `status?`, `anyValid`, `uattributes?` and `umessage?`. The
reader checks field keys, varints, block lengths, group nesting and UTF-8 where a string is
expected. [`any_key_bound`](../UPProtocol/Thm/Basics/Proto.lean#L223) rejects an `Any` envelope
whose decoded first key fails the field-number check.
[`readU64_bound`](../UPProtocol/Thm/Basics/Proto.lean#L230) and
[`readBlock_bound`](../UPProtocol/Thm/Basics/Proto.lean#L236) give numeric bounds at successful
reads. [`protoAny_controls`](../UPProtocol/Examples/Basics.lean#L1256) and
[`protoAny_overflows`](../UPProtocol/Examples/Basics.lean#L1247) check the largest valid field
number and unsigned varint alongside the first overflows.

An earlier out-of-range value cannot be repaired by overwriting it.
[`repeated_widths`](../UPProtocol/Thm/Basics/Proto.lean#L210) shows what would go wrong with a
merge-first reader. [`mergeUUri_rejects_bad_fragment`](../UPProtocol/Thm/Basics/Proto.lean#L268)
covers the URI fragment list.
[`umessage_rejects_overwidth_encoding`](../UPProtocol/Thm/Basics/Proto.lean#L1976) covers tag 12.
[`umessage_rejects_overwidth_endpoint`](../UPProtocol/Thm/Basics/Proto.lean#L2029) covers a known
numeric URI field inside either source or sink. Both results assume the specified prefixes parse and
the relevant keys, blocks and offending varint decode. The suffix can be arbitrary.
[`umessage_fragments_reject_bad_attr`](../UPProtocol/Thm/Basics/Proto.lean#L2106) covers an
attribute fragment that fails for every accumulator, following framed attribute fragments.
[`umessage_fragment_width_rejected`](../UPProtocol/Thm/Basics/Proto.lean#L619) and
[`m11_mergeBoundary`](../UPProtocol/Examples/Basics.lean#L1287) are finite controls. The latter
contrasts raw submission rejection with failure of the enclosing byte read.

> - `basics/uattributes.adoc`
>   - L81 · `req~uattributes-data-model-proto-read-width~2`
> - `basics/uri.adoc`
>   - L125 · `req~uri-data-model-proto-read-width-type-id~2`
>   - L134 · `req~uri-data-model-proto-read-width-instance-id~2`
>   - L143 · `req~uri-data-model-proto-read-width-version-major~2`
>   - L152 · `req~uri-data-model-proto-read-width-resource-id~2`

### Validate before handover

[`rawOfDecoded`](../UPProtocol/Spec/Basics/UAttributes.lean#L284) converts a width-checked header to
raw form. For a manually assembled raw header,
[`encoding_occurrence`](../UPProtocol/Thm/Basics/UAttributes.lean#L58) checks every supplied
encoding occurrence. [`sendBytesWith`](../UPProtocol/Spec/Basics/UAttributes.lean#L306) passes a
decoded message through [`sendWireWith`](../UPProtocol/Spec/Basics/UAttributes.lean#L294) and
[`sendRawWith`](../UPProtocol/Spec/Basics/UAttributes.lean#L272) to checked submission with
[`sendWith`](../UPProtocol/Spec/Basics/UAttributes.lean#L257). Malformed bytes yield `none` by
[`sendBytes_malformed_stops_before_send`](../UPProtocol/Thm/Basics/UAttributes.lean#L425). A
decodable unknown kind reaches validation and yields `some .invalid`.
[`sendBytes_writeMessage_eq_send`](../UPProtocol/Thm/Basics/UAttributes.lean#L434) connects a
successful write of typed attributes and an optional payload to exactly the same send decision.

[`validation_iff`](../UPProtocol/Thm/Basics/UAttributes.lean#L161) relates the default validator to
the common rules and the four message shapes. Payload and encoding presence must agree. The
validator treats a present 16-bit encoding ID opaquely.
[`traceValueWithPolicy`](../UPProtocol/Spec/Basics/UAttributes.lean#L154) passes a later version and
its optional suffix to the chosen policy, preserving the difference between no suffix and a trailing
dash. The default accepts the known prefix. The older suffix-only adapter
[`traceValueWith`](../UPProtocol/Spec/Basics/UAttributes.lean#L180) collapses those cases.
[`valid_trace_chars`](../UPProtocol/Thm/Basics/UAttributes.lean#L179) bounds the characters of a
present nonempty trace.

> - `basics/uattributes.adoc`
>   - L377 · `dsn~up-attributes-traceparent~3`
>   - L1036 · `def~umessage-send-validation-set~2`

[`priority_table`](../UPProtocol/Thm/Basics/Status.lean#L17) checks class ranks. In
`up-core-api/uprotocol/v1/uattributes.proto:109–130`, zero means unset and 1–7 encode CS0–CS6. The
ordinary default is CS1. Omitted request priority at origination selects CS4. Checked requests need
CS4–CS6 and positive TTL. A provider copies the request priority and TTL. Isolated response
validation does not impose the request floor.

> - `basics/upriority.adoc`
>   - L28 · `def~upriority-classes~1`
>   - L46 · `dsn~upriority-default-class~1`
> - `basics/uattributes.adoc`
>   - L908 · `dsn~up-attributes-response-priority~2`
>   - L917 · `dsn~up-attributes-response-ttl~2`

The decision rule [`success_iff_handed`](../UPProtocol/Thm/Basics/UAttributes.lean#L245) identifies
the successful constructor. Handover is necessary for success. The converse fails. In
[`Messaging`](../UPProtocol/Examples/Basics.lean#L191),
[`executeSend`](../UPProtocol/Thm/Basics/UAttributes.lean#L290) runs the following two histories.
One valid request gives the same runtime error before handover and after a lost acknowledgement.
[`reachable_decision`](../UPProtocol/Thm/Basics/UAttributes.lean#L316) relates a reachable execution
to its send decision. [`success_requires_handover`](../UPProtocol/Thm/Basics/UAttributes.lean#L336)
uses reachability. [`runtime_ambiguous_exposure`](../UPProtocol/Thm/Basics/UAttributes.lean#L387)
constructs both histories for any valid message, with no early refusal, an in-range mapping and the
same runtime failure.

> - `up-l1/utransport.adoc`
>   - L334 · `dsn~utransport-send-refusal-order~1`
>   - L519 · `dsn~utransport-send-handed-over~1`

## RPC outcomes

### Provider success and receiver defaults

[`clientKey_providerOk`](../UPProtocol/Examples/Basics.lean#L1142) holds the Protobuf body and its
encoding fixed. The provider sets `commstatus` to explicit Ok and includes a present empty body for
this empty response type. Removing only the status breaks provider conformance. The receiver
observes the same successful payload in both cases.
[`clientKey_control`](../UPProtocol/Examples/Basics.lean#L1137) instead uses an omitted status and
no payload. The accepted client result preserves that absence. Operations with other body contracts
follow their own representation rules.

[`reply_passes`](../UPProtocol/Thm/Basics/Rpc.lean#L51) assumes a valid request, a v7 response ID
and a well-formed outcome. [`production_fresh`](../UPProtocol/Thm/Basics/Rpc.lean#L61) additionally
shows that successful [`produce?`](../UPProtocol/Spec/Basics/Rpc.lean#L107) extends the history with
an ID distinct from the request and prior issues.

> - `basics/error_model.adoc`
>   - L228 · `dsn~service-error-model-success-payload~2`
>   - L239 · `dsn~service-error-model-success-commstatus~1`
> - `basics/uattributes.adoc`
>   - L928 · `dsn~up-attributes-response-commstatus-default~1`

### Error details

A nonzero outer signed code determines failure.
[`failure_preserved`](../UPProtocol/Thm/Basics/Rpc.lean#L172) keeps that code even when unknown.
With extraction enabled for encoding 2, the receiver labels equal codes as `.matched`. A different
code, including implicit zero from an empty status, is `.diagnosticOnly`. Malformed bytes,
unsupported encoding, disabled extraction or a missing body give `.absent`. See
[`interpret_mismatch_diagnostic`](../UPProtocol/Thm/Basics/Rpc.lean#L188) and
[`admitted_error_status_exact`](../UPProtocol/Thm/Basics/Rpc.lean#L370).

For the offline outcome with a supplied detail,
[`produced_error_decodes_matching`](../UPProtocol/Thm/Basics/Rpc.lean#L88) connects successful
production to a decodable status matching the header.
[`status_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L494) assumes that the optional UTF-8
message, if present, uses fewer than 2³¹ bytes and that each detail is a valid serialized `Any`
envelope shorter than 2³¹ bytes. Unknown detail types remain opaque.
[`writeStatus_round_trip`](../UPProtocol/Thm/Basics/Proto.lean#L696) uses a successful
[`writeStatus?`](../UPProtocol/Spec/Basics/Proto.lean#L361).
[`malformed_detail_refused`](../UPProtocol/Thm/Basics/Rpc.lean#L70) rules out production with an
invalid envelope. [`produce_message_length_boundary`](../UPProtocol/Thm/Basics/Rpc.lean#L136) tests
the symbolic UTF-8 length limit.
[`statusRepresentable_detail_overflow`](../UPProtocol/Thm/Basics/Proto.lean#L715) rules out any
detail at or beyond it. See `up-core-api/uprotocol/v1/ustatus.proto:27–41`.

> - `basics/error_model.adoc`
>   - L40 · `req~ustatus-data-model-impl~4`
>   - L80 · `req~ustatus-data-model-proto-write~2`
>   - L89 · `req~ustatus-data-model-proto-read~2`
>   - L266 · `dsn~service-error-model-error-status-code~1`
>   - L280 · `dsn~service-error-model-failed-rpc~3`
>   - L289 · `dsn~service-error-model-failed-rpc-status~2`
>   - L298 · `dsn~service-error-model-failed-rpc-status-available~2`
>   - L307 · `dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`
> - `basics/uattributes.adoc`
>   - L937 · `dsn~up-attributes-response-commstatus-unrecognized~1`

### Correlation, delivery and acceptance

[`clientKey_iff`](../UPProtocol/Thm/Basics/Rpc.lean#L220) requires response type, a present matching
request ID and exactly reversed endpoints in the client's address space. The caller supplies any
configured address translation. [`clientKey_ignores_copies`](../UPProtocol/Thm/Basics/Rpc.lean#L227)
separates the response's own ID, status, priority and TTL from that key.
[`consumeWith`](../UPProtocol/Spec/Basics/Rpc.lean#L170) checks admission and correlation before
interpreting status. [`neutralAdmission`](../UPProtocol/Spec/Basics/Rpc.lean#L165) permits every
message at the admission step.
[`uncorrelated_keeps_pending`](../UPProtocol/Thm/Basics/Rpc.lean#L422) assumes the active call is
within its deadline.

[`deliver_iff`](../UPProtocol/Thm/Basics/Rpc.lean#L243) gives the wall-clock delivery test for a
message with attributes. Zero TTL skips the ID lookup. A positive TTL requires a v7 timestamp with
`wall ≤ timestamp + ttl`. In [`clientKey_noOwnId`](../UPProtocol/Examples/Basics.lean#L1162) the
positive-TTL reply lacks a timestamp, so delivery fails and the later observation times out. The
neutral transition does not invoke send validation.
[`clientKey_deadline`](../UPProtocol/Examples/Basics.lean#L1167) crosses absent, v4 and v7 IDs with
both TTL cases at the call deadline.
[`v4_zero_ttl_response_commits`](../UPProtocol/Thm/Basics/Rpc.lean#L494) gives a neutral zero-TTL
control. [`expired_not_delivered`](../UPProtocol/Thm/Basics/Rpc.lean#L283) proves rejection strictly
beyond a positive TTL. Admission can still enforce additional requirements.

> - `basics/uattributes.adoc`
>   - L342 · `dsn~up-attributes-ttl-timeout~3`
>   - L357 · `dsn~up-attributes-ttl~2`
>   - L946 · `dsn~up-attributes-client-response-match~2`

[`classifyArrival`](../UPProtocol/Spec/Basics/Rpc.lean#L274) takes an admission policy, arrival
kind, wall time and message.
[`classifyArrival_received_iff`](../UPProtocol/Thm/Basics/Rpc.lean#L448) requires admission,
delivery and an explicitly accepted terminal response to produce `.received`. Correlation and the
separate invocation deadline remain for [`advanceWith`](../UPProtocol/Spec/Basics/Rpc.lean#L285) to
check. [`classified_refusal_held`](../UPProtocol/Thm/Basics/Rpc.lean#L466) maps a failed admission
to a held event. [`nonterminal_pending`](../UPProtocol/Thm/Basics/Rpc.lean#L333) equates a held
event with observation under neutral admission.
[`rpcState_advisory`](../UPProtocol/Examples/Basics.lean#L1189) holds status 10 fixed across
advisory, provisional, unaccepted, refused and accepted paths.
[`rpcState_cancelBeforeAcceptance`](../UPProtocol/Examples/Basics.lean#L1201) shows cancellation
winning between arrival and acceptance.

[`admitted_response_commits`](../UPProtocol/Thm/Basics/Rpc.lean#L358) includes equality at the
deadline, using the selected wall or monotonic clock.
[`admitted_ok_payload_preserved`](../UPProtocol/Thm/Basics/Rpc.lean#L385) retains the exact
successful payload. [`deadline_past_expires`](../UPProtocol/Thm/Basics/Rpc.lean#L318) covers any
event strictly past the deadline. [`clock_failure_expires`](../UPProtocol/Thm/Basics/Rpc.lean#L326)
covers a failed required clock read under neutral admission.
[`stop_not_ok`](../UPProtocol/Thm/Basics/Rpc.lean#L340) excludes a successful stop code.
[`commit_survives`](../UPProtocol/Thm/Basics/Rpc.lean#L290) protects an already committed result
against a finite suffix of events.

> - `up-l2/api.adoc`
>   - L731 · `dsn~communication-layer-rpc-client-terminal-event~2`
>   - L740 · `dsn~communication-layer-rpc-client-advisory-keeps-pending~1`
>   - L749 · `dsn~communication-layer-rpc-client-invoke-result~2`
>   - L758 · `dsn~communication-layer-rpc-client-invoke-error~2`
>   - L819 · `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`
>   - L828 · `dsn~communication-layer-rpc-client-deadline-clock~1`

## Ownership and return

[`owned_success`](../UPProtocol/Thm/Basics/Ownership.lean#L29) consumes the original handle and
exposes a separate copy. [`owned_failure`](../UPProtocol/Thm/Basics/Ownership.lean#L35) returns the
original address and message. For Zero-Copy, exposure consumes the sender's write authority. Even a
failed completion preserves existing receiver interests.
[`run_safe`](../UPProtocol/Thm/Basics/Ownership.lean#L58) and
[`pending_run_safe`](../UPProtocol/Thm/Basics/Ownership.lean#L190) cover successful single-slot
traces from empty, assuming authenticated principals and tokens.

[`reusable`](../UPProtocol/Spec/Basics/Ownership.lean#L100) requires an idle slot, no queued holds,
no live leases and no pending physical returns. In
[`m11_queue`](../UPProtocol/Examples/Basics.lean#L1643) the queue drains while the lease is still
readable. A new grant fails until the receiver releases it. The other branches isolate a queued hold
and a pending return. [`lease_protects`](../UPProtocol/Thm/Basics/Ownership.lean#L72) gives the
general exclusion. [`failed_reuse`](../UPProtocol/Thm/Basics/Ownership.lean#L152) starts in the
publishing phase with a drained queue.

[`evict_transfers_once`](../UPProtocol/Thm/Basics/Ownership.lean#L206) proves that asynchronous
eviction exchanges one queued hold for a unique pending return under the slot invariants.
[`evict_after_failure_regression`](../UPProtocol/Thm/Basics/Ownership.lean#L244) exercises a failed
send. [`evict_complete_unblocks`](../UPProtocol/Thm/Basics/Ownership.lean#L233) assumes an idle
slot, a single queue entry and no other holds.
[`m11_eviction`](../UPProtocol/Examples/Basics.lean#L1656) checks the matching token when a deferred
lease return also exists. Synchronous discard creates no pending return. For the lease rules see
`basics/ownership.adoc:166–195`. The failed-send rules are in
`up-l1/utransport-zerocopy/overview-slots-and-send.adoc:1018–1043`.

> - `basics/ownership.adoc`
>   - L166 · `req~sdk-owned-frame-held-not-reused~3`
>   - L183 · `req~sdk-owned-frame-held-not-ended~3`
> - `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
>   - L1018 · `req~utransport-zerocopy-send-failure-slot-back~2`
>   - L1031 · `req~utransport-zerocopy-send-failure-no-early-regrant~1`

## Startup memory and runtime entry

### Place storage and calculate capacity

[`Memory.initial`](../UPProtocol/Spec/Basics/Startup.lean#L602) starts empty with the computed byte
ceiling. Supply the origin policy and configured sources as well as the layout.
[`initial_reachable_intake`](../UPProtocol/Thm/Basics/Startup.lean#L407) and
[`initial_reachable_separate`](../UPProtocol/Thm/Basics/Startup.lean#L380) give admitted containing
regions and distinct, disjoint placements for distinct reachable IDs.
[`initial_budget`](../UPProtocol/Thm/Basics/Startup.lean#L399) bounds reserved bytes for every
trace. [`configured_intake_and_separation`](../UPProtocol/Thm/Basics/Startup.lean#L642) exercises
actual placements. For a supplied start,
[`budget_trace`](../UPProtocol/Thm/Basics/Startup.lean#L278) assumes that the initial reservations
fit. See the overlapping reservations in [`Memory`](../UPProtocol/Examples/Basics.lean#L398).

[`sufficient`](../UPProtocol/Spec/Basics/Startup.lean#L576) checks all reservations for physical
integrity, then counts only initialized objects and reservations still able to initialize. Region
intake uses supplied contract bounds, alignment, lifetime and residency evidence. The placement,
origin and intake rules are in
`basics/resources/startup-memory.adoc:88–100,174–196,335–350,400–403`. The capacity test also checks
resource categories, sizes, alignment, a shared 72-byte header and the total byte ceiling.
[`initial_not_coversLoad`](../UPProtocol/Thm/Basics/Startup.lean#L459) shows why a budget alone
fails.

> - `basics/resources/startup-memory.adoc`
>   - L88 · `req~sdk-memory-static~2`
>   - L188 · `req~sdk-memory-within-region~1`
>   - L335 · `req~sdk-memory-region-checked~1`
>   - L348 · `req~sdk-memory-region-resident~1`
> - `basics/resources/startup-capacities.adoc`
>   - L553 · `req~sdk-memory-placement-within-computation~1`
>   - L603 · `def~sdk-memory-capacity-sufficiency~1`
>   - L626 · `req~sdk-memory-queue-depth-computed~2`
>   - L678 · `req~sdk-memory-computed-storage-from-load~2`

Supply a simultaneous peak per setup over its routes.
[`jointLoad`](../UPProtocol/Spec/Basics/Transition.lean#L291) adds the incoming prefix and existing
owners on the same memory, using retained commitments for earlier admissions.
[`jointLoad_perm`](../UPProtocol/Thm/Basics/Transition.lean#L254) shows order independence for
permutations of the incoming list. The fixed layout follows
`basics/resources/startup-capacities.adoc:589–605`. The 2,016-byte example assumes disjoint queued
and retained frames. For the placement ceiling, queue depth, storage calculation and CL1 test, see
`basics/resources/startup-capacities.adoc:553–555,626–628,678–680,693–697`.

In [`Fleet`](../UPProtocol/Examples/Basics.lean#L511),
[`populate`](../UPProtocol/Examples/Basics.lean#L552) requests a region and places each object
through the startup state machine. Four 256-byte frames plus the header round up to 1,104 bytes. Two
such setups need eight frames and one header, or 2,128 bytes after alignment. The smaller layout
fails in both orders, even if the second caller reports zero load for the first owner. The larger
layout admits both.

### Seal and report retained backing

[`ordered_begin`](../UPProtocol/Thm/Basics/Startup.lean#L129) rejects a fresh ordered begin after
sealing starts. [`concurrent_begin`](../UPProtocol/Thm/Basics/Startup.lean#L139) models a racing
begin during sealing. Observation before the placement decision can force refusal. Interrupted
reservations still consume storage. [`report_pending`](../UPProtocol/Thm/Basics/Startup.lean#L151)
withholds linked figures during sealing. Frozen figures stay fixed. A late region can instead
contribute to retained bytes. Their report saturates at the configured cap, including equality.
Finality requires that sealing has begun and no request remains pending, as proved by
[`final_observation`](../UPProtocol/Thm/Basics/Startup.lean#L79).
[`unbounded_forecast`](../UPProtocol/Thm/Basics/Startup.lean#L231) covers a missing forecast factor.

> - `basics/resources/startup-sealing.adoc`
>   - L546 · `req~sdk-memory-sealing-found-refused~1`
>   - L845 · `req~sdk-memory-sealing-unlinked-retained~1`
>   - L928 · `req~sdk-memory-sealing-retained-cap-stated~1`
>   - L941 · `req~sdk-memory-sealing-fixed-figures-reported~1`
>   - L967 · `req~sdk-memory-sealing-retained-final-given~1`

### Obtain runtime handles

1. Register each input and create a setup handle with
   [`Handle.setup`](../UPProtocol/Spec/Basics/Transition.lean#L77). Use
   [`prepareRoute`](../UPProtocol/Spec/Basics/Transition.lean#L180) for a route on its own, or
   [`prepareRouteIn`](../UPProtocol/Spec/Basics/Transition.lean#L167) with the deployment's peers.
   For a transport without routes, use
   [`prepareSetupOnly`](../UPProtocol/Spec/Basics/Transition.lean#L272) with its process and setup
   sites.
2. Use [`startAdmitted`](../UPProtocol/Spec/Basics/Transition.lean#L452) to retain named errors. Its
   optional projection [`startAdmitted?`](../UPProtocol/Spec/Basics/Transition.lean#L469) drops the
   diagnostic. The check covers the schedule, joint backing, prepared inventory, sources and
   composition.
3. Apply [`completeAdmitted`](../UPProtocol/Spec/Basics/Transition.lean#L474) and then
   [`return?`](../UPProtocol/Spec/Basics/Transition.lean#L493).
   [`runtime_handles_admitted`](../UPProtocol/Thm/Basics/Transition.lean#L450) ties every returned
   runtime handle to an owner-bound preparation, sufficient joint backing and the matching report
   order.

The schedule functions [`start?`](../UPProtocol/Spec/Basics/Transition.lean#L222) and
[`scheduleReturn?`](../UPProtocol/Spec/Basics/Transition.lean#L236) yield a schedule and plain
identities. A bare route number cannot establish admission.
[`return_order`](../UPProtocol/Thm/Basics/Transition.lean#L94) requires the relevant sealing cuts to
have completed before checked return. This is a condition on return, with no scheduling or progress
guarantee.

[`admitted_evidence`](../UPProtocol/Thm/Basics/Transition.lean#L424) ties reports and stored loads
to successful inputs.
[`no_report_for_failed_or_later`](../UPProtocol/Thm/Basics/Transition.lean#L652) excludes the failed
input and untaken suffix. [`earlier_reports_survive`](../UPProtocol/Thm/Basics/Transition.lean#L671)
preserves reports from previous entries. Earlier entrants survive a later failure under
`basics/resources/startup-capacities.adoc:291–304`.
[`retired_not_reused`](../UPProtocol/Thm/Basics/Transition.lean#L184) checks registration against a
consumed setup identity. The preview [`summary?`](../UPProtocol/Examples/Basics.lean#L687)
calculates content only. [`emitted_route`](../UPProtocol/Thm/Basics/Transition.lean#L499) ties each
emitted route report to checked preparation in the actual composition. See the reporting table in
`basics/resources/heap-refusals-and-reports.adoc:351–370`.

> - `basics/resources/startup-capacities.adoc`
>   - L291 · `req~sdk-memory-sealed-earlier-survive~1`
>   - L304 · `req~sdk-memory-sealed-entered-not-rolled-back~1`
> - `basics/resources/heap-refusals-and-reports.adoc`
>   - L121 · `req~sdk-heap-undeclared-allocation-refused~1`
>   - L163 · `req~sdk-heap-missing-class-refused~3`
>   - L393 · `req~sdk-heap-startup-report-class~1`

### Reconcile intake and setup disclosures

A named bank supplying static regions counts as a source upon request. A static region provided
directly without a request needs no source record. A heap grant requires the selected origin and a
matching linked history entry.
[`heap_origin_policy_exact`](../UPProtocol/Thm/Basics/Startup.lean#L475) and
[`heap_grant_witness`](../UPProtocol/Thm/Basics/Startup.lean#L539) separate authorization from the
evidence of an actual grant.

[`emitted_source`](../UPProtocol/Thm/Basics/Transition.lean#L600) covers pending and handled
requests. The transport report discloses the selected actor's acquisition and failure-disposition
policies, including their possible outcomes.
[`emitted_grant`](../UPProtocol/Thm/Basics/Transition.lean#L622) relates non-static regions to the
original grant. Its static case assumes a named history witness.
[`prior_checked`](../UPProtocol/Thm/Basics/Transition.lean#L536) and
[`composition_reconciled`](../UPProtocol/Thm/Basics/Transition.lean#L560) include previously entered
owners. A source-only setup does not raise the runtime heap class. The disclosure rules are in
`basics/resources/heap-refusals-and-reports.adoc:592–633`.

> - `basics/resources/startup-memory.adoc`
>   - L174 · `req~sdk-memory-minimal-origin~1`
>   - L400 · `req~sdk-memory-heap-origin~1`
> - `basics/resources/heap-refusals-and-reports.adoc`
>   - L592 · `req~sdk-heap-startup-report-sources~1`
>   - L605 · `req~sdk-heap-startup-report-provider-policy~1`
>   - L618 · `req~sdk-heap-startup-report-source-outcomes~1`
>   - L631 · `req~sdk-heap-startup-report-provider-outcomes~1`

## Heap admission and guarantees

### Check the actual inventory

In [`HeapAdmission`](../UPProtocol/Examples/Basics.lean#L639) both wire directions declare their
class. The maximum uses the active directions, binding and runtime providers.
[`admitted_exact`](../UPProtocol/Thm/Basics/HeapClasses.lean#L177) checks the declared class against
the prepared report. [`undeclared_refused`](../UPProtocol/Thm/Basics/HeapClasses.lean#L724) requires
separate allocation disclosure even when the class maximum agrees.
[`mixed_report`](../UPProtocol/Thm/Basics/HeapClasses.lean#L309) keeps the used Class 2 binding's
permit and exposure details even when Class 3 sets the maximum. A Class 3 provider alone needs no
Class 2 permit.

Every used Class 2 part needs a covering permit.
[`attachment_gap`](../UPProtocol/Thm/Basics/HeapClasses.lean#L244) illustrates the gap in checking
the binding alone. [`unused_no_permit`](../UPProtocol/Thm/Basics/HeapClasses.lean#L218) assumes an
unused site with both direct and shared permits omitted.
[`all_supplied_permits_valid`](../UPProtocol/Thm/Basics/HeapClasses.lean#L924) includes unused sites
too. [`withEncoderPermit`](../UPProtocol/Examples/Basics.lean#L1563) contrasts a binding permit with
one scoped to the encoder. See the refusal cases in
`basics/resources/heap-refusals-and-reports.adoc:163–172`.

> - `basics/resources/heap-classes-and-permits.adoc`
>   - L533 · `req~sdk-heap-route-class-checked~2`
>   - L738 · `req~sdk-heap-class2-permit~2`
> - `basics/resources/heap-refusals-and-reports.adoc`
>   - L449 · `req~sdk-heap-startup-report-class2-permit~3`

Bind the exact build, patch, configuration, dependencies, allocator and domain to the permit.
[`configured_bounds`](../UPProtocol/Thm/Basics/Permits.lean#L32) uses derived live and peak bytes in
the fixed-unit model. Measurement alone is insufficient under
`basics/resources/heap-classes-and-permits.adoc:868–870`.
[`shared_combined`](../UPProtocol/Thm/Basics/Permits.lean#L80) checks combined demand and
[`shared_reconciled`](../UPProtocol/Thm/Basics/HeapClasses.lean#L946) checks agreement among
participants. In direct and shared scopes retain the actual operation tag on each path. Use
`.allocation`, `.ending` or `.both`. The contract projection
[`Scope.contracts`](../UPProtocol/Spec/Basics/Permits.lean#L190) drops the tags.
[`permitted_inventory`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1298) and
[`grant_operation`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1111) connect grants to the tagged
inventory. [`admitted_grant`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1130) checks a successful
reservation against an admitted acquisition or recovery row for the whole part or the matching
trigger.

> - `basics/resources/heap-classes-and-permits.adoc`
>   - L790 · `req~sdk-heap-class2-permit-operations~2`
>   - L803 · `req~sdk-heap-class2-permit-domain~2`
>   - L868 · `req~sdk-heap-class2-permit-envelope-no-count-only~2`

### Resolve a guarantee at its own scope

The four properties cover cleanup, acquisition without waiting, release without waiting and
recoverable exhaustion. Track each by actor, scope and property.
[`candidates`](../UPProtocol/Spec/Basics/HeapClasses.lean#L755) includes inventory keys as well as
requested ones. Demand stays exact in
[`keyRequired`](../UPProtocol/Spec/Basics/HeapClasses.lean#L762). Reviewed mechanisms on requests
and scoped records use [`CoverageScope.covers`](../UPProtocol/Spec/Basics/HeapClasses.lean#L313).
Whole-part evidence can reach matching triggers and decoded destruction for the same actor and
property. Startup stays separate. Each target must satisfy its own operation and policy checks.
[`keyMechanism`](../UPProtocol/Spec/Basics/HeapClasses.lean#L813) prefers evidence needing no ID,
then the lowest verified ID. In the Resolution examples,
[`sameDeployedEvidence`](../UPProtocol/Thm/Basics/Transition.lean#L1676) compares the complete
emitted reports before and after moving evidence to scoped records.
[`safeWhole`](../UPProtocol/Thm/Basics/Transition.lean#L1690) checks that narrower rows are
established and that their admission follows the separate demand.
[`keyedRefusals`](../UPProtocol/Thm/Basics/Transition.lean#L1703) compares the exact failing keys
and checks the diagnostic flags in both representations. See
`basics/resources/resource-guarantees.adoc:33–51,392–409,497–501`.

An unknown wait capability can coexist with a known deadline. An unsupported operation has an
inapplicable wait flag.
[`setup_acquisition_evidence`](../UPProtocol/Thm/Basics/HeapClasses.lean#L424) and
[`setup_allocation_recovery`](../UPProtocol/Thm/Basics/HeapClasses.lean#L418) include applicable
allocations during failure disposition. Use
[`setupSupports`](../UPProtocol/Spec/Basics/HeapClasses.lean#L648) with separate acquisition and
disposition paths. In each list, distinguish allocations, endings and mixed operations. A
release-only dependency does not create an acquisition. A waiting provider-wide policy can defeat an
otherwise immediate acquisition. Covered cleanup must exclude abnormal termination and process exit
on exhaustion for every allocation it reaches. Cleanup alone specifies no particular refusal code.
See `basics/resources/resource-guarantees.adoc:190–221,348–379`. An isolated release service
requires immediate handoff, continuing charge and all six isolation checks.
[`services_release_only`](../UPProtocol/Thm/Basics/HeapClasses.lean#L571) limits its scope.

> - `basics/resources/resource-guarantees.adoc`
>   - L166 · `def~sdk-guarantee-pending-cleanup-isolation~1`
>   - L176 · `req~sdk-guarantee-four-kinds~1`
>   - L190 · `req~sdk-guarantee-panic-free-cleanup-no-panic~1`
>   - L204 · `req~sdk-guarantee-panic-free-cleanup-no-abort~1`
>   - L376 · `req~sdk-guarantee-recoverable-exhaustion-no-process-end~1`
>   - L392 · `req~sdk-guarantee-scope-separation~1`
>   - L497 · `req~sdk-guarantee-deployed-scope~1`
> - `basics/resources/heap-policies.adoc`
>   - L31 · `def~sdk-heap-policy-evidence-state~1`

[`absent_establishes_destruction`](../UPProtocol/Thm/Basics/HeapClasses.lean#L360) grants cleanup
and non-waiting release for decoded destruction when teardown is affirmatively absent.
[`absent_limits`](../UPProtocol/Thm/Basics/HeapClasses.lean#L351) confines that inference to these
properties. In [`separateReturn`](../UPProtocol/Examples/Basics.lean#L867) a waiting independent
frame return is still checked at its own trigger. Keep independent returns in
`Entry.independentEndings`, nested teardown operations in `Entry.endings` and direct allocations in
`Entry.teardownPaths`. Tag the independent return at trigger 32 as `.ending`. Each direct path
carries the destructor policy and its trigger, allocator, domain and contract. Exclude direct
allocation explicitly when setting `Entry.teardownAllocates` to false, including for an active
decoder with unknown code.

Actual nonallocating code can still wait.
[`nonallocating_part`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1156) checks whole-decoder cleanup
and release without an invented trigger.
[`destruction_allocations`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1169) requires direct or
nested allocation evidence for decoded acquisition or recovery.
[`admitted_direct`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1234) checks the direct policy under
an admitted whole-part acquisition or recovery row.
[`whole_covers_destruction`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1190) carries a supported
whole-decoder check to applicable destruction with the same mechanism and reviewed code.
[`direct_report`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1260) and
[`direct_permit_and_exposure`](../UPProtocol/Thm/Basics/HeapClasses.lean#L1342) cover
classification, permit disclosure and adverse outcomes. The absence rule is in
`basics/resources/resource-guarantees.adoc:420–455`.

> - `basics/resources/resource-guarantees.adoc`
>   - L420 · `req~sdk-guarantee-destructor-establishment~1`
>   - L440 · `req~sdk-guarantee-destructor-nonwaiting-release~1`
>   - L453 · `req~sdk-guarantee-destructor-nothing-else~1`

### Read the report or refusal

For a prepared standalone route, [`scope_status`](../UPProtocol/Thm/Basics/HeapClasses.lean#L646),
[`scope_sound`](../UPProtocol/Thm/Basics/HeapClasses.lean#L651) and
[`scope_unique`](../UPProtocol/Thm/Basics/HeapClasses.lean#L659) give exactly one row per active
key. [`row_flags`](../UPProtocol/Thm/Basics/HeapClasses.lean#L673) makes admission depend on demand,
establishment and successful setup. Evidence alone can yield an established but unrequested row.
[`startupReportIn`](../UPProtocol/Spec/Basics/HeapClasses.lean#L1055) computes the content for given
peers. [`required_row_in`](../UPProtocol/Thm/Basics/HeapClasses.lean#L696) covers its required rows.
[`emitted_required`](../UPProtocol/Thm/Basics/Transition.lean#L508) proves establishment and
admission for each required row in a checked emission. The reporting rule is in
`basics/resources/heap-refusals-and-reports.adoc:657–659`.

[`conflict_exact`](../UPProtocol/Thm/Basics/HeapClasses.lean#L539) identifies a required property
without evidence as a named conflict.
[`refused_route_unchanged`](../UPProtocol/Thm/Basics/Transition.lean#L190) preserves the fleet. When
schedule preparation succeeds and heap preparation fails,
[`prepareRoute_refusal_diagnostic`](../UPProtocol/Thm/Basics/Transition.lean#L209) retains the route
and failing keys with `(required, established, admitted) = (true, false, false)`. The walkthrough
compares two such preparation paths, one missing a permit and one lacking a required guarantee. Only
the latter has a failing guarantee row. Compare the scope and refusal rules in
`basics/resources/resource-guarantees.adoc:55–78,513–539`.

> - `basics/resources/resource-guarantees.adoc`
>   - L63 · `def~sdk-guarantee-scope-status~3`
>   - L513 · `req~sdk-guarantee-setup-refusal-status~4`
>   - L526 · `def~sdk-guarantee-refusal-record~1`
>   - L537 · `req~sdk-guarantee-setup-refusal-diagnostic~1`
> - `basics/resources/heap-refusals-and-reports.adoc`
>   - L657 · `req~sdk-heap-startup-report-guarantee-status~3`

### Check the process fault domain separately

The report distinguishes exposure to process loss from known allocation failures under
`basics/resources/heap-refusals-and-reports.adoc:514–534`. A process survival claim covers the
route's used parts and setup sites and must resolve every explicitly included actor.
[`survivesIn`](../UPProtocol/Spec/Basics/HeapClasses.lean#L609) checks peers in the same process.
[`peersFor`](../UPProtocol/Spec/Basics/Transition.lean#L321) keeps other owners even when route
numbers coincide. Include simultaneous and earlier owners, including route-free setups. Provider
policies matter even without allocation.
[`survival_refused`](../UPProtocol/Thm/Basics/HeapClasses.lean#L762) identifies a failed required
claim and the exposures on a standalone route.
[`survival_in_covers_coresidents`](../UPProtocol/Thm/Basics/HeapClasses.lean#L830) addresses the
claimed peer's operations. [`report_survival_in`](../UPProtocol/Thm/Basics/HeapClasses.lean#L891)
ties the result to the composition supplied to preparation.
[`extended`](../UPProtocol/Examples/Basics.lean#L818) exercises safe, adverse, missing and
local-only cases for a second decoder. The test scenarios are CP2 in
`basics/resources/heap-classes-and-permits.adoc:959–968` and SG1 in
`basics/resources/resource-guarantees.adoc:556–562`. The distinction from local recovery is stated
in `basics/resources/resource-guarantees.adoc:25`.

> - `basics/resources/heap-refusals-and-reports.adoc`
>   - L514 · `req~sdk-heap-startup-report-class2-exposure~2`
>   - L527 · `req~sdk-heap-startup-report-class2-exposure-apart~2`

## Follow a charge through resize and release

[`Accounting`](../UPProtocol/Examples/Basics.lean#L976) follows each trace within a route book.
[`run_issued`](../UPProtocol/Thm/Basics/Ledger.lean#L522) ties held charges to grants.
[`no_fallback`](../UPProtocol/Thm/Basics/Ledger.lean#L235) covers an initially eligible reservation
denied by the provider, followed by any finite suffix in that book. A different allocator cannot
rescue the same operation ID. [`Book.hold?`](../UPProtocol/Spec/Basics/Ledger.lean#L433) recovers
the current record for the owner of a live, non-deferred ticket.
[`operateIn`](../UPProtocol/Spec/Basics/Ledger.lean#L447) checks that record. The single-hold
operation assumes a live grant. A move changes the revision and leaves one final disposition due
under `basics/resources/memory-provider-usage.adoc:757–759`.
[`stale_refused`](../UPProtocol/Thm/Basics/Ledger.lean#L661) and
[`operate_in_records`](../UPProtocol/Thm/Basics/Ledger.lean#L792) cover the book checks. A fresh
operation may retry a refused release. See
[`ledger_staleRefused`](../UPProtocol/Examples/Basics.lean#L1366),
[`ledger_currentAccepted`](../UPProtocol/Examples/Basics.lean#L1380) and
[`ledger_spentRemembered`](../UPProtocol/Examples/Basics.lean#L1395).

> - `basics/resources/memory-providers.adoc`
>   - L95 · `req~sdk-owned-frame-provider-selection~1`
> - `basics/resources/memory-provider-usage.adoc`
>   - L251 · `req~sdk-owned-frame-provider-ownership~1`
>   - L276 · `req~sdk-owned-frame-provider-ownership-at-most-once~1`
> - `basics/resources/memory-provider-refusals.adoc`
>   - L270 · `req~sdk-owned-frame-provider-refusal-keeps-held~1`

[`resizeContents_prefix_and_init`](../UPProtocol/Thm/Basics/Ledger.lean#L408) preserves the leading
bytes and indexes the initializer from zero within the extension.
[`resize_then_refusal`](../UPProtocol/Thm/Basics/Ledger.lean#L445) keeps the updated bytes in
`Hold.contents` on a later provider refusal. A zero resize needs explicit contract support in
`CallEvidence.zeroResizeSupported`.
[`zero_resize_unsupported_refused`](../UPProtocol/Thm/Basics/Ledger.lean#L557) covers the precheck
and [`zero_resize_supported_continues_hold`](../UPProtocol/Thm/Basics/Ledger.lean#L571) preserves
one live charge with empty contents after success. That charge still requires final disposition. The
contract rule is in `basics/resources/memory-providers.adoc:821–823`. For initialization,
preservation on refusal and the success cases, see
`basics/resources/memory-provider-usage.adoc:652–654,796–798,869`.

> - `basics/resources/memory-providers.adoc`
>   - L821 · `req~sdk-owned-frame-provider-contract-size-zero~1`
> - `basics/resources/memory-provider-usage.adoc`
>   - L652 · `req~sdk-owned-frame-provider-hands-initialization~3`
>   - L757 · `req~sdk-owned-frame-provider-resize-replaces~1`
>   - L796 · `req~sdk-owned-frame-provider-refused-resize-contents-kept~1`

[`Scope.canAllocate`](../UPProtocol/Spec/Basics/Permits.lean#L194) and
[`Scope.canEnd`](../UPProtocol/Spec/Basics/Permits.lean#L198) distinguish the two authorities for
operations in `Scope.paths`. Reservations and resizes need allocation permission. Release and
deferral need ending permission and use the grant path by default. For a different ending trigger,
bind the original ticket and listed path in
[`EndingTarget`](../UPProtocol/Spec/Basics/Ledger.lean#L201). Supply a fresh operation, current
owner, revision and ending evidence in [`EndingCall`](../UPProtocol/Spec/Basics/Ledger.lean#L209).
Use its [`EndingCall.attempt`](../UPProtocol/Spec/Basics/Ledger.lean#L340) with the checked hold, or
supply the call on `.release` or `.defer`. The allocator, domain and contract ID must agree.
[`ending_call_checked`](../UPProtocol/Thm/Basics/Ledger.lean#L87) and
[`release_operation`](../UPProtocol/Thm/Basics/Ledger.lean#L100) cover these checks. Pending units
remain charged until matching completion under the original ticket.
[`finish_once`](../UPProtocol/Thm/Basics/Ledger.lean#L384) and the three branches of
[`splitLedger`](../UPProtocol/Thm/Basics/Transition.lean#L1566) illustrate the disposition boundary.
In the Triggers example, the ticket issued at trigger 51 uses the explicit ending at trigger 31 for
immediate, deferred and checked release.
[`splitRefusals`](../UPProtocol/Thm/Basics/Transition.lean#L1590) rejects implicit release on the
allocation-only path and altered tickets, paths, callers, revisions and evidence. Physical
completion is an observation. These proofs assume truthful deployment evidence and give no
scheduling or provider availability guarantee.

> - `basics/resources/resource-guarantees.adoc`
>   - L248 · `req~sdk-guarantee-nonwaiting-release-pending-charged~1`
