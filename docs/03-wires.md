# 03 · From a physical frame to a delivered value

This chapter of the model targets the sealed Stage 5 `up-spec` tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`.
The [model](../UPProtocol/Spec/Wires.lean), [proofs](../UPProtocol/Thm/Wires.lean) and
[scenarios](../UPProtocol/Examples/Wires.lean) target Lean 4.36.0.
The examples use the neutral wire model. Sections marked Rust describe the separate profile
contract. Source paths start at `up-l1/wires/` unless given in full. Requirement names are
the sealed `oft-sid` values.

## Follow a request

1. Fix a receiver plan for the method. [Identity](../UPProtocol/Spec/Wires/Identity.lean)
   checks the route fields, local declarations and independently configured authorities.
   If the source or applicable fixed sink has empty authority, both roles must agree on the
   canonical locality. Explicit `none` means the empty name. A missing declaration is an error.
   `enable` checks the receiver even with no senders. A shared receiver fault names the route
   and role and lists every affected sender in declaration order, possibly none. A local
   relation fault names just that sender. The Rust profile retains the role, origin and list
   (`receiving_affected_exact`). Validate again after a plan change.
2. Give the receiver the actual source after envelope, metadata and peer admission. A reply
   also needs a current method, request and generation tie. On applicable routes the raw
   five-field comparison precedes clocks, payload inspection, locality substitution and ID
   derivation. An explicit source bypasses that comparison only without an empty fixed sink.
   The shared [screen](../UPProtocol/Spec/Wires/Rpc.lean) delays later computations.
   Its trace records the common gates entered. Failure at membership yields just `[membership]`.
3. Use [Serialized.receiveValueChecked](../UPProtocol/Spec/Wires/Serialized.lean) or
   [Native.assess](../UPProtocol/Spec/Wires/Native.lean). Absence and wrong identifiers mean
   `unprotected`. A present empty payload bearing the right identifier reaches either
   serialized corruption or native shape refusal after earlier admission succeeds.
   Keep `Charge.cause` for the exact diagnosis. Post each delta only once. Wire, replay,
   echo and status failures share `Charge.counter = .e2e` (`e2e_causes_share_total`).
   A delta transfers the frame to deferred return. Credit stays charged until return completes.

   A response key omits service identity. Two services at method 257 share a key only when
   kind, sink and locality also agree. Changing `explicitNone` to `zone.example` changes the
   key. With `Rpc.post` into one `Rpc.Counters` store, `shared_key_merges` requires full
   key equality and `counts p.key .membership + 2 < 2^32 - 1` for an increase of two.
   Use `Rpc.postTo` with the **tied plan** and a plan-indexed `Rpc.Ledger` to isolate
   distinct plans even when their keys match (`post_to_isolated`). A charge alone cannot
   identify the service.
4. The route selects a 32-byte topic or notification header or a 48-byte RPC method header
   (`req~wire-e2e-header-format-method~1`). Length covers the complete physical extent
   (`req~wire-e2e-common-length-value~1`).
   Verify framing and CRC, then numerical declaration, then derived identity. Consult the
   sender policy only after those checks. A matching 32-bit SHA-256 prefix and a valid CRC
   provide no authentication. See [the ID proofs](../UPProtocol/Thm/Wires/Identity.lean)
   and [the CRC proofs](../UPProtocol/Thm/Wires/Profile.lean).
5. Retain the returned table on every outcome. In the `SerializedCases` sequence 4,6,5,5,
   counter 4 establishes the floor. Counter 6 opens a hole at 5 even if inner decoding fails.
   The first late request at 5 fills it despite an inner error. The second is a repeat.
   A topic fills the hole and refuses late delivery. The
   [replay proof](../UPProtocol/Thm/Wires/Slots.lean) excludes redelivery within one epoch.
   A displaced non-strict incarnation can be adopted again.

See `up-l1/wires/e2e-profile-v1/sender-membership.adoc`
(`req~wire-e2e-data-id-membership-exact~1`) and `up-l1/wires/e2e/replay-window.adoc`
(`req~wire-e2e-window-repeat-refused~1`).

**Rust transport boundary.** A typed origin uses the writing wire's identifier
(`ProfileHandle.acceptsSend`). Raw forwarding uses `acceptsForward` and bypasses typed
decoding. On typed receive, `checkTypedMetadata` stops at the first failed check in order
of format, required fields, presence, route and filter. The same frame then passes the
applicable response tie, raw membership and time checks. For protected traffic, absence
or wrong encoding exits as unprotected before the wire sees the frame. A plain failed
response exits on status before the absence and encoding checks. Only a surviving frame
passes through extent checks and any native preflight to the decoder.

## Read an RPC result

The neutral `Serialized.receiveReply` and `Native.receiveReply` return updated tenure
state. The client has no replay slot. Read the accepted outcome separately from any refusal.

**Rust correlation.** `receiveReplyArbitrated` and the native `transition` use a
`ResponseTie` with the observed tenure, send state and peer evidence. A failed tie returns
one `tieDebit` for `postTie` and leaves the call unchanged. An ended or reused slot counts
once as late. No frame gate or frame debit follows (`serialized_failed_tie`,
`failed_tie_zero_reads`, `late_count_once`).

| Accepted outcome | Effect on the call | Application value |
| --- | --- | --- |
| Value | Complete successfully | Decoded value or checked native Value label |
| Ordinary error | Complete with protected status and optional detail | None |
| Final rejection | Complete with Aborted and the refusal kind | None |
| Advisory | Keep open and retain the latest kind | None |

An ordinary Aborted error remains distinct from final rejection. A refused frame can record
a cause without completing the call. For frames reaching the wire, the sequential checks in
`req~ssr-e2e-client-refusal-named~3` first reject corrupt framing, CRC or tuple, then an
undeclared data ID, then identity mismatch. Next come the echoes in order of Source ID
(`misaddressed`), incarnation (`stale`) and counter (`wrong call`). Only then can a numeric
outer status mismatch win. The profile's `first_reply_refusal` covers `checkReply` after
setup, source binding and the physical ceiling check. `client_echo_precedes_status_mismatch`
covers just `checkEcho`.

On construction, `replyHeader` first returns `SendError.extent` for Length ≥ `2^32`.
`SendError.fieldOutOfRange` names one of seven `HeaderField` cases. The first four are
`serverDataID`, `clientSourceID`, `counter` and `incarnation`. `Reply.checkFields` calls
`checkResponseFields` for `result`, `status` and `refusalKind`, including illegal tuple
combinations. All refusals precede narrowing (`req~wire-e2e-common-refusal-by-name~1`,
`check_response_fields_iff` and the `headerError` examples). The fixed method prefix
occupies 40 bytes before the eight CRC bytes (`reply_header_length`).

Supply a tied arrival or an idle timer to `Rpc.step`. A terminal arrival at the deadline wins.
A still-pending call stays open at equality. The timer closes an open, unclaimed call strictly
after its deadline or on a failed wall read. It reports the latest advisory first, then the
latest ordinary refusal, then bare deadline expiry. Threading the closed state
prevents a second completion. The [client and server proofs](../UPProtocol/Thm/Wires/Rpc.lean)
include this boundary and the server's separate finality argument under a fixed-policy
history. See `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc`
(`req~ssr-e2e-final-completes-kind-named~1`).

## Storage, protection and decoding

In v0.11.2, `Identity.structured` walks the nested layout. Each field fits and aligns
within its parent. Ordered sibling ranges cannot overlap. Union alternatives must
agree on their footprint. `emitNative` clears padding and clears the entire image on
refusal. The platform descriptor accepts negotiated contract zero or private native
encoding. Registry assignment 2 cannot select a native layout.
[Copy isolation](../UPProtocol/Spec/Profile/Wires/Native.lean) checks the enclosing
backing and payload allocation. `chargeChecked` binds the debit to one complete
arrival. `postChecked` scopes a frame's base and generation to its route. For a null
base, the receiver must also supply a fresh route-local `arrivalId` for each arrival
and reuse that ordinal for repeated reports of the same refusal.


Use a common `Rpc.Deployment` with one entry per distinct serialized composition and the actual
native assignment. Duplicate IDs disable the registry. F0E2 is illustrative fixture data.
The normative native profile is `e2e-native-v1`. The
[native proofs](../UPProtocol/Thm/Wires/Native.lean) relate released, ordered CRC spans to the
readable fields of a supplied layout. Setup is generic over a
[`NativeProfile`](../UPProtocol/Spec/Wires/Native.lean#L279), a name and a protected-extent cap.
[`setupFor`](../UPProtocol/Spec/Wires/Native.lean#L325) refuses a protected extent above the
profile's ceiling: its cap clamped to `wireU32Max = 2^32 - 1`, the largest 32-bit `Length`.
The release must name the selected profile. `setup` is `setupFor NativeProfile.v1`
([`setupFor_v1_eq_setup`](../UPProtocol/Thm/Wires/Native.lean#L56)), so the 8192-byte cap of
`NativeProfile.v1` applies to protected native extents.
[`setupFor_extent_bounded`](../UPProtocol/Thm/Wires/Native.lean#L90) bounds every accepted
protected extent by both the cap and `wireU32Max` for any caller profile, and
[`setupFor_clamps_above_u32_max`](../UPProtocol/Thm/Wires/Native.lean#L79) shows that a larger cap
behaves exactly as `wireU32Max`. In
[`setupFor_custom_profile_witness`](../UPProtocol/Thm/Wires/Native.lean#L287) a 64 KiB profile accepts
`E = 65536`, which `v1` refuses, and a `2^40` profile still refuses `E = 2^32`. The route-level
[`checkedProtectedExtentFor`](../UPProtocol/Spec/Profile/Transport/Routes.lean#L371) has the same
ceiling. A profile other than `v1` needs its own normative wire and residual-error record.
For a response, physical size selects Value or header only. If both extents equal 48,
only a zero result and zero status select Value. Writer checks apply on the Value branch.
SB03 has one readable `u8` at offset zero. Its span record is complete at both sizes.
With alignment 64 and header 48, `N = 8128` gives `E = 8192` and passes. `N = 8192` gives
`E = 8256` and fails setup with `.extent` even though only one field byte enters the CRC.

For a typed read use [Native.borrow](../UPProtocol/Spec/Wires/Lease.lean) once. Retain
the timed report and any call or replay update even when there is no view. A reply uses
the live call's wall deadline and an independent monotonic operation bound.

* Direct access requires exclusive tenure and a known writer at least as strong as the
  reader. On a bilateral route the reader and service levels must match. Neutral SL8
  admits writer/reader/service levels 3/2/2. For bilateral copy set `copyService` to
  `some (readerLevel, serviceLevel)` with equal levels. Use `none` for direct or one-way copy.
* Setup reserves an aligned, non-null private copy destination large enough for the full
  Value and requires a mechanism safe under racing writes. Each arrival checks disjointness
  from the source allocation. Copy access can tolerate a nonexclusive source.
* A plain writer refusal carries one `Report.plainWriter` debit keyed by `Agreement.route`,
  even for concurrent identity and ABI faults (`borrow_writer_debit_once`). A protected
  refusal uses `Report.charge` when chargeable. Consume only the applicable delta.
* Reads require the current source base, backing address, generation, path and live owner.
  Deferred release revokes reads immediately. A subsequent completion returns the frame once
  (`deferred_return_once`). See the [lease proofs](../UPProtocol/Thm/Wires/Lease.lean)
  and `req~wire-native-view-lifetime~2`.

**Rust setup.** `setupNativeProfile` checks the minimum level across the service and all
capable writers. An unknown level rules out direct access. Direct trust must agree with
the port policy. Zero-size and union types require the Rust-only domain. Unknown
direction or any bilateral declaration requires the reader and every capable writer port
to match the known service level (`setup_two_way_all_ports`).

### Serialized sizes and identifiers

A composition sets the header-inclusive ceiling `P_max` (`maxExtent`) and the route payload
bound `B` (`routeBound`). The success codec has a grammar limit (`grammarMax`) and a declared
writer maximum (`maximum`). A finite writer maximum `M` gives `declaredMaxLength = M + H`.
Raw bytes have no finite maximum. Unrestricted counted bytes reach `4 + (2^32 - 1)`, or
4,294,967,299 octets (`counted_maximum_attained`). Adding the 48-byte method header gives
4,294,967,347, so setup reports `.lengthFieldOverflow`. The examples use
`bytesContractUpTo counted 19948` for a 20,000-byte request and a zero-byte value limit
for the 52-byte minimum. Both keep the counted grammar limit. See `fullCount` and
`smallCount` in the [serialized proofs](../UPProtocol/Thm/Wires/Serialized.lean)
(`req~ssr-e2e-max-length-stated~3`, `req~ssr-e2e-serialized-maximum-setup-refused~1`).

The reader uses `effectiveMaxInput`, preferring an explicit evolved-writer `maxInput` over
the local writer maximum, then falling back to the grammar limit. `admittedInputMax` and
the send reservation (`attainableOutputMax`) clamp their respective branch bounds to
`outerCeiling = min(2^32 - 1, P_max, B)`. Both are conservative model bounds. In `sparseSend`
the two possible lengths are 49 and 51. A reservation of 50 permits only the shorter one.
In `evolvedAt` the writer reserves 60 bytes. A 61-byte route bound rejects the evolved
64-byte frame as `.encoding`. Increasing the bound to 64 admits it.

The success branch alone suffices for non-response routes (`admitted_input_success_only`).
Responses take the maximum over success, error detail and refusal detail
(`admitted_input_covers_branches`). `emit_reply_fits_reservation` bounds successful sends,
including this [57-byte error detail example](../UPProtocol/Thm/Wires/Serialized.lean#L1059-L1061).
`check_reply_ok_bounded` and `reply_extent_fits_admitted` bound accepted replies.

`setupCheck` runs `structuralCheck` before `policyCheck`. The first checks the registry,
arithmetic, Length capacity, composition maximum and route minimum. The second requires
the same deployment and its registered ceiling (`operational_ceiling_unique`).
`Contract.checked` binds the codec to its exact encoding, grammar and version. The outer
agreement covers success and both detail choices (`setup_binds_grammar`). The model supports
agreed private-use descriptors only. It lacks registry or contract evidence for other
origins. Reserved and out-of-range identifiers fail. `deployment_private_exclusive` keeps
inner and detail IDs separate from native and outer IDs and prevents conflicting formats
or versions (`deployment_private_version_unique`).
`xcdrIdentifierValid` requires a pre-existing assignment of the exact XCDR2 version in
the deployment or standalone list (`xcdr_identifier_agreed`,
`req~wire-xcdr2-identifier-not-other-format~2`).

The supplied adapters use raw or counted bytes and
[XCDR2](../UPProtocol/Spec/Wires/Xcdr.lean). The latter aligns each field and array to its
element primitive width capped at 4 (`req~wire-xcdr2-alignment~2`, `alignment_start_multiple`,
`alignment_array_uses_element`), uses declared writer alternatives with unique body lengths per
distinct field list, validates Booleans even for skipped fields, and supplies defaults for an
absent suffix only on a successful decode after all six byte checks and declared allocations
(`req~wire-xcdr2-fewer-fields-defaulted~3`, `fewer_fields_defaulted_on_success`). Padding can
make different body lengths yield the same total size. See the
[evolution proofs](../UPProtocol/Thm/Wires/Xcdr.lean).

Once setup and source binding pass, `checkReply` rejects physical oversize as `.encoding`.
Within the ceiling, a forbidden body is corrupt at both 49 and 57 bytes and charges `.e2e`
(`forbidden_body_corrupt`). Integrity precedes numerical identity, echo, status and the
selected grammar (`integrity_precedes`, `identity_precedes_echo`, `echo_precedes_grammar`).
A malformed or overlong body in a permitted row yields `.invalidInput`. A declared
allocation failure maps to ResourceExhausted.
An error after reservation consumes the counter. An inner refusal after replay commit
preserves that commit. The [serialized proofs](../UPProtocol/Thm/Wires/Serialized.lean)
cover these boundaries. See `up-l1/wires/e2e/headers-and-records.adoc`
(`req~wire-e2e-serialized-distinct-encoding-id~1`).

## Protobuf wire format

Protobuf is one serialized wire format among peers. It is registered under payload encoding
identifier 2. The [model](../UPProtocol/Spec/Wires/Protobuf.lean) instantiates the neutral hooks
`Basics.StatusCodec` and `Basics.Rpc.Codec`; `UPProtocol.Basics` never names it. Its
[proofs](../UPProtocol/Thm/Wires/Protobuf.lean) and the execution-level statements in
[`Thm/Profile/Execution/Protobuf.lean`](../UPProtocol/Thm/Profile/Execution/Protobuf.lean)
restate the Protobuf-bound behavior that the neutral chapters state for any codec.

### UUIDs and the URI descriptor

[`uuid_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L90) covers standalone UUID bytes.

The caller chooses the URI descriptor before reading bytes.
[`descriptor_ambiguity`](../UPProtocol/Thm/Wires/Protobuf.lean#L103) gives one byte list with two
distinct successful interpretations. Trial decoding cannot select the generation. A separate rule
applies to conversion. The packed adapter needs all four ancestor tags, including a present
authority, even if empty. A packed identifier with a zero instance half retains zero. See
[`packed_present`](../UPProtocol/Thm/Wires/Protobuf.lean#L697) and the finite
[`ancestor_stage5_vectors`](../UPProtocol/Thm/Wires/Protobuf.lean#L683).
[`m10_twoMeanings`](../UPProtocol/Examples/Wires.lean#L2317) also drops the empty authority tag and
checks refusal. For the current descriptor,
[`uri_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L332) assumes the UTF-8 authority length fits
a signed 32-bit length.

> - `basics/uri.adoc`
>   - L220 · `dsn~uri-schema-generation-no-trial~1`
>   - L295 · `dsn~uri-schema-generation-no-default~3`

### Write and read a message

[`Encoding`](../UPProtocol/Examples/Wires.lean#L2141) exercises nested UUIDs, both endpoints,
negative enum values, present zero fields and empty strings. Use
[`toDecoded`](../UPProtocol/Spec/Wires/Protobuf.lean#L636) for typed headers. The checked
writers [`writeAttributes?`](../UPProtocol/Spec/Wires/Protobuf.lean#L608) and
[`writeMessage?`](../UPProtocol/Spec/Wires/Protobuf.lean#L623) pair with
[`uattributes?`](../UPProtocol/Spec/Wires/Protobuf.lean#L549) and
[`umessage?`](../UPProtocol/Spec/Wires/Protobuf.lean#L579). Successful current-descriptor writes read
back exactly by [`writeAttributes_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L1102) and
[`writeMessage_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L1173). The writers check the sizes
of length-delimited fields. In a message, missing or empty attributes decode to the default record.
An absent payload remains distinct from present empty bytes, and an omitted TTL and explicit zero
have the same wire-level meaning; see [absence in a typed message](01-basics.md#absence-in-a-typed-message). The field layouts are in
`up-core-api/uprotocol/v1/uattributes.proto:29–73` and
`up-core-api/uprotocol/v1/umessage.proto:27–35`.

> - `basics/uattributes.adoc`
>   - L63 · `req~uattributes-data-model-proto-write~2`
>   - L72 · `req~uattributes-data-model-proto-read~2`
> - `basics/umessage.adoc`
>   - L69 · `req~umessage-data-model-proto-write~1`
>   - L78 · `req~umessage-data-model-proto-read~1`

[`unknown_fields_and_groups_skipped`](../UPProtocol/Thm/Wires/Protobuf.lean#L595) is a collection of
examples for `uuid?`, `uri?`, `batch?`, `status?`, `anyValid`, `uattributes?` and `umessage?`. The
reader checks field keys, varints, block lengths, group nesting and UTF-8 where a string is
expected. [`any_key_bound`](../UPProtocol/Thm/Wires/Protobuf.lean#L242) rejects an `Any` envelope
whose decoded first key fails the field-number check.
[`readU64_bound`](../UPProtocol/Thm/Wires/Protobuf.lean#L249) and
[`readBlock_bound`](../UPProtocol/Thm/Wires/Protobuf.lean#L255) give numeric bounds at successful
reads. [`protoAny_controls`](../UPProtocol/Examples/Wires.lean#L2304) and
[`protoAny_overflows`](../UPProtocol/Examples/Wires.lean#L2295) check the largest valid field
number and unsigned varint alongside the first overflows.

An earlier out-of-range value cannot be repaired by overwriting it.
[`repeated_widths`](../UPProtocol/Thm/Wires/Protobuf.lean#L229) shows what would go wrong with a
merge-first reader. [`mergeUUri_rejects_bad_fragment`](../UPProtocol/Thm/Wires/Protobuf.lean#L287)
covers the URI fragment list.
[`umessage_rejects_overwidth_encoding`](../UPProtocol/Thm/Wires/Protobuf.lean#L1997) covers tag 12.
[`umessage_rejects_overwidth_endpoint`](../UPProtocol/Thm/Wires/Protobuf.lean#L2050) covers a known
numeric URI field inside either source or sink. Both results assume the specified prefixes parse and
the relevant keys, blocks and offending varint decode. The suffix can be arbitrary.
[`umessage_fragments_reject_bad_attr`](../UPProtocol/Thm/Wires/Protobuf.lean#L2127) covers an
attribute fragment that fails for every accumulator, following framed attribute fragments.
[`umessage_fragment_width_rejected`](../UPProtocol/Thm/Wires/Protobuf.lean#L638) and
[`m11_mergeBoundary_bytes`](../UPProtocol/Examples/Wires.lean#L2326) are finite controls. The latter
shows failure of the enclosing byte read. Its neutral counterpart
[`m11_mergeBoundary`](../UPProtocol/Examples/Basics.lean#L1211) shows raw submission rejection.

> - `basics/uattributes.adoc`
>   - L81 · `req~uattributes-data-model-proto-read-width~2`
> - `basics/uri.adoc`
>   - L125 · `req~uri-data-model-proto-read-width-type-id~2`
>   - L134 · `req~uri-data-model-proto-read-width-instance-id~2`
>   - L143 · `req~uri-data-model-proto-read-width-version-major~2`
>   - L152 · `req~uri-data-model-proto-read-width-resource-id~2`

### Send decoded bytes

[`rawOfDecoded`](../UPProtocol/Spec/Wires/Protobuf.lean#L631) converts a width-checked header to raw
form. [`sendBytesWith`](../UPProtocol/Spec/Wires/Protobuf.lean#L653) passes a decoded message
through [`sendWireWith`](../UPProtocol/Spec/Wires/Protobuf.lean#L641) to the neutral checked
submission `Basics.sendRawWith`. Malformed bytes yield `none` by
[`sendBytes_malformed_stops_before_send`](../UPProtocol/Thm/Wires/Protobuf.lean#L2300). A decodable
unknown kind reaches validation and yields `some .invalid`.
[`sendBytes_writeMessage_eq_send`](../UPProtocol/Thm/Wires/Protobuf.lean#L2309) connects a successful
write of typed attributes and an optional payload to exactly the same send decision.

### Status codec and RPC bodies

[`clientKey_providerOk`](../UPProtocol/Examples/Wires.lean#L2277) holds the Protobuf body and its
encoding fixed. The provider sets `commstatus` to explicit Ok and includes the present empty body
that `statusCodec.encodeEmpty` gives this fieldless response type
([`statusCodec_encodeEmpty`](../UPProtocol/Thm/Wires/Protobuf.lean#L2352)). Removing only the status
breaks provider conformance. The receiver observes the same successful payload in both cases.

[`status_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L513) assumes that the optional UTF-8
message, if present, uses fewer than 2³¹ bytes and that each detail is a valid serialized `Any`
envelope shorter than 2³¹ bytes. Unknown detail types remain opaque.
[`writeStatus_round_trip`](../UPProtocol/Thm/Wires/Protobuf.lean#L715) uses a successful
[`writeStatus?`](../UPProtocol/Spec/Wires/Protobuf.lean#L364).
[`produced_error_decodes_matching`](../UPProtocol/Thm/Wires/Protobuf.lean#L2388) and
[`malformed_detail_refused`](../UPProtocol/Thm/Wires/Protobuf.lean#L2371) restate the neutral results
for this codec. [`produce_message_length_boundary`](../UPProtocol/Thm/Wires/Protobuf.lean#L2420) tests
the symbolic UTF-8 length limit.
[`statusRepresentable_detail_overflow`](../UPProtocol/Thm/Wires/Protobuf.lean#L734) rules out any
detail at or beyond it. See `up-core-api/uprotocol/v1/ustatus.proto:27–41`.

> - `basics/error_model.adoc`
>   - L80 · `req~ustatus-data-model-proto-write~2`
>   - L89 · `req~ustatus-data-model-proto-read~2`

## Reading the figures

[Slots](../UPProtocol/Spec/Wires/Slots.lean) records the join coordinates when a sender first
joins. A run adoption, including re-adoption, changes the adoption figures. A join or an
immediate restart preserves them (`join_no_adoption`, `restart_no_adoption`). Adoption
at counter `c` adds `c` to the not-delivered figure, which can overcount on re-adoption.
Never-arrived is `c` less the distinct arrivals of that incarnation below `c`,
including refused ones (`resync_adoption`). Adopting at 5 after arrivals 1, 1, 3 therefore
gives 3. Evidence and uncertainty markers each have a fixed logical budget. Missing evidence
gives unknown, distinct from exact zero. Marker overflow conservatively makes nonempty prefixes
unknown. A later exact contribution cannot repair an incomplete sum. Replay runs independently
of both budgets.

Neutral slots default to `ceiling = none`. Independently, `Rpc.post` and `Rpc.postTo`
saturate route refusal totals at `2^32 - 1` via `sat`.

**Rust tables.** Start with a successful `rustTable` check. Project `.table` for neutral
ingress and use `RustTable.resume` only with the matching history. Carry each receipt
through `serialized_history` or `native_history`. Keep the old table when there is no
receipt and use `TableHistory.lock` for acquisition. `history_bound` and `rust_table_ceiling` cover
initialization, locks and updates.

* Per-sender `lost`, `late`, `gaps`, `restarts`, `resyncs` and `refused` saturate at
  `2^32 - 1` (`rust_account_counters_bounded`). `pending` gauges unresolved holes.
* Adoption readings (`notDelivered` and `neverArrived`) distinguish `.exact n` below the
  ceiling from `.saturated` and `.unknown` (`rust_reading_exact_lt_u32`). `Cumulative`
  keeps a capped floor and independent sticky flags. Both `saturated` and `incomplete`
  can hold at once (`cumulative_unknown_keeps_floor`, `sticky_unknown`,
  `rust_cumulative_monotone`).
* Join coordinates preserve the full 48-bit counter and 80-bit incarnation
  (`rust_join_preserves_full_stamp`).

See Rust
`safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc`
(`req~ssr-e2e-never-arrived-reported-at-adoption~2`) and
`safety/requirements/up-rust/up-l1/wires/e2e/arrival-history.adoc`
(`req~ssr-e2e-lost-history-safe~1`).

## Source clauses and their checks

The [epoch proofs](../UPProtocol/Thm/Wires/Epoch.lean) cover recovery and retirement in
`up-l1/wires/e2e/incarnations-and-resync.adoc`.

* **Run completion** (`req~wire-e2e-run-adopted~2`). At threshold 2, the sequence 0, 2, 1
  leaves count 1 and last 2. Counter 3 completes the run. `recovery` requires representable
  counters above the current maximum.
* **Recovery cost** (`req~wire-e2e-other-restart-cost~2`). `wire_restart_cost` assumes a
  fresh uninterrupted run of qualifying arrivals. At threshold 2, the sequence 0, 0, 1, 2
  yields three stale refusals, only two of which qualify (`restart_cost_counterexample`).
  An old-reference duplicate can leave an active run intact (`active_restart_counterexample`).
* **Pending holes.** After 4 and 6, counter 5 stays pending until filled, evicted at 69
  or flushed on reference change. Joining at 6 places 5 below the floor. See Rust
  `safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc`.
* **Retirement.** A retired RPC incarnation gets kind 6 in strict mode and kind 1
  otherwise (`retired_by_policy`). An immediate restart records the displaced window high
  in `retiredHigh`. Re-adopting incarnation 10 after an earlier high of 100 can leave
  a high of just 2 at retirement (`retired_high_readoption_epoch_boundary`). A lifetime
  interpretation needs strict history without re-adoption.
* **First delivery** (`up-l1/wires/e2e/frame-checks-and-refusals.adoc`,
  `req~wire-e2e-first-frame-delivered~2`). The clause selects the first frame that acquires the
  sender's slot lock. An earlier arrival can lose the lock between preflight and acquisition.
  `initial_race`, `race_join` and `first_winner` follow successful acquisition order.
* **Torn copies.** A torn-copy refusal needs a known CRC mismatch, and the stored CRC takes part
  in detection. Excluded native padding and alignment gaps can change without changing the
  verdict. Arbitrary multi-byte fault detection is not claimed.
* **Native CRC vectors** (`up-l1/wires/e2e-profile-v1/native-profile-v1.adoc`).
  The 56-byte example covers 45 octets, the first 40 plus fields of one and four bytes.
  Geometry alone gives no checksum. WV25 and WV26 each have 128 physical bytes and 49
  covered bytes at offsets `[0,40)`, `[64,65)` and `[72,80)`. Their gap and padding
  differ. Both vectors give CRC `AA31BEC9A2AEDFE4`.
* **XCDR2 publication** (`up-l1/wires/xcdrv2/decoding-and-validation.adoc`).
  Successful publication requires both six-check byte validity and successful allocation
  at a declared site (`xcdr_publication`).

## Entry points and the evidence they carry

`Native.assess` handles neutral native frames. For replies, neutral `timedReply` and
`receiveReplyClocked` use `timeVerdict`. Once a tied member reaches the time check,
a failed wall read expires the call without a frame debit (`clock_failure_ends`,
`timed_reply_clock_failure_uncharged`, `receive_reply_clock_failure_uncharged`).
A readable wall past the call deadline `D` ends the call with a `.ttl` debit
(`timed_reply_ttl_charged`, `receive_reply_ttl_charged`).
Response age and the monotonic operation bound can refuse a frame while leaving the
call open.

**Rust time checks.** `profileTime` also requires the matched request TTL. Explicit
zero skips age checking. A positive TTL requires a validated creation time. Missing
evidence or a stale response blocks the wire even at wall 99 with `D = 100`
(`serialized_age_required`, `native_age_required`). A nonmember never reaches that
age check. Independent timer arbitration can still expire an open call after `D`
or on a failed wall read.

### From shared records to a private image

1. Use `.owned` for records already held privately. For shared records bind
   `acquireRecords` before projecting even the sender, encoding or length. A truncated
   span, missing reservation or unsafe acquisition yields no frame. In the Rust profile
   `acquireShared` enforces this order. The shared payload starts at the larger record
   end unless `sharedPayloadOffset` specifies a later or equal offset. The enclosing
   allocation must contain the whole payload there (`copy_interval_bound`).
2. Check the applicable tie, membership, clocks, protection, setup, encoding, storage
   and extent before the payload pass. A plain identifier mismatch exits before extent
   comparison (`plain_mismatch_exit`). A missing or wrongly identified protected payload
   exits as unprotected. A definite Value needs acquired writer layout and ABI agreement.
   A failed precheck makes no payload copy, image or view (`precheck_value_writer_refused`,
   `receive_copy_trace_exact`).
3. Carry the encoding verdict, extent and any definite writer check into one bounded
   private pass (`assess_image`, `CopyWitness.encoding`, `copy_origin_bound`). At
   `P = E = H = 48`, check 3 selects the branch from the private header. Neutral
   `borrow` records this one pass as `staging`. No second shared read occurs.
4. On a Value, check 4 consumes the acquired writer verdict or checks the writer once
   after a tie. The Rust profile independently matches `peerWriter` against the route.
   A peer mismatch here leaves one private pass, zero wire invocations and no exposure.
   A header-only reply skips both writer checks and forms no inner address. Even for a
   zero-size Value, storage must be non-null and the inner address strictly below the
   exclusive limit (`judge_inner_limit`, `header_only_no_outer_alignment`).

**Rust publication and return.** `assessProfile` and `assessCopy` share one transition
(`assess_copy_is_assess_profile`). A verified copy row comes from its private image.
Only this row can produce an accepted completion (`copy_verified_is_image`,
`completion_from_verified`). An accepted Value needs complete evidence
(`admitted_value_complete`). `publishProfileValue` records incomplete evidence as a
refusal on the open call (`unchecked_value_refused_and_recorded`).

`receiveCopy` returns an `ImageView` only after successful validation and a matching
installed lease for `Acquired.key` (`receive_copy_installed`).
Use `readImageIn` with the current store on every read. Immediate and deferred release
both revoke the old view, including after storage reissue under a new generation
(`read_in_store_requires_lease`, `image_release_revokes_reads`,
`custody_revocation_persists`).

For a profile native refusal, obtain the debit with `chargeChecked x` and call
`postChecked history x debit` on that same arrival. Inspect `debit.detail.counter`.
Keep the returned history across arrivals. It keys each debit by route, frame base
and generation, and also by arrival ID at a null base (`debit_other_route`,
`debit_distinct_null`). Reposting is idempotent (`debit_once`). Never add a second
neutral charge for the same frame.

## Additional wire and profile invariants

* Both serialized receive paths check the physical `outerCeiling` before integrity or
  replay. A successful reply also fits the branch-wise `admittedInputMax`
  (`reply_extent_fits_ceiling`, `reply_extent_fits`, `reply_extent_fits_admitted`,
  `oversize_not_committed`, `over_route_bound_not_committed`).
* A deployment assigns each outer identifier to one whole-format composition description
  (`same_id_same_format`, `same_id_same_details`), enforces deployment-wide private-identifier
  exclusivity across native, outer, inner and detail grammars (`private_grammar_ne_native`,
  `private_grammar_ne_outer`, `same_private_id_same_grammar`), and under `DeploymentPolicy`
  fixes one physical `P_max` per outer identifier while leaving local `routeBound` per-route
  (`same_policy_same_ceiling`).
* `Configured` keeps optional configuration separate from the mandatory declaration.
  `authorityAgreement` implements the four pairs of
  `req~wire-e2e-data-id-setup-authority-context-checked~2`.
* A pending operation expires strictly after `D` or on a failed required clock read.
  At `D` an idle observation commits nothing. Cancellation needs a timely pending operation
  (`timer_at_deadline_pending`, `cancellation`, `settle_preserves`).
* An absent outer status means `0`. Values `17`, `65536` and negative values cannot match
  a protected status (`unrecognized_status_refused`).
* `Rpc.answer` grants finality only if the policy requests it and `undeliverable` holds
  on the pre-judgment slot and refused stamp (`answer_final_undeliverable`). A delivered
  duplicate stays advisory even under a constant-true policy. `final_excludes_delivery_of`
  requires `reference x.state = some r` and `ReferenceOK`. Across epochs,
  `final_never_delivered_of` also needs `Joined` and a `Chain` under the same policy.
* The Rust profile uses `Rpc.undeliverable` (`profile_answer_rust_final`). For ASIL E2E
  requests in Enforce or Locked mode, setup requires explicitly declared counter-sourced,
  strictly increasing starts. Inspect `rustPolicy` success before using its strict flag
  (`rust_policy_eligible`, `rust_policy_strict_iff`).
* Sending roles check tuple coherence and configured authority separately from locality
  before derivation. The Rust profile checks both sending paths. The role selects the
  header family (`open_bound_rejects_incoherent`, `open_bound_rejects_mismatch`,
  `send_serialized_family`, `emit_native_postcondition`).
* Native setup accepts header sizes 0, 32 and 48 only. A grant reserves the maximum
  Value extent. A bodyless Failed or Control reply initializes and transmits exactly the
  48-byte header, even if the Value also occupies 48 bytes (`partition_coverage`,
  `prepared_header_rows`, `header_reply_reachable`, `value_reply_reachable`).
  A pending or successful nested wait rechecks the enclosing deadline. A late or failed
  required outer clock expires a pending operation. Prior commitments stand
  (`nested_clock_expiry`).
* `req~wire-native-deadline-acceptance-events~4` includes the fourth committed native wait
  outcome (`failed` on a terminal send failure or peer failure while still pending and timely at
  `t ≤ D`) and separates result waits (sharing the enclosing operation's clock, deadline and
  commitment point) from nested capacity or overflow waits (distinct monotonic waits feeding
  refusal or failure back into the enclosing operation). `Native.Signal.sendFailure`,
  `Native.Progress.failed`, and `Native.Progress.isFailed` model both failure paths alongside
  `reportedLoss` (`send_failure_timely`, `peer_loss_timely`, `late_send_failure_expires`,
  `late_peer_loss_expires`, `failed_outcome_immutable`).
* `req~ssr-integrity-composition-value-branch-checks~2` groups the six constituent
  value-branch checks governed by seven operative requirements (including outer payload address
  alignment check `req~ssr-integrity-composition-outer-address-checked~2` and conditional refusal
  `req~ssr-integrity-composition-outer-address-refused~1`), proved in
  `value_branch_misaligned_outer_refused` and `header_only_no_outer_alignment` (the header-only
  branch performs no outer-address alignment check and forms no inner address).
* `req~wire-xcdr2-fewer-fields-defaulted~3`, `req~wire-native-rpc-ttl-wall-clock~2`, and
  `req~ssr-integrity-copy-acquire~2` match the model. `req~ssr-wait-returns~5` and its
  `W + 3` wake-pass accounting (`req~ssr-bound-work-iterations~4`) are modeled and proved in
  [Spec/Safety/Timing.lean](../UPProtocol/Spec/Safety/Timing.lean) and
  [Thm/Safety/Timing.lean](../UPProtocol/Thm/Safety/Timing.lean) (`wait_passes_bounded`):
  non-terminal OS interruptions are absorbed by the time-only continuation
  (`time_only_absorbs_interruptions`), a still-false check at `t == D` ends deliberate waiting
  without committing expiry or adding wake passes, so `wait_passes_bounded` stays `≤ W + 3`, and
  a backend that cannot provide both interruption-absorbing time-only continuation and bounded
  non-spinning deadline finalization is refused at setup
  (`req~ssr-wait-time-only-unsupported-refused~3`, `wait_setup_refuses_unsupported`).

## Evidence limits

The examples exercise 38 ID records, 30 RJ rejections and the 8 PC, 5 CS, 27 WV, 26 NV
and 3 SB records of the two frozen vector files. The model assumes truthful envelope,
clock, ABI, reserved-storage, allocation and deployment inputs. It assumes current state,
unique storage generations and serialized use of claims and returned deltas. Pure values
can be retained by a caller. Logical bounds and updates do not prove physical nonallocation,
atomic publication, timing, race freedom, forwarding, real cleanup or non-clonable leases.
Coverage is limited to the stated models and premises. The examples provide no SDK credit.
