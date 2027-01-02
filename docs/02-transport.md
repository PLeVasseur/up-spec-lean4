# Transport from validation to release

This chapter of the model targets the sealed Stage 5 `up-spec` tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. Start with the
[executable rules](../UPProtocol/Spec/Transport.lean),
[proofs](../UPProtocol/Thm/Transport.lean),
[worked traces](../UPProtocol/Examples/Transport.lean), and the Profile Layer
[profile transport specs](../UPProtocol/Spec/Profile.lean),
[profile proofs](../UPProtocol/Thm/Profile.lean), and
[profile traces](../UPProtocol/Examples/Profile.lean).
Import `UPProtocol.Spec.Transport` to evaluate the model. Run `lake --no-cache --wfail build`,
`up-lean-check spec-audit --project .`, and `nanoda_bin` from the Lean project root to build
the traces, audit theorem dependencies, and replay proofs through an independent kernel. A `#guard`
checks one calculation. A theorem covers its stated premises. Neither establishes SDK conformance.

## Classic delivery and binding projections

Follow the [validation and listener traces](../UPProtocol/Examples/Transport.lean#L38).
[Message.valid](../UPProtocol/Spec/Transport/Message.lean#L273) distinguishes absent payload
from present empty bytes. The encoding must agree with presence. MQTT 5 and CloudEvents
preserve raw `commstatus` as `Option Int32`, including negative and unrecognized values.
`providerReply` requires a distinct answer ID and an explicit canonical `UCode` (`0..16`).
`raw_priority_rejected` isolates invalid priorities. `raw_kind_rejected` covers
unrecognized kinds. The example rejects kind 5 even with valid priority 2.

### Which MQTT error wins?

[Classic.gate](../UPProtocol/Spec/Transport/Classic.lean#L370) applies the Classic refusal
order (`dsn~utransport-send-refusal-order~1`). Compare the same field under two mappings
in the [authority checks](../UPProtocol/Examples/Transport.lean#L268).

1. A source host containing `#`, `/` or NUL fails URI validation. The result is
   `InvalidArgument` even when the mapping would also refuse it.
2. On a valid message an earlier contractual refusal keeps its own cause. For example,
   `rejectMissingRemoteSink` rejects a sinkless D2D Publish before mapping.
3. When mapping is reached, a valid concrete authority containing `+`, `#`, `/` or NUL
   in an **emitted topic segment** gives `.domain` (`OutOfRange`) without handover
   (`dsn~up-transport-mqtt5-segment-authority-value~2`). The IPvFuture host `[v1.a+b]`
   is valid URI syntax. As a source or directed sink it fails both mappings. As an
   authority-only Publish sink it travels in property 4 and stays out of the in-vehicle
   topic. That example passes locally. D2D emits the original sink and refuses it.
   D2D also requires a named original sink (`mqttRemoteEligible`). A valid sinkless
   Publish or directed message with an empty sink authority fails D2D mapping here
   (`dsn~utransport-send-refusal-order-out-of-range~1`).
4. After intrinsic checks and sender authorization, `maxBytes` limits the payload and
   `maxPacketBytes` limits the complete encoded packet independently. Exceeding either
   gives `.negotiated`. Remaining Length 127 and 128 produce packets of 129 and 131
   bytes respectively because the length field grows.

[emitted_forbidden_authority_refused](../UPProtocol/Thm/Transport/Classic.lean#L809)
uses validation, the chosen mapping, no earlier refusal and a forbidden character
in a member of [mqttAuthorities](../UPProtocol/Spec/Transport/Classic.lean#L216).
[forbidden_authority_refused](../UPProtocol/Thm/Transport/Classic.lean#L795) assumes
`mqttDomain c.emissionName false m = false` for a valid local message.

The intrinsic domain also covers the whole PUBLISH
(`dsn~up-transport-mqtt5-attributes-mapping~6`). Each mapped UTF-8 string, including
the Topic Name and Content Type, must fit in 65,535 bytes and exclude `U+0000`.
Remaining Length must fit in 268,435,455 bytes. A broker limit cannot override
a fixed wire failure (`mqtt_fixed_limit_precedes_packet_limit`, `mqtt_packet_limit_step4`).

`configure` requires a checked `hostName` for segmented mappings. For eligible empty
authorities, Zenoh and iceoryx2 use `hostNameOk`, which accepts `[v1.a+b]`.
MQTT requires `mqttHostOk`, which rejects it. An iceoryx2 request names the method
using its sink. `checked_segments_nonempty` establishes nonemptiness of the emitted
segments in `substitutedAddresses`. The optional `localName` controls omitted-sink
matching separately. Successful asynchronous completion establishes handover.
An error can follow exposure.

### Listener lifetime and session recovery

In v0.11.2, `receive` checks pull support, filter validity, authorization and
representability before purging denied entries and scanning in arrival order.
Use `registerChecked`, `arriveChecked`, `startUnregisterDraining` and
`resumeUnregisterDraining` together. The generation fence prevents registration
from racing a drain. The following token rules also describe the compatibility
operations used in the original controls. Call `startUnregister` once. On `.waiting p`, pass that
exact token to `resumeUnregister`. It fixes the tuple, generation and origin. An
unmatched caller number becomes an outside origin. Outside callers wait for all
running invocations of that generation, including marked ones. An inside caller skips
itself and peers that have called `unregisterListener`. Resuming checks current marks.
After a competing removal and drainage, the old call returns `NotFound` and leaves a
replacement intact (`outside_pending_resume_preserves_replacement`). The convenience
wrapper `unregister` records the waiting token in `pendingUnregister`. Pass that
same token to `resumePending` until completion. The finished call removes its token.

The [filter and reconnect examples](../UPProtocol/Examples/Transport.lean#L258) exercise
five source levels for in-vehicle Publish and ten source and sink levels for directed
traffic. A registration can need both. Wildcards project to `+`. For an in-vehicle
registration, an unencodable source or directed-only literal fails projection and
leaves listeners unchanged. A wildcard-path Publish sink can still use just the
source filter. Push and pull then check property 4 locally. D2D checks
`+/{local.authority}` and applies the registration pattern locally.

`Session` tracks active filters, broker acknowledgements and outstanding requests.
On Session Present 1, `reconnect` adds missing filters and removes stale ones. For
every uncertain filter it issues the operation that establishes the desired state,
even after an offline reversal. Session Present 0 clears acknowledgements and
subscribes to all active filters. Both paths retire old tickets. Record `lastIssue`
when each batch is issued. Only the matching filter, direction and issue number on a
connected session can change acknowledgements (`req~up-transport-mqtt5-resubscribe~2`).

### Packet reconstruction

The [binding vectors](../UPProtocol/Examples/Transport.lean#L106) cover signed CloudEvents
limits and MQTT 5 string presence. The [packet inverse](../UPProtocol/Examples/Transport.lean#L197)
accepts padded decimal Content Type and permission values such as `07` and signed
status `-01`. Content Type `00` with no body bytes means a present empty payload.
Missing Content Type with body bytes, malformed text and overflow fail.
`uncloud` and `unmqtt` are the receive inverses under an
explicit trusted text-parser contract (`TextParser`). Every mapped CloudEvents attribute must
occur at most once across the string and integer collections and in its declared kind
(`ceAttrsWellTyped`), so a duplicate or wrong-kind mapped attribute is refused while unrelated
extensions pass. Negative `ttl`/`plevel` are refused before unsigned conversion.
Binary data requires an integer `pformat` in `0`–`65535`.
A present `datacontenttype` must be unique.
Valid binary data keeps its exact octets and encoding identifier whether the media type
is `application/octet-stream`, different or absent. The parser refuses a typed payload
variant (`CloudInput`, `uncloudInput`,
`up-l1/bindings/cloudevents.adoc:473-486`). `restoreTtl` requires a unique, positive,
unpadded TTL User Property when present. It overrides even an expiry interval of `0`
(`dsn~up-transport-mqtt5-ttl-receiver-expiry~1`). A zero interval without the property
fails. A malformed, non-positive or duplicate property never falls back to the interval
(`dsn~up-transport-mqtt5-ttl-receiver-zero-interval~2`). The round trips
`cloud_round_trip` and `mqtt_round_trip` hold for the values the parser inverts, including
absence versus present-empty strings, signed `commstatus` and implicit TTL normalization. Zenoh
uses one buffer with version byte 1 followed
immediately by the protobuf attributes. The 40-byte framing fixture tests framing in both
directions using a supplied codec. Classic iceoryx2 derives the method name from the sink.
Its shared-memory type and release evidence comes from the deployment. Authentication,
complete protobuf codecs, discovery, broker operation and QoS scheduling remain external
inputs.

## Ownership, crossings and teardown

A [route handle](../UPProtocol/Spec/Transport/Routes.lean#L362) carries setup evidence.
The shortest possible Owned extent determines which fixed Library indices setup can
promise. It is zero for bounded serialized messages, the exact size for a single
native extent and the smaller length for a dual extent. A Zero-Copy writer starts with
`maxBytes`. Compare [index 7](../UPProtocol/Examples/Transport.lean#L380) on eight-byte
routes. Zero-size native values require `zeroLength`. The declared alignment must
equal the type's alignment even on over-aligned backing (`native_alignment_regression`).

The [copy adapter](../UPProtocol/Spec/Transport/Adapter.lean#L157) records a frame's
route at deposit. It compares the full route before matching offers or charging copies.
A mismatch names the actual and requested route numbers and preserves the ledger, even
if the numbers coincide. A crossing consumes the source, ends a lost downstream copy
and reports the downstream outcome.

In the [Owned examples](../UPProtocol/Examples/Transport.lean#L347), `typedSend` returns
`code`, the successor `arena` and an optional `retained` sender ID. A codec failure leaves
the original arena unchanged and creates no new sender. After a send error the caller can
retry or release the same frame with its original attributes and bytes. A lost
acknowledgement can also leave an exposed copy. Success consumes the sender.
[consume_once](../UPProtocol/Thm/Transport/Custody.lean#L208)
bounds successes for the same sender.

`Owned.pullScan` pairs every result, including an error, with its successor arena.
[Retry from that arena](../UPProtocol/Examples/Transport.lean#L479) after the first
rejected frame is released. A fuel stop yields `ResourceExhausted`. The internal
budget of `Owned.pullFirstAdmitted` suffices (`pullFirstAdmitted_never_exhausted`).
A foreign handle gets `NotFound` on pull and sink controls. Its close is inert.
On a matching Owned arena or consistent Zero-Copy pool, even an outside repeat
close waits for a running callback (`entry_points_share_barrier`). A self-close can
complete immediately. `Owned.returned` cleans up only the active borrowed ticket and
preserves unrelated pending returns. `Owned.revoke` ends read authority before
`Owned.completeDeferred` reclaims storage.

In the [loan traces](../UPProtocol/Examples/Transport.lean#L531), recording one byte in an
eight-byte grant leaves seven bytes to initialize or surrender. Shortening transfers the
suffix to the binding, which zeroes it here. `send_initialized` covers every writable index.
Fixed sizing requires the recorded present length to equal the request even on a rounded
grant. A 64-byte grant can carry a 48-byte request recorded as 48.
[submit](../UPProtocol/Spec/Transport/ZeroCopy.lean#L249) exposes only the logical body.
A native writer initializes the value once per tenure. The next grant can initialize
again. Serialized writers can rewrite bytes (`native_write_once_history_regression`).
Before exposure, link failure frees the grant for reuse on the same open route.

A pool binds its route and capability. Both `step` and `stepChecked` compare the full pair
before dispatching any event. A mismatch leaves the entire pool unchanged, including queued
tickets and the return count. The checked result is `NotFound`.
Generations are unbounded, with an epoch and tag
projection. Logical byte addresses pair a route arena with a relative offset. Logical offsets
start one stride in, so they are not zero-based byte offsets. `physicalByte` subtracts the
leading stride and adds the backing base, and `physical_in_backing` shows that every mapped
byte lies in the admitted backing. A concrete
embedding must allocate disjoint arenas and avoid reusing a live identity. A stale route
fails lookup. An unknown receiver on an open route gives `InvalidArgument`.
Pending cleanup and each remaining receiver ticket keep backing pinned through close.

[raw_history_pins](../UPProtocol/Thm/Transport/ZeroCopy.lean#L532) preserves the borrowed
callback invariant through raw events.
[callback_progress](../UPProtocol/Thm/Transport/ZeroCopy.lean#L303)
shows that a running borrowed return on a consistent pool moves its ticket to pending.
`step_consistent` and `step_evolves` show that the raw `step` keeps the full ledger from a
consistent pool. There `history_consistent` equates checked `advance` histories with raw ones and
`outcome` is never `rejected`. From any other pool, inspect `outcome` to distinguish
a rejected successor from an unchanged state. `cooperative_schedule` supplies one cleanup
sequence under its premises. Fairness and real memory isolation require separate evidence.

## Physical samples, metadata and Profile Layer bindings

The binding first validates the physical envelope. Only metadata bytes and verified
payload length cross the
[transfer boundary](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L129).
[Admission](../UPProtocol/Spec/Profile/Transport/Metadata.lean#L258) stops at the first
failed check. It checks decoding and format, required fields, consistency of presence
with length, route descriptors and address filters in order. The decoder is external.
A failed decision produces no payload view. The receive path compares wire, family
and layout once. A typed read checks the response tie where applicable, required
sender membership and freshness before the payload and wire checks. The
[read examples](../UPProtocol/Examples/Profile/Transport/Routes.lean#L242) call the decoder
once for matching present-empty bytes and skip it for absence or an encoding mismatch.

[ProfileHandle](../UPProtocol/Spec/Profile/Transport/Routes.lean#L680) binds its core to
the normalized route. An outer sender minimum and one inside the wire declaration must
agree if both are supplied. Either alone survives into `sendFloor` and `encodeProfile`.
The sending minimum covers writes even on a bidirectional route. A serialized receiver
can accept an empty value. `acceptsForward` checks direction, route and floor.
`acceptsSend` additionally binds present bytes to the writing wire's encoding ID.
The external encoder contract is `EncoderRespectsMin`. The runtime length checks
also apply to an encoder that violates that contract.
Single-route admission is separate from the QoS, overflow and capacity checks of
[setupTransportProfile](../UPProtocol/Spec/Profile/Transport/Routes.lean#L1443).

For a protected native value, `E = roundUp(H, A) + N` counts the header, alignment
padding and native object. Setup checks arithmetic and the 8,192-byte ceiling on
the full extent, including for a response that may carry just the header. The
[response example](../UPProtocol/Examples/Profile/Transport/Routes.lean#L213) accepts
48 or 64 bytes. If the extents coincide, only the explicit header selector chooses
the header-only branch (`r02_e_eq_h_requires_header_selector`).

### LoLa envelopes and retention

The [neutral LoLa examples](../UPProtocol/Examples/Transport.lean#L671) acquire, edit
and encode a sample, check the 24-byte header and aligned layout, and parse scheme-less
UTF-8 URI hints. The variable route permits a shorter recorded length. With
`metadataRequired := false`, [zero metadata](../UPProtocol/Examples/Transport.lean#L714)
works at setup, acquisition and envelope validation. A source hint remains mandatory.
Keep `metadataRequired := true` for the Rust profile. The
[profile setup example](../UPProtocol/Examples/Profile.lean#L157) checks the owner limit
and completion of a refused sample. [rust_length](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L43)
ties successful fixed-size emission to the original request, including presence.

Retention belongs to the profile receiver. Follow
[pull](../UPProtocol/Spec/Profile/Transport/LoLa.lean#L266) into `pullLoop`. A hint can
steer the entire sample into retained storage under its ID and holding route. The
sample remains charged. [revisit](../UPProtocol/Spec/Profile/Transport/LoLa.lean#L275)
looks up that ID under the same setup and rechecks the envelope and metadata.
Only successful admission can yield a frame. Metadata determines the delivered
addresses. For a pull, charge each refused sample one unit of the setup work bound.
Select retained and queued candidates within that same budget. Continue when both
residual work and owner capacity permit (`req~ssr-binding-lola-pull-takes-next-sample~1`).
An isolated revisit describes just one candidate.

The binding must keep the sample for a later receive or count its loss on the holding
route (`dsn~up-transport-lola-retained-sample-accounted~1`).
[discard_once](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L59) uses a retained entry
and return space to show one loss and failure of a second discard.
[revisit_preserves_bounds](../UPProtocol/Thm/Profile/Transport/LoLa.lean#L176) bounds
charged owners and pending returns after a transition. Its conclusion gives no
guarantee of delivery. Setup reserves `ownerLimit ≤ returnLimit`.

### iceoryx2 samples and transmit grants

The [neutral header examples](../UPProtocol/Examples/Transport.lean#L742) use a 40-byte
native-order header. In [the boundary cases](../UPProtocol/Examples/Transport.lean#L774),
`objectMax` bounds metadata length `m`, payload offset `o`, length `n` and `o + n`.
`alignmentMax` bounds the alignment. All four fields and the mapped end must fit the
unsigned address space. A base above the object ceiling can be legal. Padding and
trailing storage must fit the actual region and any explicit `enclosingMax`.
[profileLimits](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L109) requires
metadata and caps the enclosing size at `M + P + A - 1` for metadata and payload
ceilings `M` and `P` and alignment `A`. Profile placement
([mapped](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L128)) and checked SHM sample
projection ([projectSample](../UPProtocol/Spec/Transport/Iceoryx2.lean#L577),
[sampleToNativeFrame](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1057)) enforce
strict non-overflowing one-past-MAX bounds (`headerBase + 40 ≤ addressMax` and
`base + size ≤ addressMax`), rejecting a 40-byte header placed at `2^64 - 40` whose
one-past pointer overflows `u64::MAX`. `sampleToNativeFrame` projects under
`profileLimits`, so every accepted sample passes profile `physical` admission
([sampleToNativeFrame_implies_physical](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2042)).
See [docs/04-execution.md](04-execution.md) for the
`ReleaseOutcome`, finite-drain (`DrainState`), and `SourceAccess` copy-out specifications.

Use one [BoundChannel](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L199) for the
admitted Zero-Copy route, limits and decoder. Check direction and delivery eligibility
before consuming a sample. A transmit grant resolves the route first: a closed, unbound or
non-Zero-Copy pool answers `NotFound` before any direction, size or layout check. Then check
the header, region and mapped end with bounded arithmetic, including the unused tail. Keep the request distinct from
the physical grant and final logical length. Shortening cannot enlarge the grant.
A fixed absent or present-empty target requires a zero request. Initialize all `L` bytes
and write the final logical length in the header.

[published_frame_self_admits](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L625)
starts from a successful grant, write and submission with the same decoder. It recovers
the materialized message through `receive` under the grant's limits. The write checks
the codec round trip, token span, attributes, format and sender floor. A preflight
error precedes submission. After a successful grant and write, an executed submission
consumes the writer. `SubmitOutcome` carries the status, an exposure flag
(`exposed : Bool`), the frame and the successor state. Inspect `state.pool.port.tickets`
for the grant key to identify the receivers, including after a lost acknowledgement.
A received frame alone cannot establish the grant history.

### Ownership and the return bank

For [Owned storage](../UPProtocol/Spec/Profile/Transport/Owned.lean), account for live
senders, queued copies and charged receivers together when they share backing.
Refuse insufficient backing during preparation, naming the route and missing property
(`req~utransport-owned-prepare-property-failed-precondition~2`,
`req~ssr-route-refusal-route-named~1`, `req~ssr-route-refusal-missing-named~1`).
Independently reserved sender storage needs separate capacity evidence. A call to
`receiveBudgeted` examines at most one head. Pending returns and forgotten owners
still count against receiver capacity. Reserve
`receiverLimit ≤ returnLimit`. In the
[shared-slot example](../UPProtocol/Examples/Profile/Transport/Routes.lean#L1450) two
`stepTracked` completions increment the element and binding counts once per
ticket, with one physical reclaim. A request or repeated observation adds no completion.

[configure](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L359) checks the uniform
queue envelope. [provisionEndpoints](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L407)
checks a shared receiver with positive aggregate owner budget `H`, active ceiling `A`
and `E ≥ 2H` extra endpoints. There are `S = A + E` endpoint records. With submission
capacity `Q`, publisher slots `N` and completion capacity `Kc ≥ N`, reserve `S × Q`
and `S × Kc` separately. Arithmetic must fit 64 bits. Budgeted routes have distinct
identities and positive limits whose sum fits `H`. The
[manager-only case](../UPProtocol/Examples/Profile/Transport/Routes.lean#L465) with `H = 0`
is a separate setup path. Retired membership is bounded by `E` independently of
physical occupancy (`raw_retired_limit_history`).

For a route-wide pull, use the following requirements to read the
[receiveHead](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L1065) and
[pullCall](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L1152) transitions.

1. Bind the route, channel and setup work bound `B`. Select eligible samples across
   active and retired-open connections. An empty connection alone cannot establish
   an empty route. Check route identity and both credits before acquisition. A full
   route cannot borrow another route's credit. Genuine exhaustion returns
   `ResourceExhausted` (`req~ssr-binding-iceoryx2-genuine-h-exhaustion-refused~2`).
2. [prepareCell](../UPProtocol/Spec/Profile/Transport/ReturnBank.lean#L972) uses a FREE
   cell or reclaims an eligible DONE cell without another repayment or examination.
   Charge once, reserve and pin the exact endpoint incarnation before popping. A
   failed pre-pop attempt must leave no new owner, debit or pin. An empty pop rolls
   back without DONE. Physical and metadata refusals both transfer the existing
   charge to the return path (`req~ssr-binding-iceoryx2-sample-charged~1`).
3. A refused sample spends one examination and records one cause. It stays charged
   in READY. Continue while work, eligible samples and credit remain. On reaching
   `B`, keep the unexamined tail queued. The public no-frame result at the work
   bound is empty. Keep the internal `workLimit` reason separate from exhaustion
   (`req~ssr-binding-iceoryx2-next-sample~2`, `req~utransport-zerocopy-pull-one-of-three~1`).
4. Preserve the sample's route and incarnation through return. The worker commits
   the sample, releases producer authority, disarms the lease, decrements the pin
   and publishes DONE. Keep the charge through decrement. Replace an incarnation
   only after observing successful destruction. Collection must exclude a stale
   receiver during destruction and after a failed cleanup. Account for every
   outstanding ID once, including returns archived on replacement
   (`req~ssr-binding-iceoryx2-t-observes-ack-before-replace~1`).

[grantee_commit_succeeds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L873)
derives completion room from a valid bank, real lookups, matching tenure, grant and
sample. [history_valid](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L5348)
preserves `valid` from any valid starting bank across checked `step` operations.
This includes conservation, unique ownership and repayment, route attribution and
occupancy. Use `provisionEndpoints_valid` to establish the initial premise.
For raw proposals, [repayment uniqueness](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L5355)
and [queue bounds](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L1000) have
their own starting conditions.
[Raw occupancy](../UPProtocol/Thm/Profile/Transport/ReturnBank.lean#L1803)
requires a valid predecessor for each step.

These are atomic interleaving results. Ledger validity alone cannot establish
route-wide selection, rollback of every failed acquisition or eventual scheduling.
Endpoint mappings, allocator overhead, activation resources, ABI and the iceoryx2
0.11.0 release pin require external evidence.

## SOME/IP

Follow the [wire traces](../UPProtocol/Examples/Transport.lean#L787) for one deployed address.
[deploy](../UPProtocol/Spec/Transport/Correlation.lean#L389) checks delivery support,
the RPC reuse boundary and identifier tables. Answer affinity selects association.
The table includes deployed direct identifiers and sibling uses. Failure identifies
the field, each invalid row and both partners of each collision. A row can have both
faults. A repeated field declaration has a separate error.

Request preparation needs a checked deployment. `assign` checks full capacity and
held or excluded candidates first (`row6Blocked`). Then it checks for a known absent
peer or connection. Finally `reserved` prevents reassigning a private draft or an
unsettled assignment. It never skips a candidate. The
[restart examples](../UPProtocol/Examples/Transport.lean#L880) contrast activated entries
and private drafts.

The first four bytes identify an SD candidate. The stack checks framing and header
before accepting the body. Each admitted Nack adds one decline. A rejected unit
adds none. Stack validation, reassembly, association identity, monotonic observations
of Unix time and transfer outcomes are inputs. Inbound Publish omits the sink.
Event priority defaults to CS1 and request priority to CS4. A Notification needs
its declared single-recipient binding. Known subscriber absence gives row 7
`Unavailable`. Delayed knowledge alone permits a single-recipient attempt. Publish
allows zero subscribers. An event with session handling or segmentation advances
its domain once. All copies and segments share the nonzero Session ID. Inactive
unsegmented events use zero.

Activation fixes the deadline and contract. Reverse responses check that contract.
Incoming expiry uses its expiry code. A lost connection vetoes a claim under
association reuse. The translator checks matchability before identity or answer slots.

[startUnregisterPush](../UPProtocol/Spec/Transport/Translator.lean#L138) preserves each
committed push until it starts or expires at dispatch. Pass the original waiting
token to `resumeUnregisterPush`. An inside call exempts itself and marked peers.
An outside continuation drains every running invocation of its original generation.
A duplicate after removal returns `NotFound` and leaves any replacement intact.
The [outside wait example](../UPProtocol/Examples/Transport.lean#L1000) follows one
history through dispatch, self-removal, re-registration and return.

`retry_claims` demonstrates two attempts for one UUID.
`cycle_counterexample` demonstrates aliasing after an explicitly chosen cycle restart with lost
sequence state. An FW8 refusal is re-offered on its own schedule, without backdating, once per
due time until a terminal outcome or the deadline
(`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`, `fw8_reoffer_stops_on_terminal`,
`fw8_reoffer_schedule_terminates`, `ingest_tick_reoffers`). FW11 makes a single offer.
[settleRequest](../UPProtocol/Spec/Transport/Translator.lean#L579) and `tick` drain
pending FW11 offers through actual delivery. A full FIFO gives one counted failure.
[timeout_not_retried](../UPProtocol/Thm/Transport/SomeIp.lean#L313) proves a second
offer for that tenure leaves the resulting service unchanged.

## Binding edge cases and specification dispositions

Paths below are relative to the sealed tree. Module headers identify relevant
source files. The selected anchors below point to individual declarations.

- **UnregisterListener** on a push-capable service returns `InvalidArgument` for
  an invalid filter pair. An unknown tuple with valid filters gives `NotFound`
  (`dsn~utransport-unregisterlistener-error-notfound~2`). See
  [both cases](../UPProtocol/Thm/Transport/Classic.lean#L242-L253).
- **MQTT 5 string presence** distinguishes absent `token` and `traceparent` from
  empty and nonempty strings. See the
  [property round trip](../UPProtocol/Thm/Transport/Classic.lean#L713).
- **SOME/IP connection loss** under cycle or bound D permits a passing answer
  exposed by the stack on the old or a new connection to claim through the original
  deadline, including equality (`dsn~up-transport-someip-reconnection-claim-permitted~1`,
  `loss_deadline_paths`). Expiry requires a strictly later observation.
- **iceoryx2 pre-pop rollback** under `safety/requirements/up-rust/up-l1/bindings/iceoryx2/`,
  `pre-pop-and-drop-publication.adoc` debits H first. An empty pop rolls back without DONE.
- **CloudEvents explicit zero TTL** — `up-l1/bindings/cloudevents.adoc` preserves explicit zero
  TTL when known. An implicit proto3 zero maps to omission.
- **MQTT 5 sinkless Publish** — `up-l1/bindings/mqtt_5.adoc` conditions formatting on presence. A
  sinkless Publish omits property 4.
- **iceoryx2 method resource zero** — `up-l1/bindings/iceoryx2.adoc` uses source resource zero for
  a specific method.
- **Owned direct calls** under `up-l1/utransport-owned/receive-and-teardown.adoc`
  have no mandated status for an unsupported method on a missing route. The direct
  binding uses `Unimplemented`. The Library checks missing routes first.
- **LoLa envelope checks** — `up-l1/bindings/lola/routing-hints-and-general-rules.adoc` requires
  envelope checks independently of steering. A short header always fails.

## Selected source anchors

- `basics/uattributes.adoc:1036` · `def~umessage-send-validation-set~2`
- `up-l1/utransport.adoc:334` · `dsn~utransport-send-refusal-order~1`
- `up-l1/bindings/mqtt_5.adoc:870` · `dsn~up-transport-mqtt5-segment-authority-value~2`
- `up-l1/bindings/lola/routing-hints-and-general-rules.adoc:483`
  · `dsn~up-transport-lola-retained-sample-accounted~1`
- `up-l1/bindings/common.adoc:935` · `req~binding-lending-initialized-extent~2`
- `up-l1/bindings/zerocopy.adoc:895` · `req~binding-lending-loan-surrendered-zeroed~1`
- `up-l1/bindings/zenoh.adoc:81` · `dsn~up-transport-zenoh-attributes-version-order~2`
- `up-l1/bindings/someip/uuids.adoc:927` · `dsn~up-transport-someip-boundary-missing-refused~1`
- Metadata admission in
`safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc:619`
  · `req~ssr-metadata-checks-ordered~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc:191`
  · `req~ssr-binding-iceoryx2-completion-queue-bound~2`

Each `path:line` above is the `oft-sid` declaration line in the Stage 5 sealed tree.

## Codec, binding, and route invariants

* Codecs return a typed `CodecFailure`. Wrappers report `ResourceExhausted` for a failed
  allocation, `OutOfRange` for a codec-reported overflow and `InvalidArgument` otherwise.
* `typedSend` and Zero-Copy `encode` check route ownership (`routeKnown`) before
  checking the size or calling the codec. `exact_oversize` requires a known open route.
* `releaseSender` is a route-checked sender release that can be used once, copies
  nothing and works after a refused send (`sender_release_final`). On success, `send`
  disposes of the sender as a Library step.
* `replacePayload` is a client step. `borrowed_stable` shows that every history of
  binding control steps leaves a borrowed receiver block unchanged, including a self-close.
* `settle` and `endOffer` take the generated offer's outcome as a separate argument.
  For each incoming timeout invocation, `timeout_incoming_counts` gives one expiry
  count and, when an expiry code exists, one generated offer plus one failure count
  if the outcome is not accepted. The RV10 at-most-once duty is separate. In the
  checked trace, `expire` finds no live tenure on the second call.
* Each attempt keeps the `Contract` it was prepared under. A different contract
  cannot claim it (`alternate_contract_refused`).
* Each `Declared` route identifies its address and leg. Setup rejects an unrestricted
  payload or an unachievable promise by route. Every named route encoding must occur
  in the service slots. The deployment allowlist must separately cover those slots.
  Compare `.encoding` and `.slotEncoding` in the
  [deployment checks](../UPProtocol/Examples/Transport.lean#L952). Missing affinity
  and a connectionless association each name the method, server endpoint and every
  affected Client ID. Conflicting affinity is refused.
* Zenoh maps the effective priority, so an unspecified priority becomes `DATA_LOW`
  like CS1. The attachment keeps the original metadata.
* `requiredExtent` rejects a path whose Library subset names an unproducible
  index. `admitted_realizable` concerns a fully written, filled sample at the
  producible extent. `owned_allocate_send_ready` connects accepted messages to
  actual allocation and send readiness. An admitted route with a method source and
  no sink accepts no message (`method_source_sinkless_unrealizable`). In the topic example,
  `topic_route_realizable` allocates and sends a Publish with one three-byte copy.
* `encodeAttempt` gives a serialized encoder exactly the requested span. Overflow is
  OutOfRange, with one return and no publication (`req~sdk-lending-encoder-region-bound~1`).
* Restart fences every registered association independently of request success
  (`restart_fences`). A fence prevents assignment. With full capacity or a held or
  excluded candidate, row 6 `ResourceExhausted` takes precedence over row 7.
  `sendEventCtx` keeps a Notification within its singleton binding even with delayed
  subscription knowledge (`dsn~up-transport-someip-result-row7-unavailable~3`).
* Classic unregistration cancels queued work of the target generation
  (`unregister_cancels`). `no_start_after` covers the immediately following dispatch.
  `no_start_while_unregistered` covers traces without re-registration of that tuple
  (`dsn~utransport-unregisterlistener-stop-invoking-listeners~2`).
  The outside and inside barriers follow
  `dsn~utransport-unregisterlistener-completes-after-inflight~2` and
  `dsn~utransport-unregisterlistener-no-self-wait~2`.

## Additional transport and profile checks

See [neutral transport checks](../UPProtocol/Examples/Transport.lean) and
[profile transport checks](../UPProtocol/Examples/Profile.lean) alongside the
individual proofs below.

* `mqtt_string_three_way_round_trip` proves three-way presence preservation on
  properties 10 and 11. `neg_empty_vs_absent_distinct` also checks duplicate rejection.
* Valid sinkless Publish and valid directed messages with empty sink authority fail
  D2D mapping with `OutOfRange` when the call reaches that step.
* `Message.status : Option Int32` preserves negative and non-canonical `commstatus`
  values across MQTT 5 and CloudEvents (`raw_status_representable`,
  `canonical_status_round_trip`).
* In `sequential_unregister_push`, caller 1 removes the registration after caller 0
  waits. The next outside call sees `NotFound`. In `outside_unregister_push`, caller 1
  instead returns without removal and the outside call waits for caller 0.
  `owed_unregister_push` checks committed deliveries separately.
* `forward` tests matchability before contract identity. A reverse response must
  match the stored contract, and RV10 uses the stored expiry code.
* A private SOME/IP draft occupies one slot. With room and no hold or exclusion,
  a known absent service gives `Unavailable` even while the candidate is reserved
  (`private_peer_precedence`). A full cache, live key or exclusion wins first.
* `admitted_profile_has_valid_message` constructs a neutral accepted message
  for an admitted profile handle with a topic source and no sink. In
  `dual_extent_owned_allocate_both_lengths` both allowed lengths support the
  selected Library indices 0 and 47. Index 48 fails setup for the shorter length.
* For `dsn~up-transport-someip-results~4`, evaluation stops at the first applicable
  row (`prepare_row1_first`). Row 7 refuses an RPC response if the selected entry's
  stored association is known closed or its stored client endpoint is known
  unreachable. Endpoint absence suffices on both connected and connectionless
  paths. The refusal returns `Unavailable`, counts once and preserves the journal.
  An unrelated endpoint or delayed knowledge alone cannot establish absence
  (`row_seven_peer_evidence`).
* Under `dsn~up-transport-someip-commstatus-mapping~3`, an absent status maps to `Ok`.
  `reversePreflight` uses `reverseWire` to check the candidate response at row 4,
  then checks freshness and peer availability. Only a response passing these checks
  proceeds to the offer. `commstatus_defaults_all` covers all 17 canonical codes for
  an empty outbound override table and both `legacyReady` settings.
  `commstatus_defaults` is its six-case corollary.
* A transfer refused before exposure frees its private slot without exclusion
  (`restart_private_refusal`). Restart loses live entries. Only lost live bound-D
  entries add scope quarantine through restart time plus D, inclusive. Previous
  releases keep their times and policies (`mixed_restart`, `release_survives_restart`).
* A continuing assignment's private draft keeps its slot across restart. It has no
  timer and matches no answer. Acceptance or an indeterminate outcome opens the
  entry with its original deadline. An overdue outcome causes immediate expiry.
  Another restart losing that live entry applies bound D from the second restart
  (`restart_private_no_alias`, `restart_private_overdue`). For an already lost or
  released entry, late consumption advances the candidate once without restoring
  the entry (`restart_settles_once`).
* `ready` checks each path's Library and binding complement indices. Send also
  checks the whole current extent (`req~binding-lending-handoff-waits-binding-fact~2`).
* Under `req~sdk-owned-frame-pull-admitted-frame-delivered~2`, `Owned.pullFirstAdmitted`
  models FIFO pull scanning, releasing rejected frames once and ending with the first admitted
  frame as its frame outcome (`pull_admitted_delivered`,
  `pull_skips_rejected_delivers_first_admitted`), with a proved-sufficient internal budget
  (`pullFirstAdmitted_never_exhausted`).
* After the earliest consuming operation, a Zero-Copy length update or clear fails
  with `FailedPrecondition` and leaves the slot unchanged even for an in-range value.
  See `set_length_after_consume_refused` and `clear_after_consume_preserved`
  (`req~utransport-zerocopy-loan-set-length-after-consume-refused~1`,
  `req~utransport-zerocopy-loan-clear-after-consume-preserved~1`).
* The [SOME/IP-SD example](../UPProtocol/Examples/Transport.lean#L1391) uses a
  selector policy that correlates each admitted result by peer, service, instance,
  major version, event group and echoed counter against the complete attempt
  history (`dsn~up-transport-someip-sub-selector-correlation~2`). An ambiguous
  result applies to no request. For a unique late Ack, another active subscriber
  on that full target suppresses the stop. Otherwise this policy emits one stop
  (`sd_ingest_attribution`).
* Every transport SID and `path:line` citation in this chapter resolves in the Stage 5 sealed
  tree `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`.


## Checked delivery and return in v0.11.2

[Owned.receiveChecked](../UPProtocol/Spec/Transport/Owned.lean) requires a bound route.
[Owned.takeBudgeted](../UPProtocol/Spec/Profile/Transport/Owned.lean) also checks receiver
credit before taking a delivery. Use `returnBound` to settle it on its original binding.
Both ZeroCopy steps use `takeNextChecked`. Legacy `Owned.receive`, `receiveBudgeted`
and `Classic.register` remain available for compatibility callers.

[closePort](../UPProtocol/Spec/Safety/Custody.lean) puts queued tickets into pending
returns. Repeating a close leaves that debt unchanged. The closed flag stops ingress.
Joining also requires callback completion and an empty physical ticket ledger.
[The conservation proofs](../UPProtocol/Thm/Safety/Custody.lean) count quarantined
items once inside the pending total. Sealing each direction captures its own last
ordinal. Confirmation releases occupancy while lifetime issuance stays spent.
