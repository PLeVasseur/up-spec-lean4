# Transport from validation to release

This chapter uses the sealed W637 up-spec tree
`92fa3d1590e9fcaf66719a35d1197ec89a2db983`. Start with the
[executable rules](../UPProtocol/Spec/Transport.lean),
[proofs](../UPProtocol/Thm/Transport.lean) and
[worked traces](../UPProtocol/Examples/Transport.lean).
Import `UPProtocol.Spec.Transport` to evaluate the model. Run `./scripts/verify.sh` from the
Lean project root to build the traces and audit theorem dependencies. A `#guard` checks one
calculation. A theorem covers its stated premises. Neither establishes SDK conformance.

## Classic delivery and binding projections

Follow the [validation and listener traces](../UPProtocol/Examples/Transport.lean#L37).
[Message.valid](../UPProtocol/Spec/Transport/Message.lean#L219) distinguishes absent payload
from present empty bytes. The encoding must agree with presence.
[Classic.gate](../UPProtocol/Spec/Transport/Classic.lean#L108) checks validation before any
earlier destination requirement, intrinsic mapping domain, authority and negotiated limits.
A successful asynchronous completion establishes handover. An error can follow exposure.
Pull scans in arrival order. Unregistration waits for owed calls and other running invocations.
The caller can finish its own callback after successful unregistration.

The [binding vectors](../UPProtocol/Examples/Transport.lean#L82) check signed CloudEvents limits,
content type, MQTT properties, TTL conversion and resubscription. Zenoh uses one buffer with
version byte 1 followed immediately by the protobuf attributes. The 40-byte W637 fixture tests
framing in both directions using a supplied codec. Classic iceoryx2 derives the method name
from the sink. Its shared-memory type and release evidence comes from the deployment.
Authentication, complete protobuf codecs, discovery, broker operation and QoS scheduling
remain external inputs.

## Ownership, crossings and teardown

A [route handle](../UPProtocol/Spec/Transport/Routes.lean#L273) carries setup evidence.
The [copy adapter](../UPProtocol/Spec/Transport/Adapter.lean#L127) preserves the source on
local refusal. This implementation consumes the source on crossing, ends a lost downstream
copy and reports the original downstream outcome. The
[Owned traces](../UPProtocol/Examples/Transport.lean#L149) distinguish this choice from a
lost acknowledgement on direct send, which can expose a copy while permitting a retry.
[consume_once](../UPProtocol/Thm/Transport/Custody.lean#L184) bounds the number of successes
on the same handle. Releasing a frame ends its read authority.

In the [loan traces](../UPProtocol/Examples/Transport.lean#L246), recording one byte in an
eight-byte grant leaves seven bytes to initialize or surrender. Shortening transfers the
suffix to the binding, which zeroes it here. `send_initialized` covers every writable index.
Fixed sizing requires the recorded present length to equal the request even on a rounded
grant. A 64-byte grant can carry a 48-byte request recorded as 48.
[submit](../UPProtocol/Spec/Transport/ZeroCopy.lean#L224) exposes only the logical body.
Before exposure, link failure frees the grant for reuse on the same open route.

A pool binds its route and capability. Generations are unbounded, with an epoch and tag
projection. Logical byte addresses pair a route arena with a relative offset. A concrete
embedding must allocate disjoint arenas and avoid reusing a live identity. A stale route
fails lookup. An unknown receiver on an open route gives `InvalidArgument`.
Pending cleanup and each remaining receiver ticket keep backing pinned through close.

[raw_history_pins](../UPProtocol/Thm/Transport/ZeroCopy.lean#L426) preserves the borrowed
callback invariant through raw events.
[callback_progress](../UPProtocol/Thm/Transport/ZeroCopy.lean#L190)
proves that a running borrowed return commits and moves its ticket to pending.
`history_consistent` covers the full ledger on checked `advance`. Inspect `outcome` to distinguish
a rejected successor from an unchanged state. `cooperative_schedule` supplies one cleanup
sequence under its premises. Fairness and real memory isolation require separate evidence.

## Physical samples and metadata

The binding first validates the physical envelope. Only metadata bytes and the verified
physical length cross the [transfer boundary](../UPProtocol/Spec/Transport/Metadata.lean#L26).
The selected format requires explicit payload presence and wire, family and layout identifiers.
[admission](../UPProtocol/Spec/Transport/Metadata.lean#L78) checks decoding, required fields,
physical presence, route compatibility and filters in that order. A failed decision cannot
yield a payload view. The decoder is external. Counts identify the binding or the element.

The [LoLa traces](../UPProtocol/Examples/Transport.lean#L353) exercise the 24-byte header,
alignment, UTF-8 hints, whole-sample retention and later delivery. Receive and revisit use
the same setup. Hints can steer retention. Metadata determines the delivered addresses.
The neutral profile allows shortening. [rust_length](../UPProtocol/Thm/Transport/LoLa.lean#L115)
ties Rust emission to the acquired request, including the distinction between absent and empty.

The [iceoryx2 traces](../UPProtocol/Examples/Transport.lean#L443) use a 40-byte native-order
header. [configure](../UPProtocol/Spec/Transport/ReturnBank.lean#L196) checks uniform queue
storage for S endpoints, submission capacity Q, publisher slots N and completion capacity
Kc ≥ N, with 64-bit bounds on the modeled arithmetic. The smaller `initial` fixtures isolate
the return machine. Endpoint provisioning, memory mappings, allocator overhead, activation
resources, ABI and the release pin for iceoryx2 0.9.3 require external evidence.

T debits H before reservation and pins the endpoint before removing the queue head.
[receiveHead](../UPProtocol/Spec/Transport/ReturnBank.lean#L536) assumes the supplied frame
lookup is immutable for the sample identity. A refusal counts once and publishes READY
with the pin and credit intact. The lower-level `pop` event models custody alone.
The worker commits the return, releases producer authority, disarms, removes the pin and
publishes DONE in separate steps. Collection frees a publisher position. The 32-bit tally
wraps independently of the tenure. Histories record observations outside the finite queues.

[grantee_progress](../UPProtocol/Thm/Transport/Iceoryx2.lean#L304) proves the checked commit
updates both records given real lookups, matching tenure and grant, a valid bank and space.
`commit_valid` proves preservation before the final check. Raw proposal histories preserve
[repayment uniqueness](../UPProtocol/Thm/Transport/Iceoryx2.lean#L392) and
[queue bounds](../UPProtocol/Thm/Transport/Iceoryx2.lean#L469).
`history_valid` covers the full checked machine. These are atomic interleaving results.
They assume the stated visibility of events and do not establish eventual scheduling.

## SOME/IP

Follow the [wire traces](../UPProtocol/Examples/Transport.lean#L574) for one deployed address.
[deploy](../UPProtocol/Spec/Transport/Correlation.lean#L276) checks actual delivery support,
an explicit RPC reuse boundary and identifier tables. Answer affinity selects association.
The deployed direct identifier joins any sibling uses supplied by the deployment before
collision checks. Request preparation requires a checked deployment. The lower-level `assign`
operation isolates session choice. A held candidate blocks the call without skipping.

The first four bytes identify an SD candidate before application framing. The SD header
precedes the stack's remaining checks. Only an admitted subscription NACK is counted.
Stack checks, reassembly, association identity, monotonic observations of Unix time and
transfer outcomes are inputs. Inbound Publish always omits the sink. Event priority defaults
to CS1 and request priority to CS4. Notification requires peer availability and subscription
before session advance. Publish permits zero subscribers.

Each activation fixes a deadline. `retry_claims` demonstrates two live attempts for one UUID.
`cycle_counterexample` demonstrates aliasing after an explicitly chosen cycle restart with lost
sequence state. [settleRequest](../UPProtocol/Spec/Transport/Translator.lean#L230) and `tick`
both drain a pending FW11 offer through actual delivery. A full FIFO gives one counted
failure. [timeout_not_retried](../UPProtocol/Thm/Transport/SomeIp.lean#L284) proves that a
second offer for that tenure leaves the resulting service unchanged.

## W637 decisions from A07

Paths below are relative to `up-l1/` unless a safety prefix is specified. Each Lean module
header also lists exact `oft-sid` references. Two observations need care when reading W637.

- **U02** — `utransport.adoc:772-781`. The two MUST conditions overlap literally. Line 776
  explicitly selects `InvalidArgument` for an invalid filter pair. The
  [witness and laws](../UPProtocol/Thm/Transport/Classic.lean#L119) reserve `NotFound` for
  a valid unknown tuple on a push-capable transport.
- **U05** — `bindings/mqtt_5.adoc:109-113,180-185` omits empty token and traceparent.
  `utransport.adoc:183` requires preservation. Both protobuf strings have optional presence.
  [Two valid Publish inputs](../UPProtocol/Thm/Transport/Classic.lean#L166) give the same
  packet. `mqtt_strings` proves exact property lookup when neither field is present empty.

The other seven observations have a direct W637 disposition.

- **U01** — `bindings/someip/reverse-entry-lifecycle.adoc:740-749` permits a reconnect
  claim at equality under cycle or bound D. Expiry requires a strictly later observation.
- **U03** — Under `safety/requirements/up-rust/up-l1/bindings/iceoryx2/`,
  `pre-pop-and-drop-publication.adoc:76` debits H first. An empty pop rolls back without DONE.
- **U04** — `bindings/cloudevents.adoc:38-42` preserves explicit zero TTL when known.
  An implicit proto3 zero maps to omission.
- **U06** — `bindings/mqtt_5.adoc:145-190` conditions formatting on presence. A sinkless
  Publish omits property 4.
- **U07** — `bindings/iceoryx2.adoc:259-265` uses source resource zero for a specific method.
- **U08** — `utransport-owned/receive-and-teardown.adoc:791-792` leaves unsupported direct
  calls on missing routes outside mandatory status rules. This binding uses the suggested
  `Unimplemented`. The Library checks missing routes first.
- **U09** — `bindings/lola/routing-hints-and-general-rules.adoc:236-272` requires envelope
  checks independently of steering. A short header always fails.

## Selected W637 source anchors

- `basics/uattributes.adoc:857` · `def~umessage-send-validation-set~1`
- `up-l1/utransport.adoc:252` · `dsn~utransport-send-refusal-order~1`
- `up-l1/bindings/common.adoc:77` · `req~binding-lending-initialized-extent~1`
- `up-l1/bindings/zerocopy.adoc:762` · `req~binding-lending-loan-surrendered-zeroed~1`
- `up-l1/bindings/zenoh.adoc:54` · `dsn~up-transport-zenoh-attributes-version-order~1`
- `up-l1/bindings/someip/uuids.adoc:717` · `dsn~up-transport-someip-boundary-missing-refused~1`
- `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc`
  at line 463
  · `req~ssr-metadata-checks-ordered~1`
- `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc:134`
  · `req~ssr-binding-iceoryx2-completion-queue-bound~1`
