# Basics in Lean 4

The model covers the snapshot at tree `c3ac9583e4410d10fb414bd87de44a0c53325c8e`. Import `UPProtocol.Basics` and open that namespace. The entry point imports all seven modules. Each module ends with executable examples. Run `lake build UPProtocol.Basics` with Lean 4.36.0 to recheck the proofs and examples.

## Read a message in three steps

1. **Decode and check the address.** `UUri.fromFields?` checks widths against the current five-field descriptor. A raw instance of zero fits but fails `wellFormed`. `parse?` accepts mixed-case and padded hex within width. `canonical?` emits uppercase minimal hex and preserves the host spelling. `accepts` tests wildcards only on the pattern side.
2. **Validate one message.** Call `UMessage.canSend` with the pinned W3C Level 3 traceparent validator. The examples supply a fixture for that external predicate. The check preserves an explicitly empty payload and treats every in-range encoding opaquely. Platform authorization runs separately. The model takes decoded enum values and width-checked fields as inputs. It covers neither raw protobuf parsing nor registry allocation.
3. **Check a response in context.** `UMessage.producedResponse` uses both messages, the handler outcome and an optional decoded error detail code. It checks return addresses, a distinct response ID, copied request ID, priority, TTL and explicit status. The caller supplies the decoded detail code when a UStatus is present. Payload bytes are opaque. A missing response status is interpreted as `Ok` on receipt. An originating provider must set it.

| Message | Concrete source | Sink | Additional checks |
| --- | --- | --- | --- |
| Publish | Topic | Absent or nonempty concrete authority with four numeric wildcards | No request or response fields |
| Notification | Topic | Concrete resource zero | No request or response fields |
| Request | Resource zero | Concrete method | Explicit CS4 or higher and positive TTL. Only requests allow token and permission level |
| Response | Method | Concrete resource zero | UUIDv7 reqid and no credentials. The provider also copies the valid request's priority and TTL |

The closed send set in `basics/uattributes.adoc` deliberately permits zero TTL on a response and applies the priority floor directly only to a request. `copied_rpc_ready` proves why a conforming response still has that floor and a positive TTL. The source chapter for priorities in this tree is `basics/upriority.adoc`.

## Three time decisions

`V7.pack` places the 48-bit Unix time, version 7, 12-bit counter, RFC variant and 62-bit entropy in two words. `V7.fresh` proves strict order over successful steps of one issuer. Global uniqueness requires deployment assumptions.

`UUID.expired` uses mathematical addition on the receiver clock. A message created at 1000 with TTL 500 is timely at 1500 and expired at 1501. Zero and omitted TTL never expire. A response created at 1490 with that same TTL is still timely at 1501. The caller's original invocation may already have expired. `deadlineResult` isolates just that time gate for an active call on its chosen clock. It uses the acceptance event and maps a late attempt to `DeadlineExceeded`. The model assumes the clocks used for each comparison are comparable.

## Storage and heap checks

- **Ownership.** Each machine represents one object with authenticated actors and live handle identities. A denied step returns `none`. Owned send failure preserves caller ownership. Zero-Copy failure reclaims the slot. Publication ends write access. Separate lease identities allow shared reads and even one outstanding lease blocks reclamation. A decoded value has its own exclusive cell.
- **Startup.** `Startup.permanent` covers arbitrary sequences of events after one atomic sealing cut, including failure of a multi-transport transition. It freezes linked capacity, placements and setup registrations. An already admitted return can still grow retained backing. The model takes trigger events and prechecked aligned regions as inputs. Concurrent ordering inside sealing, machine arithmetic and runtime activation are outside this sequential proof.
- **Heap.** `Heap.Route.check` derives the maximum across the binding, used directions and used providers. A declaration includes all reached dependencies, including decoded-value destruction. Its policy bits stand for external disclosure checks, including explicit unknown answers. They establish no stronger guarantee. The transition model assumes prior setup, ending-path and guarantee checks. Class 2 is permitted middleware activity, including on native routes. Class 3 is serialized allocation. The Prelude constructor name does not imply unlimited demand.
- **Accounting.** `Heap.conserved` treats a named permit as a declaration with a finite envelope. With eight active records, two overlapping records and 128 bytes each, the live and peak bounds are 1024 and 1280 bytes. The ledger assumes one equal-sized unit per fresh ticket and an authenticated completion. Deferral keeps the charge. Exhaustion refuses a new charge without freeing a held one. The proof gives a bound on charges, independent of actual allocator availability.

## Specification findings

The numbered source comments mark choices used in this model. The accompanying findings file records the exact clauses and proposed clarifications.

| ID | Issue and interpretation |
| --- | --- |
| L01-GAP-01 | The UUID layout alone cannot ensure global freshness. The issuer retains state and rejects rollback or counter exhaustion. |
| L01-GAP-02 | The priority enum has implicit presence. Zero means unset on decode. Unknown nonzero tags remain outside the typed input. |
| L01-GAP-03 | The resource chapters require a named recoverable refusal. The model projects local exhaustion to `ResourceExhausted`. |
| L01-GAP-04 | A serialized wire or provider declaring Class 2 introduces a permit linkage question. Any used Class 2 contribution requires a complete permit here. |
| L01-GAP-05 | Simultaneous transition defects have no specified diagnostic order. The model reports one applicable cause deterministically. |

## Declaration index

Paths are relative to the frozen specification. Identifiers in each row trace to the listed `oft-sid` items. Names are relative to `UPProtocol.Basics`. Private fixtures are grouped with the rules they illustrate. Decidability instances implement the corresponding predicates.

The wire fields come from `up-core-api/uprotocol/v1/uri.proto`, `uuid.proto`, `uattributes.proto`, `umessage.proto`, `ucode.proto` and `ustatus.proto` in that directory.

### [UUri](../UPProtocol/Basics/UUri.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Id16`, `UUri` | `basics/uri.adoc` — `dsn~uri-data-model-naming~3`, `dsn~uri-data-model-implemented~1` |
| `UUri.anyAuthority`, `UUri.anyId`, `UUri.anyVersion`, `UUri.all` | `basics/uri.adoc` — `dsn~uri-pattern-authority-wildcard~1`, `dsn~uri-pattern-type-wildcard~1`, `dsn~uri-pattern-instance-wildcard~1`, `dsn~uri-pattern-version-wildcard~1`, `dsn~uri-pattern-resource-wildcard~1` |
| `UUri.fromFields?`, `UUri.widths` | `basics/uri.adoc` — `req~uri-data-model-proto-read-width-type-id~1`, `req~uri-data-model-proto-read-width-instance-id~1`, `req~uri-data-model-proto-read-width-version-major~1`, `req~uri-data-model-proto-read-width-resource-id~1`, `dsn~uri-schema-generation-no-range-check~1` |
| `UUri.hostChar`, `UUri.ipv4Tail`, `UUri.h16`, `UUri.groups`, `UUri.ipv6`, `UUri.ipvFuture`, `UUri.hostOnly` | `basics/uri.adoc` — `dsn~uri-host-only~3`, `dsn~uri-host-only-reject~1` |
| `UUri.wellFormed` | `basics/uri.adoc` — `dsn~uri-authority-name-length~2`, `dsn~uri-entity-instance-id~2`, `dsn~uri-entity-instance-id-reject~1`<br>`basics/uattributes.adoc` — `def~umessage-send-validation-set~1` |
| `UUri.hex`, `UUri.canonical?`, `UUri.isCanonical`, `UUri.canonical_checked` | `basics/uri.adoc` — `dsn~uri-scheme~2`, `dsn~uri-authority-empty~1`, `dsn~uri-authority-non-empty-from-uuri~1`, `dsn~uri-path-mapping~4`, `dsn~uri-path-leading-zeros~1`, `dsn~uri-path-ue-type-id-base16~1`, `dsn~uri-path-ue-instance-id-base16~1`, `dsn~uri-path-ue-version-major-base16~1`, `dsn~uri-path-resource-id-base16~1` |
| `UUri.segment?`, `UUri.parse?`, `UUri.localMethod` | `basics/uri.adoc` — `dsn~uri-relative-ref-accepted~1`, `dsn~uri-path-accept-lowercase~1`, `dsn~uri-scheme-reject~1`, `dsn~uri-no-query-reject~1`, `dsn~uri-no-fragment-reject~1`, `dsn~uri-host-only-reject~1`, `dsn~uri-path-mapping~4` |
| `UUri.reply`, `UUri.method`, `UUri.topic`, `UUri.resource_partition` | `basics/uattributes.adoc` — `dsn~up-attributes-request-source~3`, `dsn~up-attributes-request-sink~3`, `dsn~up-attributes-publish-source~3`, `dsn~up-attributes-notification-source~3`, `dsn~up-attributes-notification-sink~3`, `dsn~up-attributes-response-source~3`, `dsn~up-attributes-response-sink~3`<br>`basics/uri.adoc` — `dsn~uri-pattern-resource-wildcard~1` |
| `UUri.Concrete`, `UUri.Matches`, `UUri.accepts`, `UUri.accepts_iff`, `UUri.reflexive`, `UUri.universal`, `UUri.concrete_exact`, `UUri.resource_mismatch` | `basics/uri.adoc` — `dsn~uri-pattern-matching~4` |

### [UUID](../UPProtocol/Basics/UUID.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `UUID` | `basics/uuid.adoc` — `req~uuid-type~2`<br>`basics/uuid.adoc` — `req~uuid-proto-read~1` |
| `V7`, `UUID.version`, `UUID.variant`, `UUID.isV7`, `V7.pack`, `V7.valid_pack`, `V7.payload_pack`, `V7.sample` | `basics/uuid.adoc` — `req~uuid-type~2`<br>`basics/uuid.adoc` — `dsn~uuid-spec~2` |
| `UUID.timestamp`, `V7.timestamp_pack` | `basics/uuid.adoc` — `dsn~uuid-spec~2`<br>`basics/uattributes.adoc` — `dsn~up-attributes-creation-time~1` |
| `UUID.expired`, `UUID.never_expires`, `UUID.timely`, `UUID.expired_iff` | `basics/uattributes.adoc` — `dsn~up-attributes-creation-time~1`, `dsn~up-attributes-ttl-timeout~2`, `dsn~up-attributes-ttl~2`, `dsn~up-attributes-ttl-default~1` |
| `UUID.key`, `V7.later_key`, `V7.next?`, `V7.next_increases`, `V7.Advances`, `V7.fresh`, `V7.first`, `V7.lastTick` | `basics/uuid.adoc` — `dsn~uuid-spec~2`<br>`basics/uattributes.adoc` — `dsn~up-attributes-id~2` |

### [UAttributes](../UPProtocol/Basics/UAttributes.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Scalar32`, `UAttributes` | `basics/uattributes.adoc` — `req~uattributes-data-model-impl~3` |
| `encodingId?` | `basics/uattributes.adoc` — `req~uattributes-data-model-proto-read-width~1`<br>`basics/uattributes.adoc` — `dsn~up-attributes-payload-encoding-id-range~1` |
| `UMessage` | `basics/umessage.adoc` — `req~umessage-data-model-impl~1` |
| `UAttributes.effectivePriority` | `basics/upriority.adoc` — `dsn~upriority-default-class~1` |
| `UAttributes.originatePriority`, `UAttributes.no_repair`, `UAttributes.rpcReady`, `UAttributes.request_required` | `basics/uattributes.adoc` — `dsn~up-attributes-request-priority-default~1`, `dsn~up-attributes-request-priority-no-repair~1`, `dsn~up-attributes-request-priority~2`, `dsn~up-attributes-default-not-supplied-on-receipt~1`, `dsn~up-attributes-request-ttl~2` |
| `UAttributes.effectiveStatus` | `basics/uattributes.adoc` — `dsn~up-attributes-response-commstatus-default~1` |
| `UAttributes.endpoint`, `UAttributes.endpoint_iff` | `basics/uattributes.adoc` — `dsn~up-attributes-request-source~3`, `dsn~up-attributes-request-sink~3`, `dsn~up-attributes-publish-source~3`, `dsn~up-attributes-notification-source~3`, `dsn~up-attributes-notification-sink~3`, `dsn~up-attributes-response-source~3`, `dsn~up-attributes-response-sink~3`<br>`basics/uri.adoc` — `dsn~uri-pattern-matching~4`<br>`basics/uattributes.adoc` — `def~umessage-send-validation-set~1` |
| `UAttributes.publishSink` | `basics/uattributes.adoc` — `dsn~up-attributes-publish-sink-authority~1`, `dsn~up-attributes-publish-sink-wildcards~1`, `dsn~up-attributes-publish-sink-authority-concrete~1` |
| `UAttributes.noResponseFields`, `UAttributes.noRequestFields`, `UAttributes.response_exclusive`, `UAttributes.response_required` | `basics/uattributes.adoc` — `dsn~up-attributes-publish-field-exclusivity~1`, `dsn~up-attributes-notification-field-exclusivity~1`, `dsn~up-attributes-request-field-exclusivity~1`, `dsn~up-attributes-response-field-exclusivity~1`<br>`basics/uattributes.adoc` — `def~umessage-send-validation-set~1` |
| `UAttributes.shape` | `basics/uattributes.adoc` — `def~umessage-send-validation-set~1`<br>`basics/uattributes.adoc` — `dsn~up-attributes-type-present~1`, `dsn~up-attributes-publish-type~2`, `dsn~up-attributes-notification-type~2`, `dsn~up-attributes-request-type~2`, `dsn~up-attributes-response-type~2`<br>`basics/uattributes.adoc` — `dsn~up-attributes-request-source~3`, `dsn~up-attributes-request-sink~3`, `dsn~up-attributes-publish-source~3`, `dsn~up-attributes-notification-source~3`, `dsn~up-attributes-notification-sink~3`, `dsn~up-attributes-response-source~3`, `dsn~up-attributes-response-sink~3` |
| `UAttributes.valid`, `UAttributes.common_fields` | `basics/uattributes.adoc` — `def~umessage-send-validation-set~1`<br>`basics/uattributes.adoc` — `dsn~up-attributes-id~2`, `dsn~up-attributes-traceparent~2`, `dsn~up-attributes-payload-encoding-id~2`<br>`basics/uuid.adoc` — `dsn~uuid-spec~2` |
| `UAttributes.opaque_encoding` | `basics/uattributes.adoc` — `dsn~up-attributes-payload-encoding-id-not-rejected~1`, `dsn~up-attributes-payload-encoding-id-not-rejected-unassigned~1`, `dsn~up-attributes-payload-encoding-id-not-rejected-private~1`, `dsn~up-attributes-payload-encoding-id-not-rejected-unknown~1` |
| `UAttributes.copies`, `UAttributes.copied_rpc_ready` | `basics/uattributes.adoc` — `dsn~up-attributes-response-correlation-id~2`, `dsn~up-attributes-response-priority~2`, `dsn~up-attributes-response-ttl~2`<br>`basics/uattributes.adoc` — `dsn~up-attributes-request-priority~2`, `dsn~up-attributes-request-ttl~2`, `dsn~up-attributes-id~2`<br>`up-l2/api.adoc` — `dsn~communication-layer-rpc-server-send-response~1` |
| `UAttributes.timedOut`, `UAttributes.expiry_independent` | `basics/uattributes.adoc` — `dsn~up-attributes-creation-time~1`, `dsn~up-attributes-ttl-timeout~2`, `dsn~up-attributes-ttl~2`, `dsn~up-attributes-ttl-default~1` |
| `UMessage.canSend`, `UMessage.parameterResult` | `basics/uattributes.adoc` — `def~umessage-send-validation-set~1`<br>`up-l1/utransport.adoc` — `dsn~utransport-send-error-invalid-parameter~2` |
| `UMessage.producedResponse`, `UMessage.provider_sets_status` | `basics/uattributes.adoc` — `dsn~up-attributes-response-correlation-id~2`, `dsn~up-attributes-response-priority~2`, `dsn~up-attributes-response-ttl~2`<br>`basics/error_model.adoc` — `dsn~service-error-model-success-payload~1`, `dsn~service-error-model-success-commstatus~1`, `dsn~service-error-model-error-response~2`, `dsn~service-error-model-error-status-code~1` |
| `deadlineResult`, `deadline_accepts`, `deadline_refuses`, `deadline_tie` | `basics/operations.adoc` — `def~sdk-operation-vocabulary~1`<br>`up-l2/execution/operation-kinds-and-waits.adoc` — `req~sdk-owned-frame-sdk-wait-refuse-after-deadline~1`, `req~sdk-owned-frame-sdk-wait-keep-committed-result~1`<br>`up-l2/api.adoc` — `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~1`, `dsn~communication-layer-rpc-client-deadline-clock~1` |
| `traceFixture`, `event`, `caller`, `method`, `firstId`, `nextId`, `badId`, `pub`, `note`, `req`, `res`, `send`, `call`, `answer` | `basics/uattributes.adoc` — `def~umessage-send-validation-set~1`<br>`basics/uattributes.adoc` — `dsn~up-attributes-response-correlation-id~2`, `dsn~up-attributes-response-priority~2`, `dsn~up-attributes-response-ttl~2` |

### [OwnershipAndResources](../UPProtocol/Basics/OwnershipAndResources.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Ownership.Owner`, `Ownership.Exclusive`, `Ownership.Action`, `Ownership.step`, `Ownership.exclusive`, `Ownership.no_regrant`, `Ownership.a`, `Ownership.b` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner~1`, `req~sdk-owned-frame-one-owner-decoded-value~1`<br>`basics/ownership.adoc` — `req~sdk-owned-frame-held-not-reached~1`, `req~sdk-owned-frame-held-not-reused~1`, `req~sdk-owned-frame-held-not-ended~1` |
| `Ownership.ownedSend`, `Ownership.owned_outcomes` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner~1` |
| `Ownership.Lease`, `Ownership.Slot`, `Ownership.SlotOp`, `Ownership.l₁`, `Ownership.l₂`, `Ownership.publish`, `Ownership.shared` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner~1`, `req~sdk-owned-frame-one-owner-decoded-value~1`<br>`basics/ownership.adoc` — `req~sdk-owned-frame-one-owner-receive-lease~1` |
| `Ownership.Slot.step`, `Ownership.Slot.Safe`, `Ownership.Slot.step_safe`, `Ownership.Slot.one_receiver`, `Ownership.Slot.run`, `Ownership.Slot.run_safe` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner-receive-lease~1`<br>`basics/ownership.adoc` — `req~sdk-owned-frame-held-not-reached~1`, `req~sdk-owned-frame-held-not-reused~1`, `req~sdk-owned-frame-held-not-ended~1` |
| `Ownership.Slot.lease_protects`, `Ownership.Slot.release_preserves` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner-receive-lease~1`<br>`basics/ownership.adoc` — `req~sdk-owned-frame-held-not-reused~1`, `req~sdk-owned-frame-held-not-ended~1` |
| `Ownership.Slot.failed_send_reclaims` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner~1` |
| `Ownership.Slot.decode` | `basics/ownership.adoc` — `req~sdk-owned-frame-one-owner-receive-lease~1`, `req~sdk-owned-frame-one-owner-decoded-value~1`, `req~sdk-owned-frame-held-not-reached~1` |

### [Startup](../UPProtocol/Basics/Startup.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Startup.Figures`, `Startup.Phase`, `Startup.State`, `Startup.Event`, `Startup.start`, `Startup.setup`, `Startup.locked` | `basics/resources/startup-memory.adoc` — `req~sdk-memory-sealing-terms~1`<br>`basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealed-frozen~1`, `req~sdk-memory-sealed-no-link-region~1`, `req~sdk-memory-sealed-no-figure-change~1`, `req~sdk-memory-sealed-no-record-setup~1` |
| `Startup.Trigger`, `Startup.seal_complete` | `basics/resources/startup-memory.adoc` — `req~sdk-memory-sealed~1`, `req~sdk-memory-sealed-on-enter-runtime-all-success~1`, `req~sdk-memory-sealed-on-enter-runtime-all-failure~1`<br>`basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealing-completes-in-time~1`, `req~sdk-memory-sealing-completes-before-enter-all-returns~1` |
| `Startup.returned`, `Startup.late_return` | `basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealing-unlinked-not-placed~1`, `req~sdk-memory-sealing-unlinked-placement-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`, `req~sdk-memory-sealing-unlinked-reported-apart~1` |
| `Startup.Result`, `Startup.step`, `Startup.sealed_refusal` | `basics/resources/startup-memory.adoc` — `req~sdk-memory-sealed-placement-refused~1`, `req~sdk-memory-sealed-placement-refusal-changes-nothing~1`, `req~sdk-memory-sealed-no-source-request~1`, `req~sdk-memory-sealed-no-provider-request~1`, `req~sdk-memory-sealed-setup-refused~1`<br>`basics/resources/modes-and-lifetimes.adoc` — `req~sdk-mode-no-setup-at-runtime~1` |
| `Startup.run`, `Startup.frozen_step`, `Startup.permanent` | `basics/resources/startup-memory.adoc` — `req~sdk-memory-sealed-permanent~1`, `req~sdk-memory-sealed-no-unseal-operation~1`<br>`basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealed-frozen~1`, `req~sdk-memory-sealed-no-link-region~1`, `req~sdk-memory-sealed-no-figure-change~1`, `req~sdk-memory-sealed-no-record-setup~1`<br>`basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealing-admissions-ordered~1` |
| `Startup.within_capacity` | `basics/resources/startup-memory.adoc` — `req~sdk-memory-placement-checked~1`, `req~sdk-memory-within-region~1`, `req~sdk-memory-refused-not-exposed~1` |

### [Permits](../UPProtocol/Basics/Permits.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Heap.Policy`, `Heap.Policy.complete` | `basics/resources/shared-sets.adoc` — `def~sdk-heap-five-part-wire-policy-set~1`, `def~sdk-heap-five-part-binding-policy-set~1`, `def~sdk-heap-five-part-provider-policy-set~1`<br>`basics/resources/heap-policies.adoc` — `req~sdk-heap-five-part-policy~1`, `req~sdk-heap-five-part-binding-exhaustion~1`, `req~sdk-heap-five-part-provider-exhaustion~1` |
| `Heap.Envelope`, `Heap.Envelope.peak`, `Heap.Envelope.liveBytes`, `Heap.Envelope.peakBytes`, `Heap.byte_bounds`, `Heap.small` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit-envelope-identified~1`, `req~sdk-heap-class2-permit-envelope-finite~1`, `req~sdk-heap-class2-permit-envelope-peak-evidenced~1`, `req~sdk-heap-class2-permit-envelope-live-evidenced~1` |
| `Heap.Permit`, `Heap.Permit.complete`, `Heap.permit` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit~1`, `req~sdk-heap-class2-permit-build~1`, `req~sdk-heap-class2-permit-version~1`, `req~sdk-heap-class2-permit-configuration~1`, `req~sdk-heap-class2-permit-operations~1`, `req~sdk-heap-class2-permit-domain~1`, `req~sdk-heap-class2-permit-envelope-no-count-only~1`, `req~sdk-heap-class2-permit-policy~1`<br>`basics/resources/shared-sets.adoc` — `def~sdk-heap-class2-permit-set~1` |
| `Heap.Ticket`, `Heap.Book`, `Heap.Operation`, `Heap.Book.liveCount`, `Heap.Book.Valid`, `Heap.initial`, `Heap.reserve`, `Heap.step`, `Heap.reserve_valid`, `Heap.step_valid`, `Heap.run`, `Heap.conserved`, `Heap.active`, `Heap.overlap`, `Heap.steady`, `Heap.full` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit-envelope-identified~1`, `req~sdk-heap-class2-permit-envelope-finite~1`, `req~sdk-heap-class2-permit-envelope-peak-evidenced~1`, `req~sdk-heap-class2-permit-envelope-live-evidenced~1` |
| `Heap.underPermit`, `Heap.permit_valid` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit-envelope-identified~1`, `req~sdk-heap-class2-permit-envelope-finite~1`, `req~sdk-heap-class2-permit-envelope-peak-evidenced~1`, `req~sdk-heap-class2-permit-envelope-live-evidenced~1`<br>`basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit-domain~1`, `req~sdk-heap-class2-permit-operations~1` |
| `Heap.Outcome`, `Heap.exhaustion`, `Heap.Outcome.code`, `Heap.full_code` | `basics/resources/resource-guarantees.adoc` — `req~sdk-guarantee-recoverable-exhaustion~1`<br>`basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit-envelope-identified~1`, `req~sdk-heap-class2-permit-envelope-finite~1`, `req~sdk-heap-class2-permit-envelope-peak-evidenced~1`, `req~sdk-heap-class2-permit-envelope-live-evidenced~1` |
| `Heap.provider_refused` | `basics/resources/memory-provider-refusals.adoc` — `req~sdk-owned-frame-provider-failure~1`, `req~sdk-owned-frame-provider-failure-cause~1`, `req~sdk-owned-frame-provider-failure-keeps-owned~1`, `req~sdk-owned-frame-provider-refusal-keeps-held-unchanged~1` |
| `Heap.deferred_charged` | `basics/resources/heap-allocators-and-cleanup.adoc` — `req~sdk-heap-pending-cleanup-charged~1`, `req~sdk-heap-pending-cleanup-charged-binding~1` |

### [HeapClasses](../UPProtocol/Basics/HeapClasses.lean)

| Lean declarations | Frozen clauses |
| --- | --- |
| `Heap.rank`, `Heap.highest`, `Heap.highest_iff`, `Heap.includes_each`, `Heap.Route.rank_unique` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`, `req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1` |
| `Heap.Part`, `Heap.Source`, `Heap.Use`, `Heap.RouteKind`, `Heap.Route` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-declared~1`, `req~sdk-heap-wire-declares~1`, `req~sdk-heap-binding-declares~1`, `req~sdk-heap-provider-declares~1`, `req~sdk-heap-decoded-release-declared~1` |
| `Heap.Reason`, `Heap.Verdict` | `basics/resources/heap-refusals-and-reports.adoc` — `req~sdk-heap-native-allocation-route-named~1`, `req~sdk-heap-native-allocation-reason-named~1`, `req~sdk-heap-missing-class-route-named~1`, `req~sdk-heap-missing-class-reason-named~1`<br>`basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`, `req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1` |
| `Heap.Part.complete`, `Heap.Route.complete` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-provider-declares-policy~1`, `req~sdk-heap-class3-named~1`, `req~sdk-heap-class3-binding-named~1`, `req~sdk-heap-class3-wire-domain-named~1`, `req~sdk-heap-class3-binding-domain-named~1`<br>`basics/resources/heap-refusals-and-reports.adoc` — `req~sdk-heap-missing-class-refused~1` |
| `Heap.Route.used`, `Heap.Route.parts`, `Heap.Route.derived?`, `Heap.Route.covers_parts`, `Heap.Route.unused_ignored` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`, `req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1` |
| `Heap.Route.needsPermit`, `Heap.Route.permit_survives` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-checked~1`, `req~sdk-heap-class2-permit~1`<br>`basics/resources/heap-refusals-and-reports.adoc` — `req~sdk-heap-missing-class-refused~1` |
| `Heap.Route.nativeConflict`, `Heap.Route.native_inputs` | `basics/resources/heap-classes-and-permits.adoc` — `def~p1-native-class2-permit~1`<br>`basics/resources/heap-refusals-and-reports.adoc` — `req~sdk-heap-native-allocation-refused~1` |
| `Heap.Route.check`, `Heap.Route.admitted_exact` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`, `req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1`<br>`basics/resources/heap-refusals-and-reports.adoc` — `req~sdk-heap-missing-class-refused~1`, `req~sdk-heap-undeclared-allocation-refused~1`, `req~sdk-heap-native-allocation-refused~1`<br>`basics/configurations.adoc` — `req~sdk-owned-frame-extension-admitted-by-declaration~1`, `req~sdk-owned-frame-extension-admitted-by-setup-checks~1` |
| `Heap.policy`, `Heap.noHeap`, `Heap.middleware`, `Heap.allocator`, `Heap.permit`, `Heap.native`, `Heap.permitted`, `Heap.mixed` | `basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-route-class-derived~1`, `req~sdk-heap-route-class-from-binding~1`, `req~sdk-heap-route-class-from-providers~1`, `req~sdk-heap-route-class-checked~1` |
