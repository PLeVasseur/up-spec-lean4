# Basics

Read the [executable definitions](../UPProtocol/Spec/Basics.lean) beside the
[proofs](../UPProtocol/Thm/Basics.lean). Run `./scripts/verify.sh` from the Lean
project root. The [walkthrough](../UPProtocol/Examples/Basics.lean) uses
`#guard` for concrete examples. Theorems quantify over the inputs in their statements.
All clause paths below refer to frozen up-spec tree
`c3ac9583e4410d10fb414bd87de44a0c53325c8e`. This model grants zero SDK credit.

## Reading map

| Definition and input boundary | Proven property | Walkthrough section | Frozen clause |
| --- | --- | --- | --- |
| [Prelude](../UPProtocol/Spec/Prelude.lean) defines UCode tags, kinds, priorities, inclusive clocks and three heap classes | [Prelude proofs](../UPProtocol/Thm/Prelude.lean) cover code inversion, CS4 eligibility and deadline edges | Messaging, HeapAdmission | `up-core-api/uprotocol/v1/ucode.proto:23–82`, `uattributes.proto:80–129`, `basics/resources/heap-classes-and-permits.adoc:147–156` |
| [Hex](../UPProtocol/Spec/Basics/Hex.lean) renders bounded fields | [short_minimal](../UPProtocol/Thm/Basics/Hex.lean) bounds width and [parse_canonical](../UPProtocol/Thm/Basics/UUri.lean) inverts the checked writer | Address | `basics/uri.adoc` · `dsn~uri-path-mapping~4`, `dsn~uri-path-leading-zeros~1` |
| [UUri](../UPProtocol/Spec/Basics/UUri.lean) separates raw OCL matching from checked use | [checked_invalid](../UPProtocol/Thm/Basics/UUri.lean) rejects bad candidates even with all wildcards | Address | `basics/uri.adoc` · `dsn~uri-pattern-matching~4`, `dsn~uri-entity-instance-id-reject~1` |
| [UUID](../UPProtocol/Spec/Basics/UUID.lean) separates standalone UUIDs and message generation | [text_round_trip and history_unique](../UPProtocol/Thm/Basics/UUID.lean) cover arbitrary word pairs and serialized issuance respectively | Identifier | `basics/uuid.adoc` · `req~uuid-hex-and-dash-read~1`, `basics/uattributes.adoc` · `dsn~up-attributes-id~2` |
| [Proto](../UPProtocol/Spec/Basics/Proto.lean) takes an explicit descriptor | [uuid_round_trip and varint_inverse](../UPProtocol/Thm/Basics/Proto.lean) check fixed64 and unsigned encoding | Encoding | `basics/uuid.adoc` · `req~uuid-proto-read~1`, `basics/uri.adoc` · `dsn~uri-schema-generation-adapter-explicit~1` |
| [UAttributes](../UPProtocol/Spec/Basics/UAttributes.lean) validates one submission | [validation_iff and invalid_first](../UPProtocol/Thm/Basics/UAttributes.lean) cover the 34 rows plus exclusivity, identifiers, address validity and refusal precedence | Messaging | `basics/uattributes.adoc` · `def~umessage-send-validation-set~1`, `up-l1/utransport.adoc` · `dsn~utransport-send-refusal-order~1` |
| [Rpc](../UPProtocol/Spec/Basics/Rpc.lean) constructs provider replies and tracks active calls | [reply_passes, production_fresh and commit_survives](../UPProtocol/Thm/Basics/Rpc.lean) separate bytes, issuance history and terminal results | Messaging | `basics/error_model.adoc` · `dsn~service-error-model-error-status-code~1`, `up-l2/api.adoc` · `dsn~communication-layer-rpc-client-deadline-clock~1` |
| [Ownership](../UPProtocol/Spec/Basics/Ownership.lean) assigns distinct original and copy addresses | [owned_success, owned_failure and no_original_access](../UPProtocol/Thm/Basics/Ownership.lean) preserve bytes and payload presence | Slots | `basics/ownership.adoc:42–46`, `up-l1/utransport-owned/overview-and-send.adoc` · `req~utransport-owned-send-copies~1`, `req~utransport-owned-send-no-access-after~1` |
| [Ownership](../UPProtocol/Spec/Basics/Ownership.lean) consumes the sender before send completion | [exposed_failure, immutable and revoked_forever](../UPProtocol/Thm/Basics/Ownership.lean) protect readers and past tenures | Slots | `up-l1/utransport-zerocopy/overview-slots-and-send.adoc:688–690,809–818` · `req~utransport-zerocopy-send-failure-slot-back~1`, `basics/ownership.adoc` · `req~sdk-owned-frame-held-not-reused~1` |
| [Startup](../UPProtocol/Spec/Basics/Startup.lean) reserves before initialization and tracks retained backing | [initialized_fit, permanent and late_retained](../UPProtocol/Thm/Basics/Startup.lean) cover one disjoint extent, frozen figures and retained results | Memory | `basics/resources/startup-memory.adoc` · `req~sdk-memory-within-region~1`, `basics/resources/startup-sealing.adoc` · `req~sdk-memory-sealing-unlinked-retained~1` |
| [Transition](../UPProtocol/Spec/Basics/Transition.lean) distinguishes transport handles from memory phase | [shared_memory, return_order and earlier_survive](../UPProtocol/Thm/Basics/Transition.lean) cover partial success and cut ordering | Fleet | `basics/resources/modes-and-lifetimes.adoc` · `req~sdk-mode-no-setup-at-runtime~1`, `basics/resources/startup-capacities.adoc` · `req~sdk-memory-sealed-earlier-survive~1` |
| [Permits](../UPProtocol/Spec/Basics/Permits.lean) binds the actual build, trigger, allocator, domain, contract and policy | [exact_identity and configured_bounds](../UPProtocol/Thm/Basics/Permits.lean) require equality and separate live and peak evidence | HeapAdmission | `basics/resources/heap-classes-and-permits.adoc` · `req~sdk-heap-class2-permit~1`, `req~sdk-heap-class2-permit-envelope-no-count-only~1` |
| [HeapClasses](../UPProtocol/Spec/Basics/HeapClasses.lean) checks the installed inventory before reporting used parts | [inventory_checked, admitted_exact and permit_survives](../UPProtocol/Thm/Basics/HeapClasses.lean) bind the prepared report to that route | HeapAdmission | `basics/resources/heap-classes-and-permits.adoc` · `req~sdk-heap-route-class-checked~1`, `basics/resources/heap-refusals-and-reports.adoc` · `req~sdk-heap-startup-report-guarantee-status~1` |
| [Ledger](../UPProtocol/Spec/Basics/Ledger.lean) starts with the configured permit and charges all held storage | [grant_iff, conserved, pending_trace and no_fallback](../UPProtocol/Thm/Basics/Ledger.lean) cover finite runs, cleanup and provider refusal | Accounting | `basics/resources/heap-allocators-and-cleanup.adoc` · `req~sdk-heap-pending-cleanup-charged~1`, `basics/resources/memory-provider-refusals.adoc` · `req~sdk-owned-frame-provider-failure~1` |

## Actor boundaries and assumptions

* **Codec.** Standalone UUIDs may have any version. Message IDs and response
  correlation IDs require v7. The byte readers cover recognized protobuf fields,
  strict UTF-8 and bounded varints. Unknown wire fields and general schema evolution
  are outside this codec. The ancestor adapter takes type from the low half of tag 2
  and instance from the high half. It requires that packed field. Batch and status
  checks include concrete vectors. Any envelopes remain opaque. Header validation
  starts after descriptor extraction with signed enum tags and uint32 scalars.
* **Transport.** Payload presence includes zero bytes. Registry knowledge, platform
  permission policy and request context are separate from single-message validation.
  The trace grammar follows `basics/uattributes.adoc` · `dsn~up-attributes-traceparent~2`,
  W3C revision `acab820be9db7b3433668baa5cdd43f57f4c4be0` §3.2. Higher versions
  use the recommended prefix check. Generation of trace randomness and flags belongs
  to the tracing vendor. The caller supplies the actual mapping and handover outcomes.
* **Provider and client.** `Outcome` fixes two example Protobuf results and two
  failure causes. Encoding 2 carries a present empty result or a real status, such as
  `08 0E` for Unavailable. The consumer decides failure from the raw status alone.
  Extraction is optional. Correlation here uses exact endpoints. Every delivery attempt
  rechecks wall-clock message TTL. The invocation uses request creation on its selected
  clock. The generic wait takes its own passed-deadline outcome.
* **Ownership.** Store keys, caller identities and completion tokens are authenticated
  externally. Calls are ordered. The decoder copies the lease's bytes into an independent
  cell. This models lifetime and isolation without a particular wire's decoding rules.
  A failed send with outstanding readers keeps immutable backing. Queue discharge,
  release and completion are explicit events. No fairness or reclamation time is assumed.
* **Setup.** Inputs identify distinct live setups. Use `start?` for checked transition
  plans. `start` is the update on a validated consumed prefix. Each input uses one
  shared memory. `step` explores an ordered interleaving within a memory. A seal can
  complete in one step regardless of blocked callbacks. No scheduler or hardware
  progress claim follows. Addresses are half-open 64-bit extents. Regions are authentic
  and independently owned. `demand` illustrates sizing a fixed route with backlog.
  A capped retained reading at the cap is a lower bound even when final.
* **Accounting.** Deployment inventories and reviewed allocator contracts are independent
  inputs in canonical order. Every identifier denotes a stable identity. A site groups
  one middleware configuration or direct allocation paths. The guarantee scope is a
  part or trigger. Evidence of a mechanism comes from setup. Unknown policy points never
  justify a favorable result. The model returns the caller's sole input unchanged on
  provider refusal. Each ticket charges one configured unit until release completes.
  The example allows eight active peers and two reconnects at 128 bytes per unit.
  These limits constrain modeled transitions. They do not predict demand, prove provider
  availability or impose a reconnect limit on unrelated configurations.

## Ten source questions and the modeled choices

Each `SPEC-GAP` marker points to a source question. The paired results distinguish
the observed edge from the guarantee under the stated interpretation.

| A01 | Witness and guarantee | Interpretation |
| --- | --- | --- |
| S01 | `issuer_collision`, `history_unique` | Separate issuers can collide. One serialized, retained log spans restarts. Clock samples and entropy are external. Stale snapshots, rollback and exhaustion fail. |
| S02 | `priority_edges`, `no_repair` | Only API omission defaults a request to CS4. A received request needs tags 5–7. |
| S03 | `attachment_gap`, `each_part_covered` | Compare literal binding attachment with a separate permit for each Class 2 part. Native allocation outside binding middleware is refused. |
| S04 | `option_edges`, `option_roles` | The option comments in `up-core-api/uprotocol/uoptions.proto:55–61,90–92,222–224` include unusable endpoints. Exclude zero methods and wildcard topics and types. A uEntity name requires a category. |
| S05 | `version_exhaustion`, `version_available` | `basics/versioning.adoc` · `dsn~versioning-major-incompatible~1` does not resolve wildcard 255 or out-of-width 256. Concrete majors end at 254. |
| S06 | `ttl_presence_loss`, `ttl_semantics` | Tag 6 loses explicit zero presence. Expiry is unchanged. |
| S07 | `unknown_status_loss`, `failure_preserved` | Keep any present nonzero number as a raw failure without inventing a known code. |
| S08 | `unused_gap`, `used_only`, `missing_direction` | Check both wire declarations. Only used directions contribute to the maximum. |
| S09 | `mixed_witness`, `mixed_report` | Retain the full binding permit on mixed Class 3 routes even though detailed reporting names Class 2. |
| S10 | `wrong_method`, `method_preserved` | Two valid methods pass the range check. The contextual provider check requires the invoked method. |
