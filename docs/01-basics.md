# Basics

These modules target the sealed Stage 5 up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba` (v0.6.0).
The [definitions](../UPProtocol/Spec/Basics.lean) run without a solver.
The [proofs](../UPProtocol/Thm/Basics.lean) state their input assumptions.
The [walkthrough](../UPProtocol/Examples/Basics.lean) exercises both outcomes with `#guard`.
Run `./scripts/verify.sh` at the project root. SDK credit is zero.

## From bytes to a checked message

* [Hex](../UPProtocol/Spec/Basics/Hex.lean) and [its proofs](../UPProtocol/Thm/Basics/Hex.lean)
  establish digit inversion and minimal uppercase path segments.
  [UUri](../UPProtocol/Spec/Basics/UUri.lean) separates width checks from checked use.
  [parse_canonical](../UPProtocol/Thm/Basics/UUri.lean) preserves the exact host spelling,
  including IP-literal brackets and hex case. Checked addresses reject instance zero.
  See `basics/uri.adoc` at `dsn~uri-path-mapping~4` and `dsn~uri-pattern-matching~4`.
* [Registry](../UPProtocol/Spec/Basics/Registry.lean) folds ASCII case on complete entity names.
  The whole first segment governs reservation of `core`. Type-range eligibility is independent
  of registry assignment. [class_iff](../UPProtocol/Thm/Basics/Registry.lean) characterizes
  the four disjoint encoding classes, including reserved `FFFF`. Installation uses the platform
  level and resolved claims. Preinstalled clients are exempt from that comparison.
  See `basics/namespace.adoc:28–121`, `basics/name_number_registry.adoc:41–145`,
  `basics/payload_encoding_registry.adoc:100–217` and `basics/permissions.adoc:115–339`.
  Claim resolution, logging, runtime authorization and platform policy remain external.
* [Proto](../UPProtocol/Spec/Basics/Proto.lean) takes the descriptor before reading any bytes and
  defines a closed protobuf wire language: valid 32-bit field keys in `1 ..= 2^29 - 1`, wire types
  `0` (64-bit varint), `1` (`fixed64`), `2` (length-delimited with non-negative `int32` length),
  `3`/`4` (well-nested unknown groups matched by field number via `skipGroups`), and `5`
  (`fixed32`), with strict UTF-8 on string fields and rejection of wire-type mismatches on known
  fields. Well-formed unknown fields and balanced unknown groups are skipped by wire type across
  all seven readers `uuid?`, `uri?`, `batch?`, `status?`, `anyValid`, `uattributes?` and
  `umessage?`; `unknown_fields_and_groups_skipped` states each of the seven, including the
  balanced-group and malformed controls for `batch?`, `uattributes?` and `umessage?`. Enclosing `umessage?`, `uattributes?` and `mergeUUri?`
  connect submessage fragment merging directly to per-occurrence width checks for
  `payload_encoding_id` and every `UUri` numeric field (`mergeUUri_rejects_bad_fragment`,
  `umessage_fragment_width_rejected`).
  [Wire proofs](../UPProtocol/Thm/Basics/Proto.lean) prove end-to-end round-trips for `UUID`,
  `UUri` and `UStatus` with valid opaque `Any` details (`uuid_round_trip`, `uri_round_trip`,
  `status_round_trip`, `any_key_bound`, `readU64_bound`, `readBlock_bound`). An unknown type URL
  is accepted and unrecognized signed codes are retained as raw numbers.
  See `basics/uri.adoc:104–162,273–330` (`dsn~uri-schema-generation-no-default~3`),
  `basics/error_model.adoc:37–93` (`req~ustatus-data-model-impl~4`),
  `basics/uattributes.adoc:59–85` (`req~uattributes-data-model-proto-read-width~2`), and
  `basics/umessage.adoc:57–98`.
* [UUID](../UPProtocol/Spec/Basics/UUID.lean) accepts any standalone word pair.
  Message and correlation identifiers require v7.
  [history_unique](../UPProtocol/Thm/Basics/UUID.lean)
  assumes an atomic, retained log, with time and entropy supplied by the caller.
  Freshness is scoped to one issuer's own history across restarts (`dsn~up-attributes-id~3`).
  See `basics/uuid.adoc:127–166` and `basics/uattributes.adoc:302–342`.
* [UAttributes](../UPProtocol/Spec/Basics/UAttributes.lean) validates extracted descriptor
  fields (paired with wire-level `Proto.uattributes?` / `Proto.umessage?`). A `Raw` header keeps
  every tag-12 occurrence; `decode?` fails the enclosing read if any occurrence exceeds `0xFFFF`,
  before last-value-wins merging (`req~uattributes-data-model-proto-read-width~2`,
  `encoding_occurrence`, `decode_checked`).
  `sendRaw` routes an unset or unknown kind to InvalidArgument. Payload presence distinguishes
  empty bytes from absence. Priorities outside 0–7 are rejected for every kind.
  Zero means unset and defaults to CS1 on non-requests. Request origination supplies CS4 only
  for API omission. Checked requests need a positive TTL and a class from CS4 through CS6.
  [validation_iff](../UPProtocol/Thm/Basics/UAttributes.lean) checks the 34 rows and additional
  send conditions, sharing the address, trace and v7 predicates. `success_iff_handed` classifies
  only successful `Decision` outcomes (`.ok` iff `.handed m`): per
  `dsn~utransport-send-handed-over~1` (`up-l1/utransport.adoc:516–533`), wire handover is
  necessary for `Ok` (`success_requires_handover`) but not sufficient, because a `.runtime` error
  does not exclude prior wire exposure such as a lost acknowledgement (`SendTrace`,
  `handed_error_possible`, `runtime_ambiguous_exposure`, aligned with `.lostAck` in
  [Spec/Transport/Classic.lean](../UPProtocol/Spec/Transport/Classic.lean)). External refusal
  inputs must carry non-Ok codes.
  `valid_trace_chars` holds independently of the trace predicate's version interpretation.
  The version-aware entry points are `traceValueWithPolicy` and `sendWith`: the
  `TraceExtensionPolicy` receives the version and the exact optional suffix, distinguishing an
  absent suffix (`none`) from an empty one (`some ""`); `traceValueKnownPrefix` and
  `traceValueOptional` use the known-prefix default. `traceValueWith` is only a lossy
  compatibility adapter that maps both to the same suffix-only callback input.
  See `basics/uattributes.adoc:377–381` (`dsn~up-attributes-traceparent~3`), the validation
  table at `basics/uattributes.adoc:946–1132` (`def~umessage-send-validation-set~2`) and
  `up-l1/utransport.adoc:242–395,516–533`.
* [Status](../UPProtocol/Spec/Basics/Status.lean) gives the priority class descriptions.
  CS2 covers operations, administration and management. CS3 covers multimedia streaming.
  CS5 means important traffic, with signaling as the example. Typical use is guidance only.
  [priority_table and deadline_past](../UPProtocol/Thm/Basics/Status.lean) check wire ranks,
  the request floor and arbitrary clock overruns. See `basics/upriority.adoc:28–60` at
  `def~upriority-classes~1` and `dsn~upriority-default-class~1`. The CS4 floor binds the
  request originator and the provider's copy into its response. Isolated validation of a
  single response does not impose it. The Prelude owns the numeric tags and agrees with the
  class table.
* [Rpc](../UPProtocol/Spec/Basics/Rpc.lean) checks typed provider outcomes and example bytes.
  [reply_passes](../UPProtocol/Thm/Basics/Rpc.lean) covers message fields. Only `produce?`
  checks freshness against the request and history. Provider success sends a present payload,
  possibly empty. A consumer can accept an absent payload. An omitted status means Ok.
  A present nonzero status wins even if a decoded detail disagrees. Delivery rechecks message
  TTL against wall time, while invocation expiry uses its selected creation clock.
  The provider copy duties (`providerCopies`, `providerReply`) and the client correlation key
  (`clientKey`: response type, present matching `requestId`, reversed endpoints) belong to
  different actors. `clientKey_iff` and `clientKey_ignores_copies` show that the response's own
  ID, status, priority and TTL never affect correlation. Receive-side admission (`Admission`,
  `neutralAdmission`, `classifyArrival`, `consumeWith`, `advanceWith`) is parameterized
  separately from send-side `canSend`: `.received m` denotes caller acceptance of an already
  admitted terminal response and commits its exact status at or before the deadline
  (`admitted_response_commits`, `admitted_error_status_exact`, `admitted_ok_payload_preserved`,
  `v4_zero_ttl_response_commits`), while arrivals rejected by an applicable admission policy are
  modeled as `.held m .refused` (`classified_refusal_held`). Uncorrelated candidates commit
  nothing and leave the invocation pending (`uncorrelated_keeps_pending`), advisory/provisional/
  refused arrivals keep the call pending (`nonterminal_pending`), a failed required clock read
  expires a pending call (`clock_failure_expires`), strictly past the deadline any event expires
  an active call (`deadline_past_expires`), and a stop never commits success (`stop_not_ok`).
  See `basics/error_model.adoc:220–314`, `basics/uattributes.adoc:895–967`
  (`dsn~up-attributes-client-response-match~2`) and `up-l2/api.adoc:666–850`
  (`dsn~communication-layer-rpc-client-terminal-event~2`).

## Resources over a trace

* [Ownership](../UPProtocol/Spec/Basics/Ownership.lean) gives Owned copies distinct addresses.
  A failed Owned send returns the original. A Zero-Copy send consumes sender access even on
  error. [run_safe and failed_reuse](../UPProtocol/Thm/Basics/Ownership.lean) cover a single
  slot with authenticated callers and tokens. All leases and associated physical returns must
  end before reuse. Queue references also block reuse. See `basics/ownership.adoc:107–195`
  and `up-l1/utransport-zerocopy/overview-slots-and-send.adoc:1018–1035`
  (`req~utransport-zerocopy-send-failure-slot-back~2`).
* [Startup](../UPProtocol/Spec/Basics/Startup.lean) checks each backing contract before linking
  and before placement. An exclusive lifetime grant and residency preparation are input evidence.
  [reachable_intake](../UPProtocol/Thm/Basics/Startup.lean) starts with backed reservations.
  `budget_trace` preserves a supplied placement ceiling. The worked layout computes
  2,016 bytes, counting registrations, tables, headers, disjoint queued and retained frames,
  and deferred backlogs. Object extents include any padding charged to them. An unknown
  forecast factor yields no deployment upper bound. Per-run observations remain available.
  See `basics/resources/startup-memory.adoc:300–410` and
  `basics/resources/startup-capacities.adoc:446–561,708–804`.
* In `Startup.run`, ordinary begins are ordered. `raceBegin` explicitly models an unordered
  begin. Observation through the deciding step forces refusal. Only per-call control history
  is private. `recorded` includes all shared figures, pending work and retained backing.
  A linked report observing sealing stays pending until completion. Retained finality and
  saturation are separate. See `basics/resources/startup-sealing.adoc:941–975` at
  `req~sdk-memory-sealing-fixed-figures-reported~1` and
  `basics/resources/startup-memory.adoc:484–760`.
* [Transition](../UPProtocol/Spec/Basics/Transition.lean) names stale, duplicate and sealed
  setup errors. [The proofs](../UPProtocol/Thm/Basics/Transition.lean) cover unchanged state,
  earlier successes, shared memory and a possible completion step. Use `start?` on distinct
  live identities. The model assumes authenticated handles and makes no scheduling claim.
  See `basics/resources/modes-and-lifetimes.adoc:352–550` and
  `basics/resources/startup-sealing.adoc:123–314`.
* [Permits](../UPProtocol/Spec/Basics/Permits.lean) bind each middleware allocation to the
  build, operation, allocator, domain, contract, policy and every reached dependency. A `Shared`
  permit lists every participant's exact scope and justifies the combined live and peak demand
  (`shared_member`, `shared_combined`).
  [configured_bounds](../UPProtocol/Thm/Basics/Permits.lean)
  requires live and peak derivations for the fixed-unit model. Measurement alone fails.
  See `basics/resources/heap-classes-and-permits.adoc` at `req~sdk-heap-class2-permit~2`.
* [HeapClasses](../UPProtocol/Spec/Basics/HeapClasses.lean) checks both wire declarations and
  computes the maximum over used directions, the binding and runtime providers.
  [class_two_witness and mixed_report](../UPProtocol/Thm/Basics/HeapClasses.lean) require a
  matching permit and retain its details on mixed Class 3 routes. A Class 3 provider alone
  needs no Class 2 permit, and neither does an unused direction (`unused_no_permit`), although
  both directions still declare their class. Process exposure and known failures have distinct
  report fields.
  See `basics/resources/heap-refusals-and-reports.adoc:351–665`.
* The deployment supplies truthful inventories, reviewed policies and scoped mechanisms.
  Type evidence of absent teardown establishes only cleanup and non-waiting release for decoded
  destruction. A nonallocating destructor can still wait. A provider-wide wait defeats an
  acquisition claim. Startup acquisition and failure cleanup are separate from runtime class.
  An autonomous release service needs immediate handoff, continuing charge and all six
  isolation checks. Required, established and admitted flags are distinct, with
  `admitted = required ∧ established ∧ setup_admits_scope` (five reachable triples and three
  unreachable triples where `admitted = true` without both `required` and `established`), and
  setup refusal, refusal flags and report rows all use one per-key evidence resolution
  (`conflict_exact`, `required_established`). Only a valid service is release evidence
  (`services_release_only`). Admission is reported only after successful preparation (`row_flags`).
  The four guarantees are closed. Process survival is not a scoped guarantee row: `SurvivalClaim`
  and `survives` compose it over an explicit fault domain that covers every used and setup part,
  so a binding-only `localNonTermination` fact never suffices. Every covered provider's own
  policy, including cleanup, is checked even without an allocating path, and a refusal names each
  exposed operation (`exposures`, `survival_domain`, `survival_refused`). Each used allocating
  part must also appear in the route-level `allocating` declaration, by part and direction.
  Agreement of the class maxima alone never admits a route (`undeclared_refused`).
  See `basics/resources/resource-guarantees.adoc:22–78,160–540`.
* [Ledger](../UPProtocol/Spec/Basics/Ledger.lean) checks selection, context and conditions
  before dispatch. A provider refusal records the operation without changing any charge.
  [no_fallback](../UPProtocol/Thm/Basics/Ledger.lean) covers every finite suffix within the
  same route book. Operation IDs are stable in that book. Pending units remain charged.
  `operate` models one hold with one policy for resize and release. A move invalidates the old
  revision. A refused release allows a fresh retry with a new attempt ID. On its own, `operate`
  assumes the hold came from a live grant. `Book.hold?` builds holds only from charges the book
  currently holds and returns the book's current record once an action is recorded.
  `operateIn` accepts only that current record, records every resolved attempt, and removes the
  charge in the same transition as a completed release (`stale_refused`, `operate_in_records`).
  `run_issued` proves every held charge came from one of the book's own grants.
  The ledger takes successful physical returns as observations. No provider capacity or
  implementation progress follows.
  See `basics/resources/memory-providers.adoc:89–287`,
  `basics/resources/memory-provider-usage.adoc:153–472,578–856` and
  `basics/resources/memory-provider-refusals.adoc:21–295`.

## Settled specification semantics and negative controls

Where a theorem shows an alternative reading, that reading is a deliberate negative control,
never an open choice:

1. **Pre-merge tag width checks** — Every tag occurrence is width-checked before merging,
   including across split submessage fragments
   (`req~uri-data-model-proto-read-width-type-id~2` and siblings, `basics/uri.adoc:121–162`;
   `req~uattributes-data-model-proto-read-width~2`, `basics/uattributes.adoc:77–85`).
   `width_at_cursor`, `mergeUUri_rejects_bad_fragment`, `umessage_fragment_width_rejected` and
   `encoding_occurrence` prove it; `repeated_widths` is the merge-first negative control.
2. **Ancestor tag presence** — `dsn~uri-schema-generation-no-default~3`
   (`basics/uri.adoc:291–330`): an omitted ancestor tag fails the conversion, an explicitly
   encoded empty authority is local, and a held tag `2` supplies both halves including a zero
   instance half without defaulting it to `1` (`ancestor_presence`, `packed_present`,
   `ancestor_vectors`, `ancestor_stage5_vectors`).
3. **Assignable schema option ranges** — `up-core-api/uprotocol/uoptions.proto:55–63,104–110,240–246`
   give assignable values: a registry-eligible service, a method in `0x0001 ..= 0x7FFF` and a
   topic in `0x8000 ..= 0xFFFE`. `described` enforces them (`option_edges`, `option_roles`). A
   short service label alone lacks a category.
4. **Major version ceiling and successor identity** — The 8-bit field addresses majors
   `0 ..= 254`; released majors are `1 ..= 254`. `dsn~versioning-successor-identity~1`
   (`basics/versioning.adoc:171–210`) releases a breaking change at `254` under a new identity
   starting at `1` (`breakingSuccessor`, `successor_identity`, `version_exhaustion`).
5. **TTL proto3 implicit presence** — Tag 6 has implicit proto3 presence
   (`basics/uattributes.adoc:28–33`); `ttl_presence_loss` and `ttl_semantics` show expiry is
   unchanged.
6. **Whole-route Class 2 permits** — `req~sdk-heap-class2-permit~2` requires a permit from
   every used Class 2 binding, wire direction and provider. `attachment_gap` is the
   binding-only negative control.
7. **Zero-copy slot reuse guards** — Queued frames, leases and physical returns all block reuse
   (`req~utransport-zerocopy-send-failure-slot-back~2`, `queued_after_failure`, `failed_reuse`).
8. **Client correlation key** — `dsn~up-attributes-client-response-match~2`
   (`basics/uattributes.adoc:942–967`) fixes the client key and specifies that an uncorrelated
   candidate commits no terminal outcome; provider copies are separate duties (`clientKey_iff`,
   `wrong_method`, `consume_exact`, `uncorrelated_keeps_pending`).
9. **Unrecognized signed response codes** — `dsn~up-attributes-response-commstatus-unrecognized~1`
   and `dsn~service-error-model-failed-rpc~3` retain unknown signed failures
   (`unknown_status_loss`, `failure_preserved`, `admitted_error_status_exact`).
10. **Per-issuer UUIDv7 freshness** — `dsn~up-attributes-id~3` scopes freshness to each issuer's
    own history across restarts. `history_unique` covers one retained history;
    `issuer_collision` shows that independent issuers are outside that scope.

## Additional invariants and boundary checks

* [Transition](../UPProtocol/Spec/Basics/Transition.lean) retires a consumed failed
  setup in `Fleet.consumed`, and `register` checks every known identity. `retired_not_reused`
  proves the failed setup number is never issued again, even on fresh memory.
* `Memory.initial` starts empty, with the computed `placedBudget`.
  `initial_reachable_separate` shows that distinct reachable objects have disjoint extents
  and distinct identities, and `initial_budget` bounds the reserved bytes by the computed
  budget. A start supplied by the caller still needs its own invariant.
* `candidates` enumerates every applicable scope key from the inventory and setup
  sites, independently of requests, and `Route.mechanisms` records mechanism evidence. Each
  active key gets one merged row (`scope_status`, `scope_sound`, `scope_unique`,
  `required_admitted`). Per Stage 5 `def~sdk-guarantee-scope-status~3`
  (`basics/resources/resource-guarantees.adoc:59–78`), `admitted = required ∧ established ∧
  setup_admits_scope`, leaving five reachable triples; `req~sdk-heap-startup-report-guarantee-status~3`
  (`basics/resources/heap-refusals-and-reports.adoc:653–660`) reports `(required, established,
  admitted)` separately at transition with no report without runtime transition; and
  `req~sdk-guarantee-setup-refusal-status~4` (`basics/resources/resource-guarantees.adoc:509–516`)
  refuses an unestablished required guarantee by name alongside companion diagnostic items
  `def~sdk-guarantee-refusal-record~1` and `req~sdk-guarantee-setup-refusal-diagnostic~1`
  (`basics/resources/resource-guarantees.adoc:522–540`).
* `Wait.unknown` keeps an independently established deadline, and `Wait.unsupported`
  is inapplicable, never an established `no` (`def~sdk-heap-policy-evidence-state~1`).
* `status?` refuses a detail that is not a decodable `Any` envelope, while accepting unknown
  fields and well-nested unknown groups by wire type. Production requires a checked
  serialized-`Any` input (`reply_passes`, `malformed_detail_refused`, `status_round_trip`).
* `convert?` needs all four ancestor tags on the ancestor descriptor (`ancestor_vectors`,
  `ancestor_stage5_vectors`).
* `valid_trace_chars` separates the character domain from the extension policy.
  `traceValueWithPolicy` and `sendWith` are the version-aware entry points and distinguish an
  absent from an empty suffix; `traceValueWith` is the lossy compatibility adapter
  (`basics/uattributes.adoc:377–381`, `dsn~up-attributes-traceparent~3`).
* `clientKey` matches responses on correlation identity without forcing send-side `canSend` on
  receive (`admitted_response_commits`, `v4_zero_ttl_response_commits`); `Book.holds` records
  each hold's owner, size, revision, spent attempts and release; permits are required only for
  used Class 2 parts; `conflicts` and the report share `keyEstablished`; `providerLocal` and
  `exposures` cover provider policies; `keyValid`, `readU64`, `skipGroups` and the `int32` length
  bound check `Any` envelopes; `Scope.dependencies` and `Shared` bind dependencies and shared
  participants; `Pending`, `Stop` and `.clockFailed` model non-terminal arrivals, failure-only
  stops and failed clock reads; `descriptor_ambiguity` uses one byte list for both descriptors;
  `SafetyLevel` lives in the safety layer and the layering scan covers the prelude.
  Executable boundary proofs live in [Examples/Basics.lean](../UPProtocol/Examples/Basics.lean)
  under `UPProtocol.Basics.Examples.Checks`.
* `dsn~up-attributes-ttl-timeout~3`. `UUID.expired` makes a message with a positive TTL and an
  ID that is not a UUIDv7 ineligible for delivery, without reading a timestamp from non-v7 bits
  (`non_v7_ineligible`). A zero or absent TTL still never expires.
* `req~sdk-owned-frame-held-not-reused~3` and `req~sdk-owned-frame-held-not-ended~3` keep the
  active-lease floor. `reusable` already also waits for queued holds and pending returns.
* `req~sdk-heap-missing-class-refused~3` and `req~sdk-guarantee-setup-refusal-status~4` match
  the exact-scope permit check and the rule that unknown evidence never establishes a guarantee.
* All revisioned SIDs and line hints in this guide resolve directly against the sealed Stage 5
  up-spec tree `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`; revisioned SIDs are the primary
  traceability anchors across modules.
