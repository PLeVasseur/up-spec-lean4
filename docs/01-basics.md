# Basics

These modules target the sealed up-spec tree
`1563402e7290b88b8e19908e86b6adb57441df1e` (v0.5.0).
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
  See `basics/namespace.adoc:31–63`, `basics/name_number_registry.adoc:42–78`,
  `basics/payload_encoding_registry.adoc:110–165` and `basics/permissions.adoc:74–93,180–201`.
  Claim resolution, logging, runtime authorization and platform policy remain external.
* [Proto](../UPProtocol/Spec/Basics/Proto.lean) takes the descriptor before reading any bytes.
  [Wire proofs](../UPProtocol/Thm/Basics/Proto.lean) cover fixed64, unsigned varints,
  repeated scalars and ancestor presence. Recognized fields, bounded varints and strict UTF-8
  define this codec's scope. The status reader checks that each serialized Any is a decodable
  envelope and keeps its contents opaque: every field key names a field number in
  `1 ..= 2^29 - 1`, unsigned varints stay below `2^64` and lengths are non-negative `int32`
  values (`any_key_bound`, `readU64_bound`, `readBlock_bound`). An unknown type URL is accepted.
  Unrecognized signed codes are retained as raw numbers.
  See `basics/uri.adoc` at `dsn~uri-schema-generation-no-default~2` and
  `basics/error_model.adoc` at `req~ustatus-data-model-impl~4`.
* [UUID](../UPProtocol/Spec/Basics/UUID.lean) accepts any standalone word pair.
  Message and correlation identifiers require v7.
  [history_unique](../UPProtocol/Thm/Basics/UUID.lean)
  assumes an atomic, retained log, with time and entropy supplied by the caller.
  Freshness is scoped to one issuer's own history across restarts (`dsn~up-attributes-id~3`).
  See `basics/uuid.adoc:112–136` and `basics/uattributes.adoc:232–289`.
* [UAttributes](../UPProtocol/Spec/Basics/UAttributes.lean) starts with extracted descriptor
  fields. A `Raw` header keeps every tag-12 occurrence; `decode?` fails the enclosing read if any
  occurrence exceeds `0xFFFF`, before last-value-wins merging
  (`req~uattributes-data-model-proto-read-width~2`, `encoding_occurrence`, `decode_checked`).
  `sendRaw` routes an unset or unknown kind to InvalidArgument. Payload presence distinguishes
  empty bytes from absence. Priorities outside 0–7 are rejected for every kind.
  Zero means unset and defaults to CS1 on non-requests. Request origination supplies CS4 only
  for API omission. Checked requests need a positive TTL and a class from CS4 through CS6.
  [validation_iff](../UPProtocol/Thm/Basics/UAttributes.lean) checks the 34 rows and additional
  send conditions, sharing the address, trace and v7 predicates. `success_iff_handed` equates
  Ok and handover. External refusal inputs must carry non-Ok codes.
  `valid_trace_chars` holds independently of the trace predicate's version interpretation.
  A later version's extension fields are an explicit premise of `traceValueWith`.
  See `basics/uattributes.adoc` at `def~umessage-send-validation-set~2`,
  `dsn~up-attributes-traceparent~3` and `up-l1/utransport.adoc:252–310`.
* [Status](../UPProtocol/Spec/Basics/Status.lean) gives the priority class descriptions.
  CS2 covers operations, administration and management. CS3 covers multimedia streaming.
  CS5 means important traffic, with signaling as the example. Typical use is guidance only.
  [priority_table and deadline_past](../UPProtocol/Thm/Basics/Status.lean) check wire ranks,
  the request floor and arbitrary clock overruns. See `basics/upriority.adoc` at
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
  ID, status, priority and TTL never affect correlation. Advisory, provisional and refused
  arrivals keep the call pending (`nonterminal_pending`); a failed required clock read expires a
  pending call (`clock_failure_expires`); a stop never commits success (`stop_not_ok`).
  See `basics/error_model.adoc:125–217`, `basics/uattributes.adoc:721–766` and
  `up-l2/api.adoc:410–532`.

## Resources over a trace

* [Ownership](../UPProtocol/Spec/Basics/Ownership.lean) gives Owned copies distinct addresses.
  A failed Owned send returns the original. A Zero-Copy send consumes sender access even on
  error. [run_safe and failed_reuse](../UPProtocol/Thm/Basics/Ownership.lean) cover a single
  slot with authenticated callers and tokens. All leases and associated physical returns must
  end before reuse. Queue references also block reuse. See `basics/ownership.adoc:90–147`
  and `up-l1/utransport-zerocopy/overview-slots-and-send.adoc:815–826`.
* [Startup](../UPProtocol/Spec/Basics/Startup.lean) checks each backing contract before linking
  and before placement. An exclusive lifetime grant and residency preparation are input evidence.
  [reachable_intake](../UPProtocol/Thm/Basics/Startup.lean) starts with backed reservations.
  `budget_trace` preserves a supplied placement ceiling. The worked layout computes
  2,016 bytes, counting registrations, tables, headers, disjoint queued and retained frames,
  and deferred backlogs. Object extents include any padding charged to them. An unknown
  forecast factor yields no deployment upper bound. Per-run observations remain available.
  See `basics/resources/startup-memory.adoc:294–307` and `startup-capacities.adoc:416–546,702–716`.
* In `Startup.run`, ordinary begins are ordered. `raceBegin` explicitly models an unordered
  begin. Observation through the deciding step forces refusal. Only per-call control history
  is private. `recorded` includes all shared figures, pending work and retained backing.
  A linked report observing sealing stays pending until completion. Retained finality and
  saturation are separate. See `startup-sealing.adoc` at
  `req~sdk-memory-sealing-fixed-figures-reported~1` and `startup-memory.adoc:559–582`.
* [Transition](../UPProtocol/Spec/Basics/Transition.lean) names stale, duplicate and sealed
  setup errors. [The proofs](../UPProtocol/Thm/Basics/Transition.lean) cover unchanged state,
  earlier successes, shared memory and a possible completion step. Use `start?` on distinct
  live identities. The model assumes authenticated handles and makes no scheduling claim.
  See `modes-and-lifetimes.adoc:444–472` and `startup-sealing.adoc:242–257`.
* [Permits](../UPProtocol/Spec/Basics/Permits.lean) bind each middleware allocation to the
  build, operation, allocator, domain, contract, policy and every reached dependency. A `Shared`
  permit lists every participant's exact scope and justifies the combined live and peak demand
  (`shared_member`, `shared_combined`).
  [configured_bounds](../UPProtocol/Thm/Basics/Permits.lean)
  requires live and peak derivations for the fixed-unit model. Measurement alone fails.
  See `heap-classes-and-permits.adoc` at `req~sdk-heap-class2-permit~2`.
* [HeapClasses](../UPProtocol/Spec/Basics/HeapClasses.lean) checks both wire declarations and
  computes the maximum over used directions, the binding and runtime providers.
  [class_two_witness and mixed_report](../UPProtocol/Thm/Basics/HeapClasses.lean) require a
  matching permit and retain its details on mixed Class 3 routes. A Class 3 provider alone
  needs no Class 2 permit, and neither does an unused direction (`unused_no_permit`), although
  both directions still declare their class. Process exposure and known failures have distinct
  report fields.
  See `heap-refusals-and-reports.adoc:383–473,583–585`.
* The deployment supplies truthful inventories, reviewed policies and scoped mechanisms.
  Type evidence of absent teardown establishes only cleanup and non-waiting release for decoded
  destruction. A nonallocating destructor can still wait. A provider-wide wait defeats an
  acquisition claim. Startup acquisition and failure cleanup are separate from runtime class.
  An autonomous release service needs immediate handoff, continuing charge and all six
  isolation checks. Required, established and admitted flags are distinct, and setup refusal,
  refusal flags and report rows all use one per-key evidence resolution (`conflict_exact`,
  `required_established`). Only a valid service is release evidence (`services_release_only`).
  Admission is reported only after successful preparation (`row_flags`). The four
  guarantees are closed. Process survival is not a scoped guarantee row: `SurvivalClaim` and
  `survives` compose it over an explicit fault domain that covers every used and setup part,
  so a binding-only `localNonTermination` fact never suffices. Every covered
  provider's own policy, including cleanup, is checked even without an allocating path, and a
  refusal names each exposed operation (`exposures`, `survival_domain`, `survival_refused`).
  Each used allocating
  part must also appear in the route-level `allocating` declaration, by part and direction.
  Agreement of the class maxima alone never admits a route (`undeclared_refused`).
  See `resource-guarantees.adoc:29–76,107–347`.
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
  See `memory-providers.adoc:81–238`, `memory-provider-usage.adoc:275–305,633–699` and
  `memory-provider-refusals.adoc:30–238`. Resource filenames above are under `basics/resources/`.

## Settled specification semantics and negative controls

Where a theorem shows an alternative reading, that reading is a deliberate negative control,
never an open choice:

1. **Pre-merge tag width checks** — Every tag occurrence is width-checked before merging
   (`req~uri-data-model-proto-read-width-type-id~2` and siblings, uri.adoc:108–129;
   `req~uattributes-data-model-proto-read-width~2`). `width_at_cursor` and
   `encoding_occurrence` prove it; `repeated_widths` is the merge-first negative control.
2. **Ancestor tag presence** — `dsn~uri-schema-generation-no-default~2`: an omitted ancestor
   tag fails the conversion and an explicitly encoded empty authority is local
   (`ancestor_presence`, `packed_present`, `ancestor_vectors`).
3. **Assignable schema option ranges** — `uoptions.proto:55–62,104–110,240–244` give assignable
   values: a registry-eligible service, a method in `0x0001 ..= 0x7FFF` and a topic in
   `0x8000 ..= 0xFFFE`. `described` enforces them (`option_edges`, `option_roles`). A short
   service label alone lacks a category.
4. **Major version ceiling and successor identity** — The 8-bit field addresses majors
   `0 ..= 254`; released majors are `1 ..= 254`. `dsn~versioning-successor-identity~1` releases
   a breaking change at `254` under a new identity starting at `1` (`breakingSuccessor`,
   `successor_identity`, `version_exhaustion`).
5. **TTL proto3 implicit presence** — Tag 6 has implicit proto3 presence
   (uattributes.adoc:28–32); `ttl_presence_loss` and `ttl_semantics` show expiry is unchanged.
6. **Whole-route Class 2 permits** — `req~sdk-heap-class2-permit~2` requires a permit from
   every used Class 2 binding, wire direction and provider. `attachment_gap` is the
   binding-only negative control.
7. **Zero-copy slot reuse guards** — Queued frames, leases and physical returns all block reuse
   (`req~utransport-zerocopy-send-failure-slot-back~2`, `queued_after_failure`, `failed_reuse`).
8. **Client correlation key** — `dsn~up-attributes-client-response-match~1` fixes the client
   key; provider copies are separate duties (`clientKey_iff`, `wrong_method`, `consume_exact`).
9. **Unrecognized signed response codes** — `dsn~up-attributes-response-commstatus-unrecognized~1`
   and `dsn~service-error-model-failed-rpc~3` retain unknown signed failures
   (`unknown_status_loss`, `failure_preserved`).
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
  `required_admitted`). See `def~sdk-guarantee-scope-status~2`,
  `req~sdk-heap-startup-report-guarantee-status~2` and
  `req~sdk-guarantee-setup-refusal-status~2`.
* `Wait.unknown` keeps an independently established deadline, and `Wait.unsupported`
  is inapplicable, never an established `no` (`def~sdk-heap-policy-evidence-state~1`).
* `status?` refuses a detail that is not a decodable Any envelope. Production requires
  a checked serialized-Any input (`reply_passes`, `malformed_detail_refused`).
* `convert?` needs the authority tag on the ancestor descriptor (`ancestor_vectors`).
* `valid_trace_chars` and `traceValueWith` separate the character domain from the
  external extension premise.
* `clientKey` matches responses on correlation identity; `Book.holds` records each hold's
  owner, size, revision, spent attempts and release; permits are required only for used Class 2
  parts; `conflicts` and the report share `keyEstablished`; `providerLocal` and `exposures`
  cover provider policies; `keyValid`, `readU64` and the `int32` length bound check Any
  envelopes; `Scope.dependencies` and `Shared` bind dependencies and shared participants;
  `Pending`, `Stop` and `.clockFailed` model non-terminal arrivals, failure-only stops and
  failed clock reads; `descriptor_ambiguity` uses one byte list for both descriptors;
  `SafetyLevel` lives in the safety layer and the layering scan covers the prelude.
  Executable boundary proofs live in [Examples/Basics.lean](../UPProtocol/Examples/Basics.lean)
  under `UPProtocol.Basics.Examples.Checks`.
* `dsn~up-attributes-ttl-timeout~3`. `UUID.expired` makes a message with a positive TTL and an
  ID that is not a UUIDv7 ineligible for delivery, without reading a timestamp from non-v7 bits
  (`non_v7_ineligible`). A zero or absent TTL still never expires.
* `req~sdk-owned-frame-held-not-reused~3` and `req~sdk-owned-frame-held-not-ended~3` keep the
  active-lease floor. `reusable` already also waits for queued holds and pending returns.
* `req~sdk-heap-missing-class-refused~3` and `req~sdk-guarantee-setup-refusal-status~2` match
  the exact-scope permit check and the rule that unknown evidence never establishes a guarantee.
* All Basics SIDs and line citations resolve identically in
  `1563402e7290b88b8e19908e86b6adb57441df1e`.
