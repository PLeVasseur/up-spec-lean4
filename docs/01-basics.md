# Basics at W637

These modules target the sealed up-spec tree `92fa3d1590e9fcaf66719a35d1197ec89a2db983`.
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
  define this codec's scope. The status reader treats each serialized Any envelope as opaque.
  See `basics/uri.adoc:85–184` and `basics/error_model.adoc` at `req~ustatus-data-model-impl~3`.
* [UUID](../UPProtocol/Spec/Basics/UUID.lean) accepts any standalone word pair.
  Message and correlation identifiers require v7.
  [history_unique](../UPProtocol/Thm/Basics/UUID.lean)
  assumes an atomic, retained log, with time and entropy supplied by the caller.
  See `basics/uuid.adoc:112–136` and `basics/uattributes.adoc:232–273`.
* [UAttributes](../UPProtocol/Spec/Basics/UAttributes.lean) starts with extracted descriptor
  fields. Use `readEncoding?` before scalar merging if occurrences are available.
  `sendRaw` routes an unset or unknown kind to InvalidArgument. Payload presence distinguishes
  empty bytes from absence. W637 rejects priorities outside 0–7 for every kind.
  Zero means unset and defaults to CS1 on non-requests. Request origination supplies CS4 only
  for API omission. Checked requests need a positive TTL and a class from CS4 through CS6.
  [validation_iff](../UPProtocol/Thm/Basics/UAttributes.lean) checks the 34 rows and additional
  send conditions, sharing the address, trace and v7 predicates. `success_iff_handed` equates
  Ok and handover. External refusal inputs must carry non-Ok codes.
  See `basics/uattributes.adoc` at `def~umessage-send-validation-set~1`,
  `dsn~up-attributes-traceparent~2` and `up-l1/utransport.adoc:252–310`.
* [Status](../UPProtocol/Spec/Basics/Status.lean) gives the W637 class descriptions.
  CS2 covers operations, administration and management. CS3 covers multimedia streaming.
  CS5 means important traffic, with signaling as the example. Typical use is guidance only.
  [priority_table and deadline_past](../UPProtocol/Thm/Basics/Status.lean) check wire ranks,
  the request floor and arbitrary clock overruns. See `basics/upriority.adoc:26–58`.
  The shared Prelude owns the numeric tags. Its older CS2, CS3 and CS5 comments conflict
  with this table and are outside the Basics file set.
* [Rpc](../UPProtocol/Spec/Basics/Rpc.lean) checks typed provider outcomes and example bytes.
  [reply_passes](../UPProtocol/Thm/Basics/Rpc.lean) covers message fields. Only `produce?`
  checks freshness against the request and history. Provider success sends a present payload,
  possibly empty. A consumer can accept an absent payload. An omitted status means Ok.
  A present nonzero status wins even if a decoded detail disagrees. Delivery rechecks message
  TTL against wall time, while invocation expiry uses its selected creation clock.
  See `basics/error_model.adoc:125–183` and `up-l2/api.adoc:370–478`.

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
  `budget_trace` preserves a supplied placement ceiling. The W637 worked layout computes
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
  build, operation, allocator, domain, contract and policy.
  [configured_bounds](../UPProtocol/Thm/Basics/Permits.lean)
  requires live and peak derivations for the fixed-unit model. Measurement alone fails.
  See `heap-classes-and-permits.adoc` at `req~sdk-heap-class2-permit~1`.
* [HeapClasses](../UPProtocol/Spec/Basics/HeapClasses.lean) checks both wire declarations and
  computes the maximum over used directions, the binding and runtime providers.
  [class_two_witness and mixed_report](../UPProtocol/Thm/Basics/HeapClasses.lean) require a
  matching permit and retain its details on mixed Class 3 routes. A Class 3 provider alone
  needs no Class 2 permit. Process exposure and known failures have distinct report fields.
  See `heap-refusals-and-reports.adoc:383–473,583–585`.
* The deployment supplies truthful inventories, reviewed policies and scoped mechanisms.
  Type evidence of absent teardown establishes only cleanup and non-waiting release for decoded
  destruction. A nonallocating destructor can still wait. A provider-wide wait defeats an
  acquisition claim. Startup acquisition and failure cleanup are separate from runtime class.
  An autonomous release service needs immediate handoff, continuing charge and all six
  isolation checks. Required, established and admitted flags are distinct. Process survival
  is a separate check alongside the four guarantees in `resource-guarantees.adoc:29–76,107–347`.
* [Ledger](../UPProtocol/Spec/Basics/Ledger.lean) checks selection, context and conditions
  before dispatch. A provider refusal records the operation without changing any charge.
  [no_fallback](../UPProtocol/Thm/Basics/Ledger.lean) covers every finite suffix within the
  same route book. Operation IDs are stable in that book. Pending units remain charged.
  `operate` models one hold with one policy for resize and release. A move invalidates the old
  revision. A refused release allows a fresh retry. The ledger takes successful physical
  returns as observations. No provider capacity or implementation progress follows.
  See `memory-providers.adoc:81–238`, `memory-provider-usage.adoc:275–305,633–699` and
  `memory-provider-refusals.adoc:30–238`. Resource filenames above are under `basics/resources/`.

## Source questions from audit A06

The numbered entries match `SPEC-GAP` markers. Each pairs a witness with a conditional result.
Different interpretations can give different results on the same input.

1. **S01** — `repeated_widths` shows how merging hides overflow. `width_at_cursor` checks
   each occurrence. `encoding_occurrence` covers extracted encoding IDs.
2. **S02** — `ancestor_presence` distinguishes missing tags from explicit zero.
   `packed_present` requires tags 2, 3 and 4. Tag 2 packs low type and high instance.
   Absent authority means local in the example at `basics/uri.adoc:150`.
3. **S03** — `option_edges` and `option_roles` distinguish the option comments in
   `up-core-api/uprotocol/uoptions.proto:55–64,90–92,222–224` from usable endpoints.
   W637 settles the registry ranges. A short service label alone lacks a category.
4. **S04** — `version_exhaustion` and `version_available` place the last concrete major at
   254. `basics/versioning.adoc:40,91` supplies no migration rule.
5. **S05** — `ttl_presence_loss` and `ttl_semantics` show that wire tag 6 loses zero presence
   without changing expiry. W637 clarifies priority zero separately.
6. **S06** — `attachment_gap` compares the binding-only reading for a nonbinding provider.
   Only per-part coverage can certify a route. W637 settles mixed binding reports.
7. **S07** — `queued_after_failure` shows delivery can remain possible before any lease.
   `failed_reuse` proves the repaired physical-return rule when queues have drained.
8. **S08** — `wrong_method` and `consume_exact` expose the client policy of exact endpoints,
   priority, TTL and echoed identifier. Provider copying rules are separate.
9. **S09** — `unknown_status_loss` and `failure_preserved` retain unknown signed failures.
   Mapping these to a closed application enum remains unspecified.
10. **S10** — `issuer_collision` and `history_unique` distinguish independent issuers from
    one retained serialized history. The latter gives no cross-issuer collision bound.
