# 03 · From a physical frame to a delivered value

This chapter uses the sealed up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba` (v0.6.0).
The [model](../UPProtocol/Spec/Wires.lean), [proofs](../UPProtocol/Thm/Wires.lean) and
[scenarios](../UPProtocol/Examples/Wires.lean) run under Lean 4.36.0 with `./scripts/verify.sh`.
Source paths below start at `up-l1/wires/`. Rust overlays use
`safety/requirements/up-rust/up-l1/wires/`. The requirement names are the sealed `oft-sid` values.

## Follow a request

1. Fix a receiver plan for the method. [Identity](../UPProtocol/Spec/Wires/Identity.lean)
   checks the route fields, local declarations and independently configured authorities.
   If the source or applicable fixed sink has empty authority, both roles must agree on the
   canonical locality. Explicit `none` means the empty name. A missing declaration is an error.
   `enable` returns checked IDs tied to that plan or a named issue with the affected route,
   role and sender when present. A changed plan requires validation again.
2. Give the receiver the actual source after envelope, metadata and peer admission. A reply
   also needs a current method, request and generation tie. On applicable routes the raw
   five-field comparison precedes clocks, payload inspection, locality substitution and ID
   derivation. An explicit source bypasses that comparison only without an empty fixed sink.
   The shared [screen](../UPProtocol/Spec/Wires/Rpc.lean) delays later computations.
   Its trace records the common gates entered. Failure at membership yields just `[membership]`.
3. Use [Serialized.receiveValue](../UPProtocol/Spec/Wires/Serialized.lean) or
   [Native.assess](../UPProtocol/Spec/Wires/Native.lean). Absence and wrong identifiers mean
   `unprotected`. A present empty payload bearing the right identifier reaches either
   serialized corruption or native shape refusal. Apply a returned `Charge` once with `Rpc.post`,
   or with `Rpc.postTo` into the store of the tied plan. A response key has no service
   identity, so two services sharing a resource number share one key. Separate per-route
   totals need the plan-indexed `Rpc.Ledger` (`post_to_isolated`).
   The charge names the route, cause and counter, and hands the whole frame to deferred
   return. Credit stays charged until return completes.
4. The route selects a 32-byte topic or notification header or a 48-byte RPC header.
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

See `up-l1/wires/e2e-profile-v1/sender-membership.adoc` (`req~wire-e2e-data-id-membership-exact~1`),
Rust `safety/requirements/up-rust/up-l1/wires/e2e/rpc-method-headers.adoc` (`req~ssr-e2e-client-refusal-named~3`) and
`up-l1/wires/e2e/replay-window.adoc` (`req~wire-e2e-window-repeat-refused~1`).

## Read an RPC result

`Serialized.receiveReply` and `Native.receiveReply` return the new tenure state.
The client has no replay slot. Check the accepted outcome separately from a refused frame.

| Accepted outcome | Effect on the call | Application value |
| --- | --- | --- |
| Value | Complete successfully | Decoded value or checked native Value label |
| Ordinary error | Complete with protected status and optional detail | None |
| Final rejection | Complete with Aborted and the refusal kind | None |
| Advisory | Keep open and retain the latest kind | None |

An ordinary Aborted error remains distinct from final rejection. A refused frame can record
a cause without completing the call. Client refusal checks follow Stage 1–4b precedence
(`req~ssr-e2e-client-refusal-named~3`): corrupt framing/CRC/tuple, then undeclared data ID,
then identity mismatch, then Stage 4a echo checks (Source ID `misaddressed`, incarnation
`stale`, counter `wrong call`) strictly before Stage 4b outer status (`status mismatch`,
`client_echo_precedes_status_mismatch`). On reply construction, `replyHeader` and
`checkResponseFields` refuse every out-of-range header field or illegal response-tuple
component by its specific `HeaderField` name without truncation
(`req~wire-e2e-common-refusal-by-name~1`, `check_response_fields_iff`,
`reply_header_refuses_server_id`, `reply_header_refuses_client_id`,
`reply_header_refuses_counter`, `reply_header_refuses_incarnation`,
`reply_header_refuses_result`).

Supply one event per instant to `Rpc.step`. A tied successful arrival at the deadline wins.
Use the idle timer only in the absence of a competing arrival. The timer returns the closed
state and reports the last advisory ahead of any ordinary refusal, then the most recent
refusal if there was no advisory, then bare deadline expiry. Threading the closed state
prevents a second completion. The [client and server proofs](../UPProtocol/Thm/Wires/Rpc.lean)
include this boundary and the server's separate finality argument under a fixed-policy
history. See Rust `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc` (`req~ssr-e2e-final-completes-kind-named~1`).

## Storage, protection and decoding

Use a common `Rpc.Deployment` with one entry per distinct serialized composition and the actual
native assignment. Duplicate IDs disable the registry. F0E2 is illustrative fixture data.
The normative native profile is `e2e-native-v1`. The
[native proofs](../UPProtocol/Thm/Wires/Native.lean) relate released, ordered CRC spans to the
readable fields of a supplied layout. The 8192-byte cap applies to protected native extents.
For a response, physical size selects Value or header only. If both extents equal 48,
only a zero result and zero status select Value. Writer checks apply on the Value branch.

For a typed read use [Native.borrow](../UPProtocol/Spec/Wires/Lease.lean) once. It returns
the actual timed transaction, including a call or replay update even when no view issues.
A response needs a wall reading. Its wall limit always comes from the live call. The
monotonic operation bound is independent. A direct route checks writer integrity and
bilateral agreement. A copy route requires a stable, aligned, reserved private destination
disjoint from source storage. Every read checks source base, backing address, generation,
path and live owner. Release revokes reads even during deferred return. See the
[lease proofs](../UPProtocol/Thm/Wires/Lease.lean) and `up-l1/wires/native/frame-return-and-examples.adoc`
(`req~wire-native-view-lifetime~2`).

A serialized composition fixes the route kind, header-inclusive physical composition ceiling
`P_max` (`maxExtent`), operational route payload bound `B` (`routeBound`), and success, error
and control grammars. Four length quantities stay distinct
(`req~ssr-e2e-max-length-stated~3`, `req~ssr-e2e-serialized-maximum-setup-refused~1`):
the inner grammar maximum (`grammarMax`, visible to `effectiveMaxInput`), the inner writer's
declared output maximum (`maximum`, mapped by `declaredMaxLength` to `M + H` when finite and
`none` when unbounded), reader admissible input (`maxInput` / `admittedInputMax`, capped by
`outerCeiling = min(2^32 - 1, P_max, B)` without artificially capping at a smaller local
writer maximum), and the local route payload bound `B`. On a response route,
`admittedInputMax` and the send reservation (`attainableOutputMax`) are branch-wise maxima over
the success, error and control grammars (`branchMax`, `detailInputMax`, `detailOutputMax`), each
clamped to `outerCeiling`; the success-only figure is a separate, smaller fact
(`admitted_input_success_only`), not a reservation. `emitReply` checks `48 + body` against
`reservation` and `checkReply` checks the received extent against `admittedInputMax`
(`emit_reply_fits_reservation`, `reply_extent_fits_admitted`); see the
[57-byte error-detail control](../UPProtocol/Thm/Wires/Serialized.lean#L776-L782).
`setupCheck` is `structuralCheck` followed by `policyCheck`, so every operational send and
receive also requires the route's `DeploymentPolicy` ceiling (`operational_ceiling_unique`).
`structuralCheck` isolates checked `M + H`
arithmetic overflow, four-octet `Length` capacity (`2^32 - 1`), and composition `P_max`
separately from `B`, and rejects any private-use inner or detail identifier colliding with the
deployment's native identifier, any outer serialized identifier, another format, or another
version of the same format (`privateGrammarsConsistent`, `xcdrIdentifierValid`,
`private_grammar_ne_native`, `private_grammar_ne_outer`, `same_private_id_same_grammar`,
`req~wire-xcdr2-identifier-not-other-format~2`). A `DeploymentPolicy` (`setupUnderPolicy`,
`same_policy_same_ceiling`) pins `P_max` per outer composition identifier in the deployment
while keeping `routeBound` per-route. The supplied adapters use raw or counted bytes and
[XCDR2](../UPProtocol/Spec/Wires/Xcdr.lean). The latter aligns each field and array to its
element primitive width capped at 4 (`req~wire-xcdr2-alignment~2`, `alignment_start_multiple`,
`alignment_array_uses_element`), uses declared writer alternatives with unique body lengths per
distinct field list, validates Booleans even for skipped fields, and supplies defaults for an
absent suffix only on a successful decode after all six byte checks and declared allocations
(`req~wire-xcdr2-fewer-fields-defaulted~3`, `fewer_fields_defaulted_on_success`). Padding can
make different body lengths yield the same total size. See the
[evolution proofs](../UPProtocol/Thm/Wires/Xcdr.lean).

A forbidden body on a header-only row is corrupt. A malformed body under a selected grammar
is invalid inner input. A declared returning allocation failure maps to ResourceExhausted.
An error after reservation consumes the counter. An inner refusal after replay commit
preserves that commit. The [serialized proofs](../UPProtocol/Thm/Wires/Serialized.lean)
cover these boundaries. See `up-l1/wires/e2e/headers-and-records.adoc`
(`req~wire-e2e-serialized-distinct-encoding-id~1`).

## Reading the figures

[Slots](../UPProtocol/Spec/Wires/Slots.lean) records the join coordinates when a sender first
joins. Only a run adoption (a resync, re-adoption included) changes the two adoption figures:
a join and an immediate restart change neither (`join_no_adoption`, `restart_no_adoption`).
At an adoption at counter `c`, `c` is added to the not-delivered figure; the sum can overcount
on re-adoption. Never-arrived is `c` less the distinct arrivals of that incarnation below `c`,
including refused ones (`resync_adoption`). Adopting at 5 after arrivals 1, 1, 3 therefore
gives 3. Evidence and uncertainty markers each have a fixed logical budget. Missing evidence
gives unknown, distinct from exact zero. Marker overflow conservatively makes nonempty prefixes
unknown. A later exact contribution cannot repair an incomplete sum. Replay runs independently
of both budgets.

The neutral per-sender slot figures carry no publication ceiling (`ceiling = none`), whereas
neutral route-level refusal totals updated by `Rpc.post` / `Rpc.postTo` unconditionally saturate
at `2^32 - 1` via `sat`, independently of optional slot ceilings. Under the Rust profile
(`rustTable` and `rustSlot` with `rustCeiling = some (2^32 - 1)`), `rust_ceiling_kept` preserves
the ceiling across transitions, and three categories stay distinct: (1) saturating per-sender
counters (`lost`, `late`, `gaps`, `restarts`, `resyncs`, `refused`) are numerically bounded by
`2^32 - 1` (`rust_account_counters_bounded`), alongside the unresolved window-hole gauge
`pending`; (2) adoption counts carrying history precision (`notDelivered`, `neverArrived`,
`cumulative`) publish `.exact n` only for `n < 2^32 - 1` (`rust_reading_exact_lt_u32`), with
separate `.saturated` and `.unknown` labels, except that the cumulative figure is a
`Cumulative` record whose capped floor and two independent sticky flags, `saturated` and
`incomplete`, can hold together (`cumulative_unknown_keeps_floor`, `sticky_unknown`,
`rust_cumulative_monotone`; see the
[saturated and incomplete profile slot regression](../UPProtocol/Thm/Profile/Wires/Serialized.lean#L257-L259));
and (3) join coordinates (`join : Option Stamp`)
preserve the full 48-bit counter and 80-bit incarnation intact without u32 narrowing or
saturation (`rust_join_preserves_full_stamp`). See Rust
`safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc`
(`req~ssr-e2e-never-arrived-reported-at-adoption~2`) and
`safety/requirements/up-rust/up-l1/wires/e2e/arrival-history.adoc`
(`req~ssr-e2e-lost-history-safe~1`).

## Source clauses and their checks

The [epoch proofs](../UPProtocol/Thm/Wires/Epoch.lean) cover recovery and retirement in
`up-l1/wires/e2e/incarnations-and-resync.adoc`.

* **Run completion** (`req~wire-e2e-run-adopted~2`). A run needs enough strict record highs.
  For N = 2, 0, 2, 1 leaves count 1 and last 2; counter 3 completes the run. `recovery`
  requires representable counters above the current maximum and makes no unconditional
  liveness claim.
* **Recovery cost.** The source already qualifies its cost statement to a fresh, uninterrupted
  run of qualifying arrivals. `wire_restart_cost` proves exactly that case. After candidate 0
  an old-reference duplicate need not reset the run, and a duplicate candidate can add a
  refusal.
* **Pending holes** (Rust `safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc`). After 4 and 6, 5 stays
  pending until filled, evicted at 69 or flushed on reference change. Joining at 6 places 5
  below the floor.
* **Strict retirement.** RPC kind 6 for strict retirement and kind 1 otherwise; neither starts
  or extends a run.
* **First delivery** (`up-l1/wires/e2e/frame-checks-and-refusals.adoc`,
  `req~wire-e2e-first-frame-delivered~2`). The clause selects the first frame that acquires the
  sender's slot lock; an earlier arrival can lose the lock between preflight and acquisition.
  `initial_race`, `race_join` and `first_winner` follow successful acquisition order.
* **Torn copies.** A torn-copy refusal needs a known CRC mismatch, and the stored CRC takes part
  in detection. Excluded native padding and alignment gaps can change without changing the
  verdict. Arbitrary multi-byte fault detection is not claimed.
* **Native CRC vectors** (`up-l1/wires/e2e-profile-v1/native-profile-v1.adoc`). The 56-byte example with 45
  covered bytes and the WV25/26 records with 128 physical and 49 covered bytes both give CRC
  AA31BEC9A2AEDFE4.
* **XCDR2 publication** (`up-l1/wires/xcdrv2/decoding-and-validation.adoc`). Six-check byte validity is
  distinct from successful publication at a declared allocation site (`xcdr_publication`).

## Entry points and the evidence they carry

* `Native.assess` is the neutral native entry. `Profile.Wires.Native.assessProfile` is the
  profile entry for both access paths; `assessCopy` is the same transition and also returns
  the trace of shared-source copy passes (`assess_copy_is_assess_profile`).
* Time: neutral `timedReply`, serialized `receiveReplyClocked`, profile `assessProfile` and
  `receiveReplyArbitrated` all judge the wall reading, call deadline, response creation time
  with matched TTL and any operation bound separately through `timeVerdict`. Only call expiry
  and a failed clock read end a call; a failed clock read posts no frame debit.
* Copy: on a copy route nothing is copied before tie, membership, clocks, protection, setup,
  encoding, storage and extent admission (`precheck_zero_reads`, `extent_zero_reads`). An
  undeclared identifier on an unprotected route is compared once and refused with no extent
  comparison and no copy (`plain_mismatch_exit`); on a protected ingress route another
  identifier or an absent payload is refused as unprotected before any copy
  (`protected_other_identifier_unprotected`). For a definite Value the writer identity is
  compared on the acquired metadata before any copy, and an equal-extent tie is decided from
  the private header (`precheck_value_writer_refused`, `admit_tie_identity_refused`). An
  admitted frame is copied in exactly one bounded pass (`copy_single_pass`,
  `admitted_reads_at_most_one`). Value validation is a statement about the verified row: on a
  copy route with a passed precheck, any verified row is exactly the private image
  `f.packet` (`copy_verified_is_image`). Client completion is a separate statement: an
  accepted RPC completion is classified from that verified row only
  (`completion_from_verified`). The full modeled trace of one public transition, including
  the refused case with no copy, no image and no view, is `receive_copy_trace_exact`. These
  are statements about modeled transitions and their counts, not about any runtime.
* Publication: the profile accepts a Value only with complete evidence
  (`admitted_value_complete`); `publishProfileValue` refuses an incomplete Value and records it
  on the open call (`unchecked_value_refused_and_recorded`). Typed reads of a private image need
  an `ImageView`, which exists only after successful validation (`validate_image_checked`).

## Additional wire and profile invariants

* Both serialized receive paths check the full extent against `outerCeiling`
  (`min(2^32 - 1, P_max, B)`) before integrity or replay, and replies against the branch-wise
  `admittedInputMax` (`reply_extent_fits_ceiling`, `reply_extent_fits`,
  `reply_extent_fits_admitted`, `oversize_not_committed`, `over_route_bound_not_committed`).
* `timeVerdict` separates call expiry, clock failure, response age and operation
  expiry. Only the first two end a call (`frame_only_pending`, `clock_failure_ends`,
  `req~wire-native-deadline-acceptance-events~4`).
* On a copy route the profile layer acquires an immutable private image once, after
  admission; the verified row is that image (`precheck_zero_reads`,
  `copy_verified_is_image`) and a completion comes only from it (`completion_from_verified`).
* Admitted storage has a non-null address, even for a zero-byte value.
* Counted strings are bounded variable-length with finite grammar maximum `4 + (2^32 - 1)`,
  exposed to both `bound` and `effectiveMaxInput` (`effective_max_input_bytes`).
  `reservation` (`attainableOutputMax`) and `admittedInputMax` intersect inner bounds with
  `outerCeiling = min(2^32 - 1, P_max, B)`.
* A deployment assigns each outer identifier to one whole-format composition description
  (`same_id_same_format`, `same_id_same_details`), enforces deployment-wide private-identifier
  exclusivity across native, outer, inner and detail grammars (`private_grammar_ne_native`,
  `private_grammar_ne_outer`, `same_private_id_same_grammar`), and under `DeploymentPolicy`
  fixes one physical `P_max` per outer identifier while leaving local `routeBound` per-route
  (`same_policy_same_ceiling`).
* `Configured` keeps optional configuration separate from the mandatory declaration.
  `authorityAgreement` implements the four pairs of
  `req~wire-e2e-data-id-setup-authority-context-checked~2`.
* Expiry is committed only strictly after `D` or on a failed clock read; an observation at
  exactly `D` that finds an operation pending commits nothing, and a cancellation commits only
  while pending and timely (`timer_at_deadline_pending`, `cancellation`, `settle_preserves`).
* The outer status is carried losslessly: absence is `0`, and `17`, `65536` or a negative value
  never matches a protected status (`unrecognized_status_refused`).
* A deployment identifier fixes the whole on-wire format, including error and refusal detail
  grammars (`same_id_same_details`).
* Neutral finality is a parameter over the shared `undeliverable` fact; the Rust profile
  instantiates it (`profile_answer_rust_final`) and derives strict mode from eligibility
  (`rust_policy_eligible`).
* Sending roles are checked for kind-specific tuple coherence before derivation, and emissions
  take their header family from the role (`open_bound_rejects_incoherent`,
  `send_serialized_family`, `emit_native_postcondition`).
* Native transmission ties the initialized bytes to the layout partition
  (`reachable_initialized_from_write`, `sent_after_initialized`); a released lease key stays
  revoked (`custody_revocation_persists`).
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
Coverage is limited to the stated models and premises. Every SID and `path:line` citation in
this chapter resolves identically in `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. SDK credit is zero.
