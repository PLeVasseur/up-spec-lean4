# 03 · From a physical frame to a delivered value

This chapter uses the W637 up-spec tree `92fa3d1590e9fcaf66719a35d1197ec89a2db983`.
The [model](../UPProtocol/Spec/Wires.lean), [proofs](../UPProtocol/Thm/Wires.lean) and
[scenarios](../UPProtocol/Examples/Wires.lean) run under Lean 4.36.0 with `./scripts/verify.sh`.
Source paths below start at `up-l1/wires/`. Rust overlays use
`safety/requirements/up-rust/up-l1/wires/`. The requirement names are W637 `oft-sid` values.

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
   serialized corruption or native shape refusal. Apply a returned `Charge` once with `Rpc.post`.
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

See `e2e-profile-v1/sender-membership.adoc` (`req~wire-e2e-data-id-membership-exact~1`),
Rust `e2e/rpc-method-headers.adoc` (`req~ssr-e2e-client-refusal-named~1`) and
`e2e/replay-window.adoc` (`req~wire-e2e-window-repeat-refused~1`).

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
a cause without completing the call. Echo checks run in order of Source ID, incarnation,
counter and outer status. The names are misaddressed, stale, wrong call and status mismatch.
A forbidden internal tuple is already corrupt before those checks.

Supply one event per instant to `Rpc.step`. A tied successful arrival at the deadline wins.
Use the idle timer only in the absence of a competing arrival. The timer returns the closed
state and reports the last advisory ahead of any ordinary refusal, then the most recent
refusal if there was no advisory, then bare deadline expiry. Threading the closed state
prevents a second completion. The [client and server proofs](../UPProtocol/Thm/Wires/Rpc.lean)
include this boundary and the server's separate finality argument under a fixed-policy
history. See Rust `e2e/server-refusal-answers.adoc` (`req~ssr-e2e-final-completes-kind-named~1`).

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
[lease proofs](../UPProtocol/Thm/Wires/Lease.lean) and `native/frame-return-and-examples.adoc`
(`req~wire-native-view-lifetime~1`).

A serialized composition fixes the route kind, header-inclusive format maximum, operational
send bound and success, error and control grammars. Setup checks the minimum extent before
reservation. The supplied adapters use raw or counted bytes and
[XCDR2](../UPProtocol/Spec/Wires/Xcdr.lean). The latter uses declared writer alternatives,
a unique body length per distinct field list, Boolean validation even for skipped fields,
and defaults for an absent suffix. Padding can make different body lengths yield the same
total size. See the [evolution proofs](../UPProtocol/Thm/Wires/Xcdr.lean).

A forbidden body on a header-only row is corrupt. A malformed body under a selected grammar
is invalid inner input. A declared returning allocation failure maps to ResourceExhausted.
An error after reservation consumes the counter. An inner refusal after replay commit
preserves that commit. The [serialized proofs](../UPProtocol/Thm/Wires/Serialized.lean)
cover these boundaries. See `e2e/headers-and-records.adoc`
(`req~wire-e2e-serialized-distinct-encoding-id~1`).

## Reading the figures

[Slots](../UPProtocol/Spec/Wires/Slots.lean) retains the first join stamp. This model counts
each new floor, including the initial join and immediate restart, as an adoption. It adds
the adopting counter to the not-delivered figure. The sum can overcount on re-adoption.
For never-arrived, subtract distinct arrivals of that incarnation below the new counter,
including refused ones. At 5, arrivals 1,1,3 therefore give 3. Evidence and uncertainty
markers each have a fixed logical budget. Missing evidence can produce unknown, distinct
from exact zero. Marker overflow conservatively makes nonempty prefixes unknown.
Saturation has its own label. A later exact contribution cannot repair an incomplete sum.
Replay runs independently of both budgets. See Rust `e2e/diagnostic-figures.adoc`
(`req~ssr-e2e-never-arrived-reported-at-adoption~1`) and `e2e/arrival-history.adoc`
(`req~ssr-e2e-lost-history-safe~1`).

## W637 source checks

The [epoch proofs](../UPProtocol/Thm/Wires/Epoch.lean) cover recovery and retirement in
`e2e/incarnations-and-resync.adoc`. The following numbers refer to the A08 source findings.

* **S01** — RR7 now requires enough strict record highs. For N = 2, 0,2,1 leaves count 1
  and last 2. Counter 3 completes the run. `recovery` requires representable counters above
  the current maximum. It makes no unconditional infinite-liveness claim.
* **S02** — W637 replaces sends with qualifying arrivals. Exact cost still needs a fresh run.
  After candidate 0, an old-reference duplicate need not reset it. Counters 1,2,3 after
  that copy cost just one further stale at N = 2. A duplicate candidate can also add a
  refusal. `wire_restart_cost` proves the fresh, uninterrupted, strictly increasing case.
* **S03** — Rust `e2e/sending-state-and-counters.adoc` SS11 now distinguishes consumption
  from loss. After 4 and 6, 5 remains pending until filled, evicted at 69 or flushed on
  reference change. Joining at 6 instead places 5 below the floor.
* **S04** — NI4 now gives RPC kind 6 for strict retirement and kind 1 otherwise.
  Neither starts or extends a run.
* **S05** — `e2e/frame-checks-and-refusals.adoc` still says first passing frame. Between
  successful preflight and the lock an earlier arrival can lose. `initialRace` checks
  counters 4 and 6. `race_join` and `first_winner` use successful acquisition order.
* **S06** — DC3 now requires a known CRC mismatch for a torn-copy refusal. The stored CRC
  also participates in detection. Excluded native padding and alignment gaps can change
  without changing the verdict. This does not prove detection of arbitrary multi-byte faults.
* **S07** — `e2e-profile-v1/native-profile-v1.adoc` separates the 56-byte example with 45
  covered bytes from WV25/26 with 128 physical and 49 covered bytes. Both vectors give
  CRC AA31BEC9A2AEDFE4.
* **S08** — `xcdrv2/decoding-and-validation.adoc` distinguishes six-check byte validity
  from successful publication at a declared allocation site. See `xcdr_publication`.

## Evidence limits

The examples exercise 38 ID records, 30 RJ rejections and the 8 PC, 5 CS, 27 WV, 26 NV
and 3 SB records of the two frozen vector files. The model assumes truthful envelope,
clock, ABI, reserved-storage, allocation and deployment inputs. It assumes current state,
unique storage generations and serialized use of claims and returned deltas. Pure values
can be retained by a caller. Logical bounds and updates do not prove physical nonallocation,
atomic publication, timing, race freedom, forwarding, real cleanup or non-clonable leases.
Coverage is limited to the stated models and premises. SDK credit is zero.
