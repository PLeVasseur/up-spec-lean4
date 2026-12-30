# Eclipse uProtocol — Lean 4 formal specification and verification suite

The [package manifest](lakefile.toml) identifies the model version. This project uses
Lean 4.36.0. The [root module](UPProtocol.lean)
imports the executable definitions, proofs, counterexamples and walkthroughs for the sealed
Stage 5 `up-spec` snapshot (`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`).

## Reading the model

- [Spec](UPProtocol/Spec/) defines computable data types, validators and transitions.
  There are no standalone proofs, tutorial commands or `noncomputable` declarations in Spec.
  Seven `by` terms discharge evidence obligations in five definitions; changes to those
  proof-carrying definitions require review. Layering, wire neutrality, kernel axioms and
  source hygiene are verified by `up-lean-check spec-audit` via `up verify --stage lean`.
- [Thm](UPProtocol/Thm/) proves invariants and refusal precedence and pairs counterexamples
  with the assumptions needed for conditional guarantees.
- [Examples](UPProtocol/Examples/) exercises successful and rejected operations using
  executable `#guard` checks and proofs.

The engineering guides connect the model to source clauses and explain the scope of each proof.

1. [Basics](docs/01-basics.md) follows a message from addressing to storage release.
2. [Transport](docs/02-transport.md) covers delivery, ownership, LoLa and iceoryx2.
3. [Wires](docs/03-wires.md) follows a frame through protection, decoding and delivery.
4. [Execution](docs/04-execution.md) covers RPC, streaming, subscriptions, discovery and uTwin.
5. [Safety and composition](docs/05-safety.md) follows a protected Publish route from setup
   through replay checks, timing and cleanup.
6. [Platform](docs/06-platform.md) maps installation checks to proofs and deployment evidence.
7. [XCDR2 interop](docs/07-xcdr2-interop.md) documents XCDR2 / CDR2 wire encapsulation, sizing,
   and decoding status rules.

## Model updates in v0.11.5

- **SOME/IP correlation, translator & framing errata:**
  [Correlation](UPProtocol/Spec/Transport/Correlation.lean),
  [SomeIp](UPProtocol/Spec/Transport/SomeIp.lean) and
  [Translator](UPProtocol/Spec/Transport/Translator.lean) tie incoming `.association` reservations
  to their transport connection (reclaiming lost incoming entries on disconnect and compaction),
  enforce optional `historyCap` bounds in `serverStep`, reject 0-byte SOME/IP-TP segments, align
  `replyBody`/`answerSlot` on `.emptyOnly` errors and bodyless failure slots, enforce caller Rows
  1–4 ahead of Row 5 (`DeadlineExceeded`) and Row 7 (`Unavailable`) in `issueFailure`, admit the
  first late SD ACK after NACK for cleanup stop while suppressing duplicates, and parameterize
  allowed direct encodings.
- **SHM LoLa & iceoryx2 errata:**
  [LoLa](UPProtocol/Spec/Transport/LoLa.lean) and
  [Profile.LoLa](UPProtocol/Spec/Profile/Transport/LoLa.lean) preserve exposed contents and
  uncertainty on `finishSlot`, block `trySlot` while `awaiting` return debt is non-empty, pin
  channel stride, and bound zero-length offsets against `addressMax`.
  [Iceoryx2](UPProtocol/Spec/Transport/Iceoryx2.lean) and
  [Profile.Iceoryx2](UPProtocol/Spec/Profile/Transport/Iceoryx2.lean) freeze pools on producer
  death, prevent `history == capacity` wedges, keep queued borrows non-blocking on frozen pools,
  reject self-peers, reject null base addresses, and unify inclusive top-of-address-space bounds.
- **Subscription & Discovery errata:**
  [Subscription](UPProtocol/Spec/Execution/Subscription.lean) guards `handleSupersededStart` on
  empty direct holders, releases residual v4 peer leases on last-holder departure, enforces the
  `j.clock` monotonicity floor in `updateIntent`/`leaveIntent`, and keeps peer ordering in
  `handleMethod` / `Causal.joinMethod`.
  [Discovery](UPProtocol/Spec/Execution/Discovery.lean) refreshes expired `advertised` records in
  `Link.transmit` and treats `.remove` + `.notFound` as idempotent convergence.
- **E2E, Native, Lease, ProtectedTopic, XCDR2 & Classic errata:**
  [Slots](UPProtocol/Spec/Wires/Slots.lean) aligns overflow-path full-prefix `absent` parity with
  `Safety.Replay`; [Lease](UPProtocol/Spec/Wires/Lease.lean) detects zero-sized alias overlap in
  `rangesOverlap`; [Native](UPProtocol/Spec/Wires/Native.lean) and
  [Rpc](UPProtocol/Spec/Wires/Rpc.lean) zero padding bytes on `emitReply`/`emitValue` and prevent
  late non-member arrivals from clobbering `last` or charging on failed clocks;
  [ProtectedTopic](UPProtocol/Spec/Safety/ProtectedTopic.lean) counts `.inner` decode refusals and
  enforces `UUID.isV7` in `expiry`; [XcdrInterop](UPProtocol/Spec/Wires/XcdrInterop.lean) maps
  `.stringTooLong` to `.resourceExhausted`; and
  [Classic](UPProtocol/Spec/Transport/Classic.lean) admits `(>= 0x8000, some (authorityOnly B))`
  Publish filters in `Pattern.valid`.

## Model updates in v0.11.4

- **XCDR2 interop & MQTT 5 SUBACK hardening:** Added
  [XcdrInterop](UPProtocol/Spec/Wires/XcdrInterop.lean) and its
  [interop guide](docs/07-xcdr2-interop.md), and restricted `Classic.Broker.settleSubscribe` in
  [Bindings](UPProtocol/Spec/Transport/Bindings.lean) to OASIS MQTT 5.0 §3.9.3 Table 3-8 SUBACK
  codes (`0x00..0x02` and `subackRefusals`).

## Model updates in v0.11.3

- **Discovery CAP permission ordering:** [Discovery](UPProtocol/Spec/Execution/Discovery.lean)
  enforces CAP ordering (`caller <= threshold <= Query.maxLevel`) on topic lookup after freshness
  selection, defaults absent declarations to `Query.maxLevel`, preserves explicit zero, and rejects
  out-of-range declarations fail-closed ([Execution guide](docs/04-execution.md)).
- **Direct SOME/IP and stock `libvsomeip3` refusal:**
  [Correlation](UPProtocol/Spec/Transport/Correlation.lean),
  [SomeIp](UPProtocol/Spec/Transport/SomeIp.lean) and
  [Translator](UPProtocol/Spec/Transport/Translator.lean) add `UPProtocol.Transport.SomeIp.Direct`
  while keeping client-RPC unsupported on stock `libvsomeip3`, covering header/length splitting,
  SOME/IP-TP reassembly, failure-body and event-ID policies, injective instance tables, bounded
  `SessionID` recycling, and SD selector history.
- **Causal subscription fencing:** [Subscription](UPProtocol/Spec/Execution/Subscription.lean)
  (`UPProtocol.Execution.Subscription.Causal`) fences unordered start/stop races, preserves stop
  debt and relay reservations across intent supersession, command expiry, and authenticated reboot,
  and models v3/v4 method renumbering and snapshot revisions.
- **Additional transport, execution, and wire specs:** fenced
  [Streamer](UPProtocol/Spec/Execution/Streamer.lean) route retirement and Publish admission before
  fan-out, [LoLa](UPProtocol/Spec/Profile/Transport/LoLa.lean) stride and screened-pull bounds,
  [iceoryx2](UPProtocol/Spec/Transport/Iceoryx2.lean) checked shared-mapping extent before charging
  credits, [Classic.Broker](UPProtocol/Spec/Transport/Bindings.lean) MQTT 5 and Zenoh QoS 2 receipt
  and session rules, checked [Native](UPProtocol/Spec/Wires/Lease.lean) and
  [Replay](UPProtocol/Spec/Wires/Slots.lean) admission and floor models
  ([Wires guide](docs/03-wires.md)), and descriptor-directed
  [Protobuf.External](UPProtocol/Spec/Wires/Protobuf.lean) framing and return-route bounds.

## Shared semantics in v0.11.2

For a focused import use `UPProtocol.Spec.Basics.Envelope` or
`UPProtocol.Thm.Basics.Envelope`. The top-level `UPProtocol` module includes both.

The [checked envelope](UPProtocol/Spec/Basics/Envelope.lean) takes an explicit capacity
profile. Payload presence is independent of length. Envelope identity is independent of
payload encoding. [Octet operations](UPProtocol/Spec/Basics/Octets.lean),
[identity derivation](UPProtocol/Spec/Basics/Identity.lean) and
[clock samples](UPProtocol/Spec/Profile/Execution/Clock.lean) have no concrete codec imports.
The [Protobuf codec](UPProtocol/Spec/Wires/Protobuf.lean) remains an explicit wire choice.

[Deadlines](UPProtocol/Spec/Safety/Deadlines.lean) anchor the remaining wall-time budget
to a suspend-inclusive source. The existing profile's two-clock event projection remains
available. Provider replies require a distinct identifier and an explicit canonical status.
The reply construction theorem now takes freshness as a premise. The production path
checks that premise against both the request and the issuer history.

[Publication](UPProtocol/Spec/Safety/Publication.lean) reserves version zero for startup.
[Custody](UPProtocol/Spec/Safety/Custody.lean) records lost deliveries separately from
physical returns. The binding supplies durable storage, exclusive access, coherent reads
and truthful completion evidence. These models make no hardware qualification claim.

The [checked transport transitions](docs/02-transport.md) describe delivery, drain
and the physical return barrier. Use the checked entries for new implementations.
The historical compatibility predicates remain available for compatibility callers.
[Native details](docs/03-wires.md) include recursive layout validation and error clearing.
The [policy witness](UPProtocol/Spec/Safety/Startup.lean) checks a declared deployment
profile. These executable models and their examples are specifications. They do not
attest to a Rust binary, middleware installation or hardware configuration.

## Platform contract in v0.11.0

The [platform modules](UPProtocol/Spec/Platform/) state what a binding must supply for
one installation. [Admission](UPProtocol/Spec/Platform/Contract.lean) checks the target,
placement, providers, access, ordering, recovery and evidence identity in order.
The [installation theorem](UPProtocol/Thm/Platform/Contract.lean) also requires the
original checked installer and linked-image release gate. The
[examples](UPProtocol/Examples/Platform/Contract.lean) exercise eight modeled installations
across five target families. Hardware, timers, device completion and actual scheduling
remain external obligations. See the [traceability matrix](docs/06-platform.md).

Version 0.11.0 retained 5,565 source theorems and added 143 theorems and 125 controls.
That version contained 5,708 source theorems and 4,554 executable `#guard` checks in `UPProtocol`.

## Route diagnostics and scheduled returns in v0.10.0

The [route proofs](UPProtocol/Thm/Profile/Transport/Routes.lean) add exact failure values
and precedence for directional minima and explicit payloads. They compare Classic adapter
crossings, Owned copies and Zero-Copy loans. A typed round trip requires a decoder that
inverts the encoder at the emitted bytes. Opaque forwarding preserves the encoding.
[LoLa](UPProtocol/Thm/Profile/Transport/LoLa.lean) and
[iceoryx2](UPProtocol/Thm/Profile/Transport/Iceoryx2.lean) check physical limits at setup.

The same route proofs compose a LoLa pull and return with Streamer accounting, reserved
worker budgets and RPC notifications. The caller pairs the acquisition with a route and
ordinal, maps an envelope error to a primitive malformed loss and supplies the egress result.
The modeled finish follows completion of the return. The scheduler examples cover stale
generations, coalesced notifications, cancellation and the deadline boundary. These are
conditional composition laws over the existing transitions. They establish no runtime
scheduling guarantee or Rust implementation conformance.

All 5,523 v0.9.1 source theorems retain their statements and proofs. Version 0.10.0 added 42
and kept the executable Spec unchanged. The targeted v0.10.0 controls are separate from
the [historical holdout results](#holdout-results).

## Verification

Verification is driven by the `up` CLI and `up-lean-check` from `up-verify-harness` (`v2.0.x`),
with zero Python scripts in this repository.

```bash
# Full pipeline (workspace boundary check + Lean build, audit and external kernel replay)
up verify

# Lean stage only (build UPProtocol + AeneasBridge, spec-audit, nanoda_bin)
up verify --stage lean

# Scoped single-module iteration
up verify --stage lean -- --root UPProtocol.Thm.Execution.Discovery

# Workspace layout boundary check
up boundary
```

[Lake](lakefile.toml) builds `UPProtocol` (including `UPProtocol.Proof.Platform.AeneasBridge`) as
the default target, disables `autoImplicit` and `relaxedAutoImplicit`, and enables
`linter.unusedVariables` and `linter.missingDocs`. `up verify --stage lean` runs
`lake --no-cache --wfail build`, audits all compiled `UPProtocol` modules with
`up-lean-check spec-audit`, and replays every exported root declaration through the external
`nanoda_bin` Lean 4 kernel.

`up-lean-check spec-audit` checks:

- **Kernel axioms & trust:** every declaration in project modules depends only on standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `axiom`, `unsafe`,
  `partial`, `native_decide`, unapproved `set_option`, or non-core `opaque` declarations.
- **Role and layer DAG monotonicity:** `Spec`, `Thm`, `Examples`, and
  `UPProtocol.Proof.Platform.AeneasBridge` obey strict layer ordering and acyclicity.
- **Wire neutrality:** protocol-neutral `UPProtocol.Spec` roots (`Prelude`, `Basics`, `Transport`,
  `Execution`, `Safety`, `Platform`) never transitively import concrete serialized wire codecs
  (`Protobuf`, `Xcdr`).
- **Source hygiene:** rejects forbidden tokens, `#eval` outside `Examples/`, and unapproved
  external imports (`UPProtocol/Examples/Safety.lean` has zero `import Lean` or `#eval` audits).

To invoke `up-lean-check` directly after a fresh build:

```bash
lake --no-cache --wfail build
up-lean-check spec-audit --project .
```

## Holdout results

| Evaluation | Overall | HIGH | Writer permission |
| --- | --- | --- | --- |
| v0.9.0 original blind holdout | 89/90 | 83/84 | Sole survivor |
| v0.9.1 exposed regression replay | 90/90 | 84/84 | Killed |

Both runs used the same 90 cases. There was no new draw. The original blind score stands.
The surviving case replaced `&&` with `||` at `UPProtocol/Spec/Profile/Transport/Iceoryx2.lean:599`.
The new proofs and examples require both a granted phase and sender permission.
The unwritten-writer guarantee covers successful profile grants followed by any number
of successful cuts. It excludes raw pool edits and arbitrary record updates.

## Scope

The model and proofs cover protocol semantics and safety contracts under their stated
assumptions. They do not certify an SDK, a runtime, compiler or ABI layout, a hardware fault
model or a cryptographic primitive. The [wire identity model](UPProtocol/Spec/Wires/Identity.lean)
computes SHA-256 over bounded tuples without establishing its cryptographic security.

PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO

QEMU_EMULATED_ONLY · PRODUCT_QUALIFICATION_PASS = false
