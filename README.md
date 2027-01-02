# Eclipse uProtocol — Lean 4 formal specification and verification suite

The [package manifest](lakefile.toml) identifies the model version (`0.12.4`). This project uses
Lean 4.36.0. The [root module](UPProtocol.lean) imports the executable definitions, proofs,
counterexamples, and walkthroughs for the sealed Stage 5 `up-spec` snapshot
(`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`).

## Reading the model

- [Spec](UPProtocol/Spec/) defines computable data types, validators, and transitions.
  There are no standalone proofs, tutorial commands, or `noncomputable` declarations in `Spec`.
  Layering, wire neutrality, kernel axioms, and computability are audited by
  `up-lean-check spec-audit` from `up-verify-harness`.
- [Thm](UPProtocol/Thm/) proves symbolic invariants and refusal precedence and pairs
  counterexamples with the assumptions needed for conditional guarantees, with zero `#guard`,
  `sorry`, `axiom`, `native_decide`, `decide +kernel`, `set_option`, or 0-arg concrete `rfl`
  ground tests.
- [Proof](UPProtocol/Proof/) holds the Aeneas/Rust bridge definitions and lemmas
  (`UPProtocol.Proof.Platform.AeneasBridge`).
- [Examples](UPProtocol/Examples/) exercises accepted and refused operations using executable
  `#guard` checks and concrete ground tests.

The engineering guides connect the model to source clauses and explain the scope of each proof.

1. [Basics](docs/01-basics.md) follows a message from addressing to storage release.
2. [Transport](docs/02-transport.md) covers delivery, ownership, LoLa, and iceoryx2.
3. [Wires](docs/03-wires.md) follows a frame through protection, decoding, and delivery.
4. [Execution](docs/04-execution.md) covers RPC, streaming, subscriptions, discovery, and uTwin.
5. [Safety and composition](docs/05-safety.md) covers the `ModeLock` strict-mode state machine
   and a protected Publish route from installation through replay checks, timing, and cleanup.
6. [Platform](docs/06-platform.md) maps installation checks to proofs and deployment evidence.
7. [XCDR2 interop](docs/07-xcdr2-interop.md) documents XCDR2 / CDR2 wire encapsulation, sizing,
   and decoding status rules.

## Model highlights (v0.12.0–v0.12.2)

- **Inductive custody and budget preservation without post-hoc guards:**
  [ReturnBank](UPProtocol/Spec/Profile/Transport/ReturnBank.lean) and
  [Profile.Transport.Owned](UPProtocol/Spec/Profile/Transport/Owned.lean) replace post-hoc
  invariant guards with constructive pre-checks and inductive closure proofs
  (`propose_valid`, `step_valid`, `history_valid`, `receiveHead_valid`, `send_within_budget`,
  `receive_within_budget`, `receiveChecked_within_budget`).
- **One-way `ModeLock` strict-mode state machine:**
  [StrictMode](UPProtocol/Spec/Safety/StrictMode.lean) and
  [Startup](UPProtocol/Spec/Safety/Startup.lean) define the build-indexed `Selection` algebra and
  linear-token `ModeLock` lifecycle (`init` -> `running` -> `stopped`) with inductive proofs in
  [Thm.Safety.StrictMode](UPProtocol/Thm/Safety/StrictMode.lean) and
  [Thm.Safety.Startup](UPProtocol/Thm/Safety/Startup.lean) (`reachable_locked_enforced`,
  `consumed_token_never_admitted`), wired directly into
  [EndToEndFFI](UPProtocol/Spec/Safety/EndToEndFFI.lean) and
  [Platform.Contract](UPProtocol/Spec/Platform/Contract.lean).
- **Nonzero startup epochs and canonical native profile checks:**
  `installChecked`, `install`, `reinstallChecked`, `reinstall`, and `platformInstalled` accept an
  optional `entryTick : Nat := 0` (`nonzero_entryTick_no_spurious_miss`), and
  [Profile.Wires.Native](UPProtocol/Spec/Profile/Wires/Native.lean) folds checked peer ABI, live
  copy-destination exclusion, and claim-threaded RPC commit into canonical transitions.
- **Domain-total Aeneas bridge:**
  [AeneasBridge](UPProtocol/Proof/Platform/AeneasBridge.lean) provides `TierATotal` and
  `TierBTotal` bridges (with vacuous legacy `TierA`/`TierB` removed) together with unsigned
  wrapping/checked subtraction and signed `isize` overflow/underflow lemmas.
- **Canonical checked transitions and arbitrary-key RPC slots:**
  [EndToEndFFI](UPProtocol/Spec/Safety/EndToEndFFI.lean) uses `reportAccepted`/`stepTimely`/
  `runTimely` directly (removing deadlocking `reportOK`/`step`/`run`),
  [Wires.Serialized](UPProtocol/Spec/Wires/Serialized.lean) and
  [Profile.Wires.Serialized](UPProtocol/Spec/Profile/Wires/Serialized.lean) expose only the
  inner-input-bound-checked `receiveValueChecked`/`receiveValueBoundedChecked`, and
  [Execution.Rpc](UPProtocol/Spec/Execution/Rpc.lean) and
  [Profile.Execution.Rpc](UPProtocol/Spec/Profile/Execution/Rpc.lean) generalize caller slots
  from the legacy 2-slot `Bool` cap to arbitrary `Nat` slot keys.
- **Transport, execution, wire, and XCDR2 coverage:**
  Protocol-neutral [Basics](UPProtocol/Spec/Basics/), [Transport](UPProtocol/Spec/Transport/),
  [Execution](UPProtocol/Spec/Execution/), [Safety](UPProtocol/Spec/Safety/), and
  [Platform](UPProtocol/Spec/Platform/) modules remain isolated from concrete serialized codecs
  ([Protobuf](UPProtocol/Spec/Wires/Protobuf.lean), [Xcdr](UPProtocol/Spec/Wires/Xcdr.lean),
  [XcdrInterop](UPProtocol/Spec/Wires/XcdrInterop.lean)).

## Verification

Verification uses stock Lean 4.36.0 tools (`lake`, `leanexport`, and `lake check --paranoid`),
`up-lean-check` from `up-verify-harness`, and standalone `nanoda_bin` `0.4.33`
(`ammkrn/nanoda_lib` commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25`) built from source with
pinned Rust `1.100.1` (`rustup toolchain install 1.100.1 --profile minimal` and
`cargo +1.100.1 build --release --locked --bin nanoda_bin`). For the exact 23 headline roots used
in theorem-scoped replay, see [.github/workflows/release.yml](.github/workflows/release.yml).

```bash
# 1. Fresh stock Lake build across all role targets (warnings are errors)
lake --no-cache --wfail build UPProtocol UPProtocolSpec UPProtocolTheorems UPProtocolExamples

# 2. Kernel-Expr audit + export minimal Nanoda declaration root list
up-lean-check spec-audit --project . --export-roots /tmp/nanoda_roots.txt --json

# 3. Module-wide external kernel replay with pinned standalone nanoda_bin 0.4.33
#    ("num_threads": 2 also works for tighter local RAM)
cat <<'EOF' > /tmp/nanoda.json
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4,
  "stack_size_bytes": 134217728,
  "print_axioms": false,
  "print_success_message": true
}
EOF
mapfile -t decl_roots < /tmp/nanoda_roots.txt
LEAN_ABORT_ON_PANIC=1 LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  "$(lean --print-prefix)/bin/leanexport" UPProtocol UPProtocol.Proof.Platform.AeneasBridge -- \
  "${decl_roots[@]}" | "$HOME/.local/share/nanoda-0.4.33/nanoda_bin" /tmp/nanoda.json

# 4. Theorem-scoped 6-kernel paranoid replay (uses fail-closed bwrap sandbox).
#    Populate headline_roots with the exact 23 headline roots in
#    .github/workflows/release.yml ("Theorem-scoped paranoid multi-kernel replay").
headline_roots=(
  # Copy the 23 headline roots from .github/workflows/release.yml here.
  UPProtocol.Safety.reachable_locked_enforced
)
LEAN_ABORT_ON_PANIC=1 lake env leanexport UPProtocol UPProtocol.Proof.Platform.AeneasBridge -- \
  "${headline_roots[@]}" > /tmp/scoped.ndjson
lake check --from-export=/tmp/scoped.ndjson --paranoid
```

[Lake](lakefile.toml) builds `UPProtocol` (including `UPProtocol.Proof.Platform.AeneasBridge`) as
the default target, disables `autoImplicit` and `relaxedAutoImplicit`, and enables
`linter.unusedVariables`, `linter.missingDocs`, and `linter.checkUnivs`.

`up-lean-check spec-audit` checks compiled `.olean` kernel environments with zero `.lean`
source-text parsing:

- **Kernel axioms and trust:** every declaration in project modules depends only on standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, `unsafe`, `partial`,
  `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler`, custom axioms, or forbidden
  non-core `opaque` declarations.
- **Spec computability and anti-vacuity:** `UPProtocol.Spec.*` declarations stay computable and
  `UPProtocol.Thm.*` avoids trivial/vacuous patterns.
- **Role and layer DAG monotonicity:** `Spec`, `Thm`, `Examples`, and
  `UPProtocol.Proof.Platform.AeneasBridge` obey strict layer ordering and acyclicity.
- **Wire neutrality:** protocol-neutral `UPProtocol.Spec` roots (`Prelude`, `Basics`, `Transport`,
  `Execution`, `Safety`, `Platform`) never transitively import concrete serialized wire codecs
  (`Protobuf`, `Xcdr`).
- **Nanoda root export:** `--export-roots` computes the minimal safe CLI root cover so `leanexport`
  excludes unused prelude metaprogram axioms (such as `Init.Prelude.sorryAx`) and module-wide
  `nanoda_bin` replay runs with `"unpermitted_axiom_hard_error": true`.

GitHub Actions `ubuntu-24.04` runners configure an AppArmor profile for `bwrap` and fail closed
if the `bwrap --unshare-all` probe fails, so both CI and local runs execute
`lake check --from-export ... --paranoid` inside the real `bwrap` sandbox without bypass flags.

## Holdout results

| Evaluation | Overall | HIGH | Writer permission |
| --- | --- | --- | --- |
| v0.9.0 original blind holdout | 89/90 | 83/84 | Sole survivor |
| v0.9.1 exposed regression replay | 90/90 | 84/84 | Killed |

Both runs used the same 90 cases. There was no new draw. The original blind score stands.
The surviving case replaced `&&` with `||` at `UPProtocol/Spec/Profile/Transport/Iceoryx2.lean:599`.
The proofs and examples require both a granted phase and sender permission.
The unwritten-writer guarantee covers successful profile grants followed by any number
of successful cuts. It excludes raw pool edits and arbitrary record updates.

## Scope

The model and proofs cover protocol semantics and safety contracts under their stated
assumptions. They do not certify an SDK, a runtime, compiler or ABI layout, a hardware fault
model, or a cryptographic primitive. The [wire identity model](UPProtocol/Spec/Wires/Identity.lean)
computes SHA-256 over bounded tuples without establishing its cryptographic security.

`PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`
