# Eclipse uProtocol — Lean 4 Formal Specification & Verification Suite (`v0.5.0`)

Machine-checked, human-readable Lean 4 (`v4.36.0`) formal specification, invariant proofs,
specification counterexamples, and executable `#guard` walkthroughs for
the Eclipse uProtocol specification (`up-spec`, sealed tree
`tree_oid: 1563402e7290b88b8e19908e86b6adb57441df1e`; every cited SID and `path:line` citation
resolves identically in that tree).

## Architecture (Following `cedar-spec`, `Mathlib4`, `LNSym`, and `Veil`)

The codebase strictly separates executable semantics from proof tactics and tutorials:

- **`UPProtocol/Spec/`** — Pure, computable (`0` `noncomputable`), tactic-free protocol
  data types, state machines, validators, and transition functions readable directly by
  Rust and safety engineers.
- **`UPProtocol/Thm/`** — Machine-checked safety/liveness invariants, boundary lemmas,
  refusal-precedence theorems, and explicit counterexample + conditional-guarantee pairs.
- **`UPProtocol/Examples/`** — Executable `#guard` / `by decide` walkthrough traces
  exercising both happy-path deliveries and negative/fault/edge rejections.
- **`docs/`** — Engineering guides linking directly to `Spec/`, `Thm/`, `Examples/`, and
  exact `up-spec` `.adoc` / `oft-sid` citations with explicit proof-scope boundaries:
  - [01 — Basics](docs/01-basics.md) (`UUri`, `UUID`, `UAttributes`, `Startup`, `Permits`, `HeapClasses`, `OwnershipAndResources`)
  - [02 — Transport](docs/02-transport.md) (`PayloadPaths`, `Owned`, `ZeroCopy`, `SomeIp`, `LoLa`, `Iceoryx2`, `Bindings`)
  - [03 — Wires](docs/03-wires.md) (`E2EProfile`, `ReplayWindow`, `NativeWire`, `SerializedAndXCDR2`)
  - [04 — Execution](docs/04-execution.md) (`RpcExecution`, `Streamer`, `USubscription`, `UDiscoveryAndUTwin`)
  - [05 — Safety & Composition](docs/05-safety.md) (`StrictMode`, `AssumptionsOfUse`, `PendingCleanup`, `ProtectedTopic`, `EndToEndFFI`)

## Compiler Strictness & Verification

`lakefile.toml` enforces:
- `autoImplicit = false`
- `relaxedAutoImplicit = false`
- `linter.unusedVariables = true`
- `linter.missingDocs = true`

Run the full zero-warning build, independent `leanchecker` kernel replay, and kernel-level
`Lean.collectAxioms` check locally:

```bash
./scripts/verify.sh
```

CI runs `./scripts/verify.sh`, requiring **0 errors, 0 warnings, full fresh kernel replay
(`lake env leanchecker --fresh UPProtocol`), 0 forbidden metaprogramming or soundness-bypass tokens
(`sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`,
`partial`, `axiom`, `skipKernelTC`, `addDecl`, `addAndCompile`, `modifyEnv`, `maxHeartbeats`),
0 `noncomputable` in `Spec/`, max line length <= 100, and 0 disallowed axioms**. The axiom audit
first checks that the imported `UPProtocol.*` modules exactly match the source files. It then
covers every declaration defined in those modules, of every kind, and reports a count for each
kind. Only the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` are allowed, and
the project declares no axioms or opaques of its own.

## Verified `v0.5.0` build

`./scripts/verify.sh` on this release targets `up-spec` tree
`1563402e7290b88b8e19908e86b6adb57441df1e` and checks 150 modules (`MODULE_COVERAGE_IMPORTED=150`)
with independent `leanchecker --fresh` kernel replay, 31,001 kernel declarations (including 1,532
source theorems and 12,186 total theorem constants including compiler-generated lemmas, 15,939
definitions, 618 inductives, 1,640 constructors, and 618 recursors), 0 opaque or axiom
declarations, 0 disallowed axioms, 0 import or citation violations, and 0 lines over 100 columns.

## Scope & Honest Limitations

This repository provides a machine-checked formal model and executable oracle for protocol
semantics and safety-contract logic. It does **not** certify any Rust/C++ runtime
implementation, compiler/ABI layout, hardware fault model, or cryptographic primitive
(SHA-256 is modeled cleanly at the Language Library boundary).
