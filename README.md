# Eclipse uProtocol — Lean 4 Formal Specification & Verification Suite (`v0.3.0`)

Machine-checked, human-readable Lean 4 (`v4.36.0`) formal specification, invariant proofs,
machine-checked specification counterexamples, and executable `#guard` walkthroughs for
the Eclipse uProtocol specification (`up-spec`, frozen baseline
`tree_oid: 92fa3d1590e9fcaf66719a35d1197ec89a2db983`, sealed Round 2 `W637`).

## Architecture (Following `cedar-spec`, `Mathlib4`, `LNSym`, and `Veil`)

The codebase strictly separates executable semantics from proof tactics and tutorials:

- **`UPProtocol/Spec/`** — Pure, computable (`0` `noncomputable`), tactic-free protocol
  data types, state machines, validators, and transition functions readable directly by
  Rust and safety engineers.
- **`UPProtocol/Thm/`** — Machine-checked safety/liveness invariants, boundary lemmas,
  refusal-precedence theorems, and explicit counterexample + conditional-guarantee pairs
  for genuine `up-spec` ambiguities.
- **`UPProtocol/Examples/`** — Executable `#guard` / `by decide` regression and tutorial
  traces exercising both happy-path deliveries and negative/fault/edge rejections.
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

Run the full zero-warning build and kernel-level `Lean.collectAxioms` check locally:

```bash
./scripts/verify.sh
```

CI (`.github/workflows/ci.yml`) runs `./scripts/verify.sh` on pushes to `main` and on pull requests,
requiring **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 `noncomputable` in `Spec/`,
max line length <= 100, and 0 disallowed axioms** across every declaration defined in `UPProtocol.*`
(only standard Lean 4 `[propext, Classical.choice, Quot.sound]`).

## Scope & Honest Limitations

This repository provides a machine-checked formal model and regression oracle for protocol
semantics and safety-contract logic. It does **not** certify any Rust/C++ runtime
implementation, compiler/ABI layout, hardware fault model, or cryptographic primitive
(SHA-256 is modeled cleanly at the Language Library boundary).
