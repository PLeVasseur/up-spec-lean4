# Eclipse uProtocol — Lean 4 Formal Specification & Verification Suite (`v0.6.0`)

Machine-checked, human-readable Lean 4 (`v4.36.0`) formal specification, invariant proofs,
specification counterexamples, and executable `#guard` walkthroughs for
the Eclipse uProtocol specification (`up-spec`, frozen Stage 5 Sealed tree
`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`). Every cited `oft-sid` is verified
mechanically, by exact literal spelling, against that tree (`scripts/verify.sh` with
`UP_SPEC_TREE`). `path:line` citations are validated manually for existence and meaning; no
tool checks that a line range states the cited clause.

## Architecture (Following `cedar-spec`, `Mathlib4`, `LNSym`, and `Veil`)

The codebase strictly separates executable semantics from proof tactics and tutorials:

- **`UPProtocol/Spec/`** — Pure, computable (`0` `noncomputable`) protocol data types, state
  machines, validators, and transition functions readable directly by Rust and safety
  engineers. Spec contains no standalone proofs (`theorem`, `lemma`, `example`), no tutorial
  commands (`#guard`, `#eval`, ...) and no tactic blocks, except 10 enumerated `by`
  obligations that discharge proof-carrying evidence fields inside 7 definitions
  (`SPEC_EVIDENCE_TACTIC_ALLOWLIST` in `scripts/check_layering.py`, checked per declaration).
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
0 `noncomputable` in `Spec/`, max line length <= 100, and 0 disallowed axioms**. One shared Lean
lexer drives the source scan and the header, role and citation checks: comments act as
whitespace, string and character-literal bodies are blanked with escape handling, and any
unterminated or malformed lexical state fails. The full module header is parsed (including
split and comment-separated imports). Direct imports outside `UPProtocol` are limited to the
toolchain `Std` library and the single `import Lean` of `Examples/Safety.lean`, checked both in
source and in the elaborated module headers. The axiom audit
first checks that the imported `UPProtocol.*` modules exactly match the source files. It then
covers every declaration defined in those modules, of every kind, and reports a count for each
kind. Only the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` are allowed, and
the project declares no axioms or opaques of its own.

## Verified `v0.6.0` build

`./scripts/verify.sh` on this release targets frozen Stage 5 Sealed `up-spec` tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba` (`UP_SPEC_TREE=...`; the tree's Git OID is
recomputed and must match; 2,431 cited `oft-sid` references are validated by exact spelling with
0 stale and 0 missing) and checks 150 modules (`MODULE_COVERAGE_IMPORTED=150`) with independent
`leanchecker --fresh` kernel replay, 37,207 kernel declarations (15,087 theorem constants
including compiler-generated lemmas, 18,866 definitions, 698 inductives, 1,858 constructors and
698 recursors), 2,192 source theorems (11 attribute-prefixed; 0 in `Spec/`) and 2,937 `#guard`
executable checks (0 in `Spec/`; `#guard_msgs` excluded), 0 opaque or axiom declarations,
0 disallowed axioms, strict L1 vertical layering and `Spec`/`Thm`/`Examples` role direction with
exact elaborated import-graph parity (370 project edges, `DAG=True`, 0 import, role, citation,
pin or lexical violations), and 0 `noncomputable` declarations in `Spec/`.

## Scope & Honest Limitations

This repository provides a machine-checked formal model and executable oracle for protocol
semantics and safety-contract logic. It does **not** certify any Rust/C++ runtime
implementation, compiler/ABI layout, hardware fault model, or cryptographic primitive
(SHA-256 is modeled cleanly at the Language Library boundary).
