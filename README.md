# Eclipse uProtocol — Lean 4 formal specification and verification suite (`v0.9.1`)

This project models Eclipse uProtocol in Lean 4.36.0. The [root module](UPProtocol.lean)
imports the executable definitions, proofs, counterexamples and walkthroughs for the sealed
Stage 5 `up-spec` snapshot (`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`).

## Reading the model

- [Spec](UPProtocol/Spec/) defines computable data types, validators and transitions.
  There are no standalone proofs, tutorial commands or `noncomputable` declarations in Spec.
  Seven `by` terms discharge evidence obligations in five definitions. The
  [source checker](scripts/check_layering.py) binds each site to a unique qualified definition
  and the relevant field or subterm. The verifier follows the expected success branches
  in Lean's parsed syntax and elaborated definitions. It checks each returned constructor,
  evidence field and proof goal. Changes to these paths require review of the allowance.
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

## Verification

For the full check, point `UP_SPEC_TREE` at an unpacked copy of the sealed snapshot and run
the [verifier](scripts/verify.sh) from the project root.

```bash
UP_SPEC_TREE=/path/to/sealed/up-spec ./scripts/verify.sh
```

The verifier recomputes the snapshot's Git tree OID. It checks the exact spelling and revision
of each `oft-sid` citation in the Lean sources, this README and the Markdown guides against the
complete quoted declarations in the snapshot. The citation and safety provenance checks
resolve emphasis across paragraph lines and keep code spans literal. Reviewers must still
check that a cited path and line range support the claim.

The unpinned CI command, `./scripts/verify.sh`, reports `SID_CHECK=SKIPPED` without
`UP_SPEC_TREE`. Documentary pins are checked in either mode. The checker compares standalone
40-digit hexadecimal OIDs case-insensitively. A label for a historical reference or an external
commit applies only to the immediately following OID.

[Lake](lakefile.toml) disables `autoImplicit` and `relaxedAutoImplicit` and enables
`linter.unusedVariables` and `linter.missingDocs`. The verifier rejects warnings and errors.
It checks Lean lines against a 100-column limit and scans for forbidden constructs, including
`sorry`, `admit`, `native_decide`, custom axioms, opaque declarations and kernel-check overrides.
The shared lexer treats comments as whitespace and shields literal text and quoted identifiers.
It keeps interpolated expressions visible across whitespace and nested comments.

The source checker parses split and comment-separated imports, checks the layer and role
dependency graph and rejects late imports. Direct external imports may use `Std` or its
submodules anywhere. Only the [Safety example](UPProtocol/Examples/Safety.lean) may also import
`Lean` itself. The verifier compares the project and external edges with Lean's module headers,
excluding implicit `Init`, and checks that the root reaches every source module.

After `lake build UPProtocol`, `lake env leanchecker --fresh UPProtocol` replays the entire import
closure in a fresh kernel environment. The `Lean.collectAxioms` audit covers every declaration
defined in the project modules. Its only permitted dependencies on axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Verified v0.9.1 counts

| Pinned check | Result |
| --- | --- |
| Source and elaborated graph | 160 modules, 430 project edges, acyclic, exact parity |
| Source | 5,523 theorems and 4,429 `#guard` commands, excluding `#guard_msgs` |
| Snapshot | 9,878 distinct SIDs, 4,505 citations, 0 stale, 0 missing |
| Kernel declarations | 53,924 total, including compiler-generated declarations |
| Theorem constants and definitions | 24,084 theorems and 25,798 definitions |
| Other kernel declarations | 879 inductives, 2,283 constructors and 880 recursors |
| Trust audit | 0 project axioms, 0 opaque declarations, 0 disallowed dependencies |

## Holdout results

| Evaluation | Overall | HIGH | HOLD-089 |
| --- | --- | --- | --- |
| v0.9.0 original blind holdout | 89/90 | 83/84 | Sole survivor |
| v0.9.1 exposed regression replay | 90/90 | 84/84 | Killed |

Both runs used the same 90 cases. There was no new draw. The original blind score stands.
HOLD-089 replaced `&&` with `||` at `UPProtocol/Spec/Profile/Transport/Iceoryx2.lean:599`.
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
