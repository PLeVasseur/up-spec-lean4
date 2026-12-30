<!-- SPDX-License-Identifier: Apache-2.0 -->
# `up-spec-lean4` Repository Guide

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
> `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

## Layout

- `UPProtocol/Spec/`: Computable specs (no proofs or `noncomputable`).
- `UPProtocol/Thm/`: Universal symbolic proofs (`∀ ...`) and counterexamples.
- `UPProtocol/Examples/`: Executable `#guard` walkthroughs.

## Lean 4.36 Build & Verification

Toolchain: `leanprover/lean4:v4.36.0` (`defaultTargets = ["UPProtocol"]`,
`autoImplicit = false`, unused-variable & missing-docs linters enabled).

```sh
up verify                              # lean + boundary
up verify --stage lean                 # lake build, spec-audit, nanoda_bin
up verify --stage lean -- --root <MOD> # single-module audit + nanoda_bin
up boundary
```

Never pass `-j`/`-D` to `lake`, symlink `.lake/packages`, or run redundant
`lake env leanchecker --fresh` (`up verify` runs `nanoda_bin`).

## Proof Discipline & Docs

- Keep `UPProtocol/Thm/` symbolic (`∀ ...`, zero `sorry`/`axiom`, zero new `decide +kernel`);
  run bounded explorers in `/tmp` (no trace dumps or dup `#guard`/`decide` bloat).
- **Docs**: `../up-verify-harness/THREAT_MODEL.md` (honest-but-buggy; zero hand-rolled parsers or
  same-UID CTF), [`README.md`](README.md), `../up-verify-harness/.agents/skills/up-dev/SKILL.md`.
