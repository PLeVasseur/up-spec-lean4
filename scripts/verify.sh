#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="${TMPDIR:-/var/tmp}"

echo "[1/3] Running lake build (zero errors, zero warnings required)..."
BUILD_LOG="$(mktemp "${TMPDIR}/up-spec-lean4-build.XXXXXX.log")"
trap 'rm -f "$BUILD_LOG"' EXIT

lake build 2>&1 | tee "$BUILD_LOG"

if grep -E '^(warning:|error:)|: warning:|: error:' "$BUILD_LOG" >/dev/null; then
  echo "FAIL: compiler warnings or errors detected in lake build output." >&2
  exit 1
fi

echo "[2/3] Running kernel-level Lean.collectAxioms audit across all UPProtocol.* theorems..."
lake env lean --stdin <<'LEAN'
import Lean
import UPProtocol

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut audited := 0
  let mut bad : List (Name × List Name) := []
  for (n, info) in env.constants.toList do
    if Name.getRoot n == `UPProtocol then
      match info with
      | ConstantInfo.thmInfo _ =>
        audited := audited + 1
        let axioms ← Lean.collectAxioms n
        let extra := axioms.toList.filter fun ax => !(allowed.contains ax)
        if !extra.isEmpty then
          bad := (n, extra) :: bad
      | _ => pure ()
  IO.println s!"AXIOM_AUDIT_THEOREMS={audited}"
  IO.println s!"AXIOM_AUDIT_VIOLATIONS={bad.length}"
  if !bad.isEmpty then
    for (n, extra) in bad do
      IO.eprintln s!"DISALLOWED AXIOM in {n}: {extra}"
    throwError m!"Disallowed axioms found in {bad.length} theorem(s)"
LEAN

echo "[3/3] PASS: clean build (0 warnings, 0 errors) and 0 disallowed axioms."
