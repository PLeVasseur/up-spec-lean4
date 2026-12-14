#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="${TMPDIR:-/var/tmp}"

echo "[1/6] Checking line width (<= 100 cols), Spec computability, and forbidden constructs..."
# One shared Lean lexer (scripts/check_layering.py) drives this scan and the layering/role/header
# checks: comments become whitespace (never token glue), string and character-literal bodies are
# blanked with escape/backslash parity, and any unterminated or malformed lexical state fails.
python3 -B scripts/check_layering.py --source-scan

echo "[2/6] Checking Vertical Layering (L1) import DAG, source-role policy, and neutral citation purity..."
if [ -n "${UP_SPEC_TREE:-}" ]; then
  python3 -B scripts/check_layering.py --spec-tree "$UP_SPEC_TREE"
else
  python3 -B scripts/check_layering.py
  echo "SID_CHECK=SKIPPED (set UP_SPEC_TREE to validate oft-sid citations against pinned up-spec)"
fi

echo "[3/6] Running lake build (zero errors, zero warnings required)..."
BUILD_LOG="$(mktemp "${TMPDIR}/up-spec-lean4-build.XXXXXX.log")"
ELAB_EDGES="$(mktemp "${TMPDIR}/up-spec-lean4-elab-edges.XXXXXX.tsv")"
trap 'rm -f "$BUILD_LOG" "$ELAB_EDGES"' EXIT

lake build 2>&1 | tee "$BUILD_LOG"

if grep -E '^(warning:|error:)|: warning:|: error:' "$BUILD_LOG" >/dev/null; then
  echo "FAIL: compiler warnings or errors detected in lake build output." >&2
  exit 1
fi

echo "[4/6] Running independent full kernel replay (lake env leanchecker --fresh UPProtocol)..."
lake env leanchecker --fresh UPProtocol
echo "LEANCHECKER_REPLAY=PASS"

echo "[5/6] Kernel-level Lean.collectAxioms audit and elaborated import-graph parity check..."
# The expected module set is every source file under UPProtocol/ plus the root module.
# The audit fails unless the imported UPProtocol.* module set equals it exactly, AND unless
# the Lean kernel's elaborated direct UPProtocol.* import edges match check_layering.py exactly.
EXPECTED_MODULES="$(python3 -B - <<'PY2'
import glob
mods = sorted({"UPProtocol"} | {p[:-5].replace("/", ".")
              for p in glob.glob("UPProtocol/**/*.lean", recursive=True)})
print(", ".join("`" + m for m in mods))
PY2
)"
lake env lean --stdin <<LEAN
import Lean
import UPProtocol

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  let expected : List Name := [${EXPECTED_MODULES}]
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let imported := (modNames.toList.filter fun m => Name.getRoot m == \`UPProtocol)
  let missing := expected.filter fun m => !imported.contains m
  let extra := imported.filter fun m => !expected.contains m
  IO.println s!"MODULE_COVERAGE_EXPECTED={expected.length}"
  IO.println s!"MODULE_COVERAGE_IMPORTED={imported.length}"
  IO.println s!"MODULE_COVERAGE_MISSING={missing.length} MODULE_COVERAGE_EXTRA={extra.length}"
  if !missing.isEmpty || !extra.isEmpty then
    throwError m!"Module coverage mismatch: missing {missing}, extra {extra}"
  -- Dump EVERY direct import of every UPProtocol module, including external roots such as
  -- \`Lean\` and \`Std\`. check_layering.py judges external imports against the source allowance
  -- before it filters the UPProtocol-rooted edges for exact project-graph parity.
  let mut elabLines : Array String := #[]
  let mut elabProject := 0
  for i in [:modNames.size] do
    if h1 : i < modNames.size then
      let m := modNames[i]'h1
      if Name.getRoot m == \`UPProtocol then
        if h2 : i < modData.size then
          for imp in (modData[i]'h2).imports do
            elabLines := elabLines.push s!"{m}\t{imp.module}"
            if Name.getRoot imp.module == \`UPProtocol then
              elabProject := elabProject + 1
  IO.FS.writeFile "${ELAB_EDGES}" (String.intercalate "\n" elabLines.toList ++ "\n")
  IO.println s!"ELAB_IMPORT_EDGES={elabProject} ELAB_DIRECT_IMPORTS_ALL={elabLines.size}"
  let mut counts : Std.HashMap String Nat := {}
  let mut total := 0
  let mut bad : List (Name × List Name) := []
  let mut localAxioms : List Name := []
  for (n, info) in env.constants.toList do
    let inUpProtocolMod :=
      match env.getModuleIdxFor? n with
      | some idx =>
        if h : idx.toNat < modNames.size then
          Name.getRoot (modNames[idx.toNat]'h) == \`UPProtocol
        else
          false
      | none => Name.getRoot n == \`UPProtocol
    if inUpProtocolMod then
      let kind := match info with
        | ConstantInfo.thmInfo _ => "THEOREMS"
        | ConstantInfo.defnInfo _ => "DEFINITIONS"
        | ConstantInfo.opaqueInfo _ => "OPAQUES"
        | ConstantInfo.inductInfo _ => "INDUCTIVES"
        | ConstantInfo.ctorInfo _ => "CONSTRUCTORS"
        | ConstantInfo.recInfo _ => "RECURSORS"
        | ConstantInfo.quotInfo _ => "QUOTIENTS"
        | ConstantInfo.axiomInfo _ => "AXIOM_DECLARATIONS"
      counts := counts.insert kind (counts.getD kind 0 + 1)
      total := total + 1
      if let ConstantInfo.axiomInfo _ := info then
        localAxioms := n :: localAxioms
      let axioms ← Lean.collectAxioms n
      let extraAx := axioms.toList.filter fun ax => !(allowed.contains ax)
      if !extraAx.isEmpty then
        bad := (n, extraAx) :: bad
  IO.println s!"AXIOM_AUDIT_POPULATION=all-declarations-defined-in-UPProtocol-modules"
  IO.println s!"AXIOM_AUDIT_ALL_DECLS={total}"
  for kind in ["THEOREMS", "DEFINITIONS", "OPAQUES", "INDUCTIVES", "CONSTRUCTORS",
      "RECURSORS", "QUOTIENTS", "AXIOM_DECLARATIONS"] do
    IO.println s!"AXIOM_AUDIT_{kind}={counts.getD kind 0}"
  IO.println s!"AXIOM_AUDIT_VIOLATIONS={bad.length}"
  if counts.getD "THEOREMS" 0 == 0 then
    throwError m!"No UPProtocol theorems audited!"
  if counts.getD "OPAQUES" 0 > 0 then
    throwError m!"Opaque declarations found: {counts.getD "OPAQUES" 0}"
  if !localAxioms.isEmpty then
    throwError m!"Project-local axiom declarations found: {localAxioms}"
  if !bad.isEmpty then
    for (n, extraAx) in bad do
      IO.eprintln s!"DISALLOWED AXIOM in {n}: {extraAx}"
    throwError m!"Disallowed axioms found in {bad.length} declaration(s)"
LEAN

if [ -n "${UP_SPEC_TREE:-}" ]; then
  python3 -B scripts/check_layering.py --compare-elab-edges "$ELAB_EDGES" --spec-tree "$UP_SPEC_TREE"
else
  python3 -B scripts/check_layering.py --compare-elab-edges "$ELAB_EDGES"
fi
echo "ELAB_IMPORT_PARITY=PASS"

echo "[6/6] PASS: clean build (0 warnings, 0 errors), independent leanchecker kernel replay,"
echo "      <= 100 cols, 0 Spec noncomputable, 0 lexical/header errors, strict vertical layering &"
echo "      role DAG (0 import/role/citation/pin violations, exact elaborated import parity"
echo "      including external imports), exact UPProtocol module"
echo "      coverage, 0 opaque/local axioms, and 0 disallowed axioms in every declaration."
