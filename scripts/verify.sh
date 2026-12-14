#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="${TMPDIR:-/var/tmp}"

echo "[1/6] Checking line width (<= 100 cols), Spec computability, and forbidden constructs..."
python3 -B - <<'PY'
import glob, re, sys

lean_files = sorted(glob.glob("UPProtocol/**/*.lean", recursive=True) + ["UPProtocol.lean"])
width_bad = []
forbidden_re = re.compile(
    r'\b(sorry|admit|native_decide|unsafe|implemented_by|extern|skipKernelTC|'
    r'addDecl|addAndCompile|modifyEnv|csimp|partial|axiom|run_cmd|run_meta|'
    r'run_elab|elab|macro|syntax|maxHeartbeats)\b'
    r'|debug\.skipKernelTC'
    r'|(?<!\| )(?<!\.)\bopaque\b'
)
import_lean_re = re.compile(r'^\s*import\s+Lean\b')
IMPORT_LEAN_ALLOWLIST = {"UPProtocol/Examples/Safety.lean"}

def strip_comments(src: str) -> list[tuple[int, str]]:
    out = []
    depth = 0
    in_str = False
    for lineno, raw in enumerate(src.splitlines(), 1):
        buf = []
        i = 0
        n = len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""
            if depth == 0 and not in_str and ch == "-" and nxt == "-":
                break
            if not in_str and ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if depth > 0 and ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                if ch == '"' and (i == 0 or raw[i - 1] != "\\"):
                    in_str = not in_str
                    buf.append(" ")
                elif not in_str:
                    buf.append(ch)
            i += 1
        out.append((lineno, "".join(buf)))
    return out

real_forbidden = []
real_spec_noncomp = []
for path in lean_files:
    src = open(path, encoding="utf-8").read()
    for lineno, raw in enumerate(src.splitlines(), 1):
        if len(raw.rstrip("\r\n")) > 100:
            width_bad.append((path, lineno, len(raw.rstrip("\r\n"))))
    for lineno, code in strip_comments(src):
        if path.startswith("UPProtocol/Spec/") and re.search(r'\bnoncomputable\b', code):
            real_spec_noncomp.append((path, lineno, code.strip()))
        m = forbidden_re.search(code)
        if m:
            real_forbidden.append((path, lineno, m.group(0), code.strip()))
        if path not in IMPORT_LEAN_ALLOWLIST and import_lean_re.search(code):
            real_forbidden.append((path, lineno, "import Lean", code.strip()))

lakefile = open("lakefile.toml", encoding="utf-8").read()
for lineno, raw in enumerate(lakefile.splitlines(), 1):
    line = raw.split("#", 1)[0]
    m = re.search(r'skipKernelTC|maxHeartbeats|moreLeanArgs', line)
    if m:
        real_forbidden.append(("lakefile.toml", lineno, m.group(0), line.strip()))

print(f"SOURCE_SCAN_FILES={len(lean_files)} WIDTH_GT_100={len(width_bad)} SPEC_NONCOMPUTABLE={len(real_spec_noncomp)} FORBIDDEN={len(real_forbidden)}")
if width_bad:
    for x in width_bad[:20]:
        print("WIDTH_VIOLATION:", x, file=sys.stderr)
if real_spec_noncomp:
    for x in real_spec_noncomp[:20]:
        print("SPEC_NONCOMPUTABLE:", x, file=sys.stderr)
if real_forbidden:
    for x in real_forbidden[:20]:
        print("FORBIDDEN_CONSTRUCT:", x, file=sys.stderr)
if width_bad or real_spec_noncomp or real_forbidden:
    sys.exit(1)
PY

echo "[2/6] Checking Vertical Layering (L1) import DAG and neutral citation purity..."
python3 -B scripts/check_layering.py

echo "[3/6] Running lake build (zero errors, zero warnings required)..."
BUILD_LOG="$(mktemp "${TMPDIR}/up-spec-lean4-build.XXXXXX.log")"
trap 'rm -f "$BUILD_LOG"' EXIT

lake build 2>&1 | tee "$BUILD_LOG"

if grep -E '^(warning:|error:)|: warning:|: error:' "$BUILD_LOG" >/dev/null; then
  echo "FAIL: compiler warnings or errors detected in lake build output." >&2
  exit 1
fi

echo "[4/6] Running independent full kernel replay (lake env leanchecker --fresh UPProtocol)..."
lake env leanchecker --fresh UPProtocol
echo "LEANCHECKER_REPLAY=PASS"

echo "[5/6] Kernel-level Lean.collectAxioms audit of EVERY declaration by defining module..."
# The expected module set is every source file under UPProtocol/ plus the root module.
# The audit fails unless the imported UPProtocol.* module set equals it exactly.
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
  let imported := (modNames.toList.filter fun m => Name.getRoot m == \`UPProtocol)
  let missing := expected.filter fun m => !imported.contains m
  let extra := imported.filter fun m => !expected.contains m
  IO.println s!"MODULE_COVERAGE_EXPECTED={expected.length}"
  IO.println s!"MODULE_COVERAGE_IMPORTED={imported.length}"
  IO.println s!"MODULE_COVERAGE_MISSING={missing.length} MODULE_COVERAGE_EXTRA={extra.length}"
  if !missing.isEmpty || !extra.isEmpty then
    throwError m!"Module coverage mismatch: missing {missing}, extra {extra}"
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

echo "[6/6] PASS: clean build (0 warnings, 0 errors), independent leanchecker kernel replay,"
echo "      <= 100 cols, 0 Spec noncomputable, strict vertical layering DAG (0 import/citation"
echo "      violations), exact UPProtocol module coverage, 0 opaque/local axioms, and 0 disallowed"
echo "      axioms in every declaration."
