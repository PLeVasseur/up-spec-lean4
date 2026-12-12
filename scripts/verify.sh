#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="${TMPDIR:-/var/tmp}"

echo "[1/4] Checking line width (<= 100 cols), Spec computability, and forbidden constructs..."
python3 -B - <<'PY'
import glob, re, sys

lean_files = sorted(glob.glob("UPProtocol/**/*.lean", recursive=True) + ["UPProtocol.lean"])
width_bad = []
spec_noncomp = []
forbidden_bad = []
forbidden_re = re.compile(r'\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b')

for path in lean_files:
    with open(path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\r\n")
            if len(line) > 100:
                width_bad.append((path, lineno, len(line)))
            # strip single-line comments for construct scan
            code = line.split("--", 1)[0]
            if path.startswith("UPProtocol/Spec/") and re.search(r'\bnoncomputable\b', code):
                spec_noncomp.append((path, lineno, line.strip()))
            if forbidden_re.search(code):
                # Ignore doc/comment-only occurrences inside /- ... -/ heuristically checked below
                forbidden_bad.append((path, lineno, line.strip()))

# Re-check forbidden_bad with block-comment stripping so doc comments mentioning sorry/native_decide don't false-positive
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
                    buf.append(ch)
                elif not in_str:
                    buf.append(ch)
            i += 1
        out.append((lineno, "".join(buf)))
    return out

real_forbidden = []
real_spec_noncomp = []
for path in lean_files:
    src = open(path, encoding="utf-8").read()
    for lineno, code in strip_comments(src):
        if path.startswith("UPProtocol/Spec/") and re.search(r'\bnoncomputable\b', code):
            real_spec_noncomp.append((path, lineno, code.strip()))
        if forbidden_re.search(code):
            real_forbidden.append((path, lineno, code.strip()))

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

echo "[2/4] Running lake build (zero errors, zero warnings required)..."
BUILD_LOG="$(mktemp "${TMPDIR}/up-spec-lean4-build.XXXXXX.log")"
trap 'rm -f "$BUILD_LOG"' EXIT

lake build 2>&1 | tee "$BUILD_LOG"

if grep -E '^(warning:|error:)|: warning:|: error:' "$BUILD_LOG" >/dev/null; then
  echo "FAIL: compiler warnings or errors detected in lake build output." >&2
  exit 1
fi

echo "[3/4] Running kernel-level defining-module Lean.collectAxioms audit across ALL UPProtocol.* modules..."
lake env lean --stdin <<'LEAN'
import Lean
import UPProtocol

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let modNames := env.header.moduleNames
  let mut auditedTheorems := 0
  let mut auditedAllDecls := 0
  let mut bad : List (Name × List Name) := []
  for (n, info) in env.constants.toList do
    let inUpProtocolMod :=
      match env.getModuleIdxFor? n with
      | some idx =>
        if h : idx.toNat < modNames.size then
          Name.getRoot (modNames[idx.toNat]'h) == `UPProtocol
        else
          false
      | none => Name.getRoot n == `UPProtocol
    if inUpProtocolMod then
      match info with
      | ConstantInfo.thmInfo _ =>
        auditedTheorems := auditedTheorems + 1
        auditedAllDecls := auditedAllDecls + 1
        let axioms ← Lean.collectAxioms n
        let extra := axioms.toList.filter fun ax => !(allowed.contains ax)
        if !extra.isEmpty then
          bad := (n, extra) :: bad
      | ConstantInfo.defnInfo _ | ConstantInfo.opaqueInfo _ =>
        auditedAllDecls := auditedAllDecls + 1
        let axioms ← Lean.collectAxioms n
        let extra := axioms.toList.filter fun ax => !(allowed.contains ax)
        if !extra.isEmpty then
          bad := (n, extra) :: bad
      | _ => pure ()
  IO.println s!"AXIOM_AUDIT_THEOREMS={auditedTheorems}"
  IO.println s!"AXIOM_AUDIT_ALL_DECLS={auditedAllDecls}"
  IO.println s!"AXIOM_AUDIT_VIOLATIONS={bad.length}"
  if auditedTheorems == 0 then
    throwError m!"No UPProtocol theorems audited!"
  if !bad.isEmpty then
    for (n, extra) in bad do
      IO.eprintln s!"DISALLOWED AXIOM in {n}: {extra}"
    throwError m!"Disallowed axioms found in {bad.length} declaration(s)"
LEAN

echo "[4/4] PASS: clean build (0 warnings, 0 errors), <= 100 cols, 0 Spec noncomputable, and 0 disallowed axioms."
