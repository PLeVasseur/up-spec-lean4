#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export TMPDIR="${TMPDIR:-/var/tmp}"

checker=(python3 -B scripts/check_layering.py)
pin=()
if [[ -n "${UP_SPEC_TREE:-}" ]]; then
  pin=(--spec-tree "$UP_SPEC_TREE")
fi

echo "[1/6] Checking line width (<= 100 cols), Spec computability, and forbidden constructs..."
"${checker[@]}" --source-scan

echo "[2/6] Checking the L1 import DAG, Spec evidence, source roles, pins and citations..."
"${checker[@]}" "${pin[@]}"
if (( ${#pin[@]} == 0 )); then
  echo "SID_CHECK=SKIPPED (set UP_SPEC_TREE to validate oft-sid citations against pinned up-spec)"
fi

echo "[3/6] Running lake build (zero errors, zero warnings required)..."
BUILD_LOG="$(mktemp "${TMPDIR}/up-spec-lean4-build.XXXXXX.log")"
ELAB_EDGES="$(mktemp "${TMPDIR}/up-spec-lean4-elab-edges.XXXXXX.tsv")"
trap 'rm -f "$BUILD_LOG" "$ELAB_EDGES"' EXIT

# Keep the exit status (pipefail) and reject diagnostics even on a successful invocation.
run_clean() {
  "$@" 2>&1 | tee "$BUILD_LOG"
  if grep -Eq '(^|[[:space:]])(warning|error):' "$BUILD_LOG"; then
    echo "FAIL: compiler diagnostics from $*" >&2
    exit 1
  fi
}

run_clean lake build UPProtocol

echo "[4/6] Running independent full kernel replay (lake env leanchecker --fresh UPProtocol)..."
run_clean lake env leanchecker --fresh UPProtocol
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
# Compare the source lexer's positions with Lean's parsed strings and evidence terms.
SPEC_SITES="$(python3 -B - <<'PY3'
import sys
from pathlib import Path

sys.path.insert(0, "scripts")
import check_layering as check


def position(lexed, off):
    col = off - lexed.src.rfind("\n", 0, off) - 1
    return f"⟨{lexed.line_of(off)}, {col}⟩"


print("  let evidence : List (Name × Name × Position) := [")
interpolations = []
for path in sorted(Path("UPProtocol/Spec").rglob("*.lean")):
    module = check.path_to_module(path.as_posix())
    if not check.MOD_NAME_RE.fullmatch(module):
        raise SystemExit(f"Invalid module name: {module}")
    lexed = check.lex_lean(path.read_text(encoding="utf-8"))
    sites, errors = check.evidence_sites(path.as_posix(), lexed.code_text())
    if errors or lexed.errors:
        raise SystemExit(f"Invalid evidence in {path}: {errors or lexed.errors}")
    for off, name in sorted(sites.items()):
        print(f"    (`{module}, `{name}, {position(lexed, off)}),")
    for off in lexed.interpolations:
        interpolations.append(f"    (`{module}, {position(lexed, off)}),")
print("  ]")
print("  let interpolations : List (Name × Position) := [")
print("\n".join(interpolations))
print("  ]")
PY3
)"
{
cat <<'LEAN'
import Lean
import UPProtocol

open Lean

-- Replay only the parser entries from this module's actual transitive imports.
-- The audit imports Lean itself, whose extra syntax would change ordinary identifiers.
def moduleParser (env : Environment) (m : Name) : IO Environment := do
  let some idx := env.getModuleIdx? m | throw <| IO.userError s!"Unknown module {m}"
  let ext := Parser.parserExtension.ext
  let mut needed : NameSet := {}
  let mut entries := #[]
  -- Module data is in dependency order. Walk it backwards to find the closure,
  -- then load its syntax in dependency order, excluding the file being checked.
  for i in [:idx.toNat + 1] do
    let j := idx.toNat - i
    if i != 0 && !needed.contains env.header.moduleNames[j]! then continue
    for imp in env.header.moduleData[j]!.imports do
      needed := needed.insert imp.module
    if i != 0 then
      let parsers := ext.getModuleEntries env j
      unless parsers.isEmpty do entries := entries.push parsers
  let state ← (ext.addImportedFn entries.reverse).run { env, opts := {} }
  return ext.setState env state

-- Follow a fixed success path in both trees. A tactic position never chooses an arm.
-- The submit pair is a destructuring let in syntax and a one-arm matcher in the kernel.
inductive SuccessStep where
  | guardElse
  | dep (takeThen : Bool)
  | arm (index : Nat) (discriminants : List Name)
  | submitPair

open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Transport

def successPath (name : Name) : List SuccessStep :=
  let guards := fun n => List.replicate n SuccessStep.guardElse
  match name with
  | `grantTransmit => guards 9 ++
      [.arm 1 [``ZeroCopy.grant], .arm 0 [``ZeroCopy.lookup], .guardElse]
  | `writeTransmit =>
      guards 3 ++ [.dep true] ++ guards 2 ++ [.dep true] ++ guards 6 ++ [.arm 1 [`edited]]
  | `publishTransmit =>
      guards 3 ++ [.arm 0 [``TransmitState.metadata, ``TransmitState.frame]] ++
        guards 3 ++ [.submitPair]
  | `returnUnsent => [.arm 1 [``wipeUnsent], .arm 1 [``ZeroCopy.giveBack]]
  | `openBoundSender =>
      [.arm 1 [``checkRole], .dep false, .dep false, .dep false,
       .arm 1 [``UPProtocol.Wires.E2E.deriveID], .guardElse, .arm 0 [`start, `entropy],
       .arm 1 [``UPProtocol.Wires.E2E.newSender], .dep true]
  | _ => [] -- Both E03 records are direct results.

partial def parsedResult (t : Syntax) (path : List SuccessStep) : Syntax := Id.run do
  if t.isOfKind ``Parser.Term.let then return parsedResult t[4] path
  match path with
  | [] => return t
  | step :: rest =>
    match step with
    | .guardElse =>
      unless t.isOfKind `termIfThenElse do return .missing
      return parsedResult t[5] rest
    | .dep takeThen =>
      unless t.isOfKind `termDepIfThenElse do return .missing
      return parsedResult t[if takeThen then 5 else 7] rest
    | .arm i _ =>
      unless t.isOfKind ``Parser.Term.match && t[5][0].getNumArgs == 2 do return .missing
      return parsedResult t[5][0][i][3] rest
    | .submitPair => return parsedResult t rest

open Lean.Meta

-- Locate a field by structure metadata, including private constructors. Instantiate
-- its dependent domain with the actual preceding constructor arguments.
def fieldArg (record : Expr) (structureName field : Name) : MetaM Expr := do
  let env ← getEnv
  let ctor := getStructureCtor env structureName
  let fields := getStructureFields env structureName
  let some idx := fields.idxOf? field | throwError "Missing {structureName}.{field}"
  let args := record.getAppArgs
  unless record.isAppOfArity ctor.name (ctor.numParams + fields.size) do
    throwError "Expected direct {ctor.name} for field {field}"
  let i := ctor.numParams + idx
  let ty ← inferType (mkAppN record.getAppFn args[:i])
  unless ty.isForall && (← isDefEq ty.bindingDomain! (← inferType args[i]!)) do
    throwError "Wrong instantiated field type for {structureName}.{field}"
  return args[i]!

-- State the proof obligations independently of the audited structure declarations.
open UPProtocol.Profile.Transport UPProtocol.Profile.Transport.Routes

def codecGoal (decode : MetadataDecoder) (phase : TransmitPhase)
    (metadata : Option Metadata.Decoded) (n : Nat) (region : Bytes) : Prop :=
  phase = .initialized →
    ∃ dec, metadata = some dec ∧ decode (region.take n) = some dec

def tokenGoal : Prop := tokenBytesValid e03Decoded [0, 0x61, 0x62, 0x63] (some (1, 3)) = true
def coreGoal : Prop := setup e03Route e03Cap = none
def profileGoal (p : ProfileHandle) : Prop :=
  (p.serializedE2E = true → p.declared.wire = .serialized) ∧
  (normalizePayload p.direction p.declared p.outerMin p.inputSpec p.role).toOption =
    some p.payload ∧
  failedSpecMinimum p.direction p.payload.route p.core.capability p.payload.spec p.bindingMin =
    none ∧
  p.payload.route =
    effectiveRouteForSpec p.direction p.declared p.payload.spec p.payload.senderMin ∧
  Metadata.routeMinimum p.payload.route .sendOnly p.payload.senderMin = p.payload.spec.sendMin

def routeGoal (r : SendingRole) : Prop := UPProtocol.Wires.E2E.validRouteKey r.key = true
def tupleGoal (r : SendingRole) : Prop := coherent r.key r.sender = true
def takeGoal (region : Bytes) (n : Nat) (metaBytes : Bytes) : Prop := region.take n = metaBytes
def phaseGoal (phase : TransmitPhase) : Prop := phase ≠ .initialized

def checkGoal (proof goal : Expr) : MetaM Unit := do
  let some expected ← unfoldDefinition? goal | throwError "Unknown goal {goal}"
  let actual ← inferType proof
  unless ← withReducible (isDefEq actual expected) do
    throwError "Wrong evidence goal: expected {expected}, got {actual}"

def localVar (n : Name) : MetaM Expr := do
  return (← getLocalDeclFromUserName n).toExpr

-- The compiler lifts field proofs into auxiliary theorems. Inspect the one actually
-- applied in the field, without relying on the numbering of generated declarations.
def appliedProof (p : Expr) : MetaM Expr := do
  let some n := p.getAppFn.constName? | throwError "Expected an applied proof"
  let .thmInfo thm ← getConstInfo n | throwError "Expected a theorem at {n}"
  return (mkAppN thm.value p.getAppArgs).headBeta

def checkState (name : Name) (st : Expr) : MetaM Unit := do
  let field := fieldArg st ``TransmitState
  let phase ← field `phase
  let region ← field `region
  let len ← field `metaLen
  let proof ← field `codecVerified
  let decode ← localVar `decode
  unless st.getAppArgs[0]! == (← localVar `ph) && st.getAppArgs[1]! == decode do
    throwError "Wrong state indices"
  checkGoal proof (mkApp5 (mkConst ``codecGoal) decode phase (← field `metadata) len region)
  match name with
  | `grantTransmit =>
    unless phase.isConstOf ``TransmitPhase.granted && (← field `pool) == (← localVar `next) do
      throwError "Expected the actual grant"
  | `returnUnsent =>
    let clean ← localVar `clean
    let pool ← field `pool
    let some retain := pool.getAppFn.constName? | throwError "Expected retained pool"
    unless phase.isConstOf ``TransmitPhase.returnedWiped &&
        privateToUserName retain == `UPProtocol.Profile.Transport.Iceoryx2.MappedPool.retain &&
        pool.appArg! == (← localVar `q) && pool.appFn!.appArg! == (← mkProjection clean `pool) do
      throwError "Expected successful return of the wiped pool"
    for f in getStructureFields (← getEnv) ``TransmitState do
      if [`pool, `phase, `codecVerified].contains f then continue
      unless (← field f) == (← mkProjection clean f) do throwError "Expected clean.{f}"
  | `writeTransmit =>
    unless phase.isConstOf ``TransmitPhase.initialized && region == (← localVar `fullRegion) do
      throwError "Expected initialization of the written region"
    -- The second tactic supplies the equality used in the right conjunct.
    lambdaTelescope (← appliedProof proof) fun _ body => do
      unless body.isAppOf ``Exists.intro && body.appArg!.isAppOf ``And.intro do
        throwError "Expected a decoder witness"
      let .letE `hTake _ value use _ := body.appArg!.appArg!
        | throwError "Missing hTake in decoder evidence"
      unless use.hasLooseBVar 0 do throwError "Unused hTake"
      checkGoal value (mkApp3 (mkConst ``takeGoal) region len (← localVar `metaBytes))
  | `publishTransmit =>
    let h ← getLocalDeclFromUserName `hNotInit
    let some val := h.value? true | throwError "Missing phase proof"
    checkGoal val (mkApp (mkConst ``phaseGoal) phase)
    let body ← appliedProof proof
    unless phase == (← localVar `nextPhase) && body.isLambda &&
        body.bindingBody!.isAppOf ``absurd && body.bindingBody!.appArg! == h.toExpr do
      throwError "Expected hNotInit in the submitted state"
  | _ => throwError "Unexpected state evidence for {name}"

def checkResult (name : Name) (b : Expr) : MetaM Unit := do
  match name with
  | `e03PrefixedWitness =>
    let token ← fieldArg b ``MetadataEncodingWitness `tokenOk
    unless (← inferType b) == mkApp2 (mkConst ``MetadataEncodingWitness)
        (mkConst ``e03Route) (mkConst ``e03PrefixedDecoder) do
      throwError "Wrong witness indices"
    checkGoal token (mkConst ``tokenGoal)
  | `e03SendHandle =>
    let core ← fieldArg b ``ProfileHandle `core
    checkGoal (← fieldArg core ``Handle `admitted) (mkConst ``coreGoal)
    checkGoal (← fieldArg b ``ProfileHandle `admitted) (mkApp (mkConst ``profileGoal) b)
  | _ =>
    let ctor := if [`returnUnsent, `writeTransmit].contains name then
        ``Option.some else ``Except.ok
    unless b.isAppOf ctor do throwError "Expected {ctor} on success path of {name}"
    let result := b.appArg!
    if name == `openBoundSender then
      let field := fieldArg result ``BoundSender
      let role ← localVar `role
      unless (← field `role) == role && (← field `sender) == (← localVar `snd) do
        throwError "Wrong sender"
      checkGoal (← field `routeValid) (mkApp (mkConst ``routeGoal) role)
      checkGoal (← field `tupleCoherent) (mkApp (mkConst ``tupleGoal) role)
    else if name == `publishTransmit then
      checkState name (← fieldArg result ``SubmitOutcome `state)
    else checkState name result

-- Never search arbitrary subexpressions. Open only lambda and let bodies, follow
-- the specified guard or matcher result, and reject extra arms and dependent motives.
partial def checkPath (name : Name) (e : Expr) (path : List SuccessStep) : MetaM Unit := do
  lambdaLetTelescope e fun _ b => do
    let b := b.consumeMData
    let step :: rest := path | return ← checkResult name b
    match step with
    | .guardElse | .dep _ =>
      let (cond, i) := match step with
        | .dep yes => (``dite, if yes then 3 else 4)
        | _ => (``ite, 4)
      unless b.isAppOfArity cond 5 do throwError "Wrong guard on path of {name}"
      let args := b.getAppArgs
      let fail := if [`returnUnsent, `writeTransmit].contains name then
          ``Option.none else ``Except.error
      lambdaTelescope args[7-i]! fun _ other => do
        unless other.isAppOf fail do throwError "Unexpected alternative in {name}"
      checkPath name args[i]! rest
    | .arm .. | .submitPair =>
      let (idx, heads, count) := match step with
        | .arm i heads => (i, heads, 2)
        | _ => (0, [``ZeroCopy.submit], 1)
      let some app ← matchMatcherApp? b | throwError "Missing match on path of {name}"
      unless app.alts.size == count && app.discrs.size == heads.length &&
          app.remaining.isEmpty do throwError "Unexpected matcher in {name}"
      lambdaTelescope app.motive fun xs out => do
        if xs.any (fun x => out.containsFVar x.fvarId!) then
          throwError "Dependent result on path of {name}"
      for disc in app.discrs, head in heads do
        if head.isAtomic then
          unless disc == (← localVar head) do throwError "Expected {head} in {name}"
        else unless disc.isAppOf head do throwError "Expected {head} in {name}"
      checkPath name app.alts[idx]! rest

def checkEvidence (decl : Name) : MetaM Unit := do
  let .defnInfo info ← getConstInfo decl | throwError "Missing evidence definition {decl}"
  let name := Name.mkSimple decl.getString!
  checkPath name info.value (successPath name)


def recordField (record : Syntax) (name : Name) : Syntax := Id.run do
  unless record.isOfKind ``Parser.Term.structInst do return .missing
  for field in record[2][0].getSepArgs do
    if let `(Parser.Term.structInstField| $lhs:structInstLVal := $rhs) := field then
      if lhs.raw[0].getId == name && lhs.raw[1].getNumArgs == 0 then return rhs
  return .missing

def evidenceAt (name : Name) (result : Syntax) (pos : String.Pos.Raw) : Bool := Id.run do
  let direct := fun (t : Syntax) => t.isOfKind ``Parser.Term.byTactic && t.getPos? == some pos
  let ctorArg := fun (t : Syntax) (i : Nat) =>
    t.isOfKind ``Parser.Term.anonymousCtor && direct t[1][2*i]
  match name with
  | `e03PrefixedWitness => return direct (recordField result `tokenOk)
  | `e03SendHandle =>
    return ctorArg (recordField result `core) 2 || direct (recordField result `admitted)
  | `openBoundSender =>
    let `(.ok $sender) := result | return false
    return ctorArg sender 5 || ctorArg sender 6
  | `publishTransmit =>
    -- hNotInit supplies state.codecVerified in the immediately following .ok.
    unless result.isOfKind ``Parser.Term.have do return false
    let `(.ok $out) := result[4] | return false
    let proof := recordField (recordField out `state) `codecVerified
    let `(fun hc => absurd hc hNotInit) := proof | return false
    let binding := result[2][0]
    return binding[0][0].getId == `hNotInit && direct binding[4]
  | `grantTransmit | `writeTransmit | `returnUnsent =>
    let record ← if name == `grantTransmit then do
        let `(.ok $r) := result | return false
        pure r
      else do
        let `(some $r) := result | return false
        pure r
    let `(fun $_ => $body) := recordField record `codecVerified | return false
    if direct body then return true
    -- writeTransmit also proves hTake inside that same codecVerified proof.
    unless name == `writeTransmit && body.raw.isOfKind ``Parser.Term.byTactic do return false
    for node in body.raw.topDown (firstChoiceOnly := true) do
      if node.isOfKind ``Parser.Term.letIdDecl && node[0][0].getId == `hTake then
        return direct node[4]
    return false
  | _ => return false

LEAN
cat <<LEAN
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
  -- Check every Spec tactic position, including terms nested inside interpolated strings.
${SPEC_SITES}
  let mut audited : NameSet := {}
  let mut checked := 0
  let mut parsedStrings := 0
  for m in imported do
    if Name.isPrefixOf \`UPProtocol.Spec m then
      let file := m.toString.replace "." "/" ++ ".lean"
      let text ← IO.FS.readFile file
      let stx ← Parser.testParseModule (← moduleParser env m) file text
      let fm := FileMap.ofString text
      for node in stx.topDown (firstChoiceOnly := true) do
        if node.isOfKind interpolatedStrKind then
          let some offset := node.getPos? | throwError "Unlocated interpolation in {m}"
          let pos := fm.toPosition offset
          unless interpolations.contains (m, pos) do
            throwError "Unscanned interpolation in {m} at {pos}"
          parsedStrings := parsedStrings + 1
        if node.getAtomVal == "by" then
          let some offset := node.getPos? | throwError "Unlocated Spec tactic in {m}"
          let pos := fm.toPosition offset
          let some (_, decl, _) := evidence.find? (fun (p, _, atPos) => p == m && atPos == pos)
            | throwError "Unapproved Spec tactic in {m} at {pos}"
          let some idx := env.getModuleIdxFor? decl | throwError "Missing {decl}"
          let some dr ← findDeclarationRanges? decl | throwError "Missing range for {decl}"
          unless modNames[idx.toNat]? == some m && !pos.lt dr.range.pos &&
              pos.lt dr.range.endPos do
            throwError "Spec tactic outside {decl} in {m} at {pos}"
          let short := Name.mkSimple decl.getString!
          let mut found := false
          for d in stx.topDown (firstChoiceOnly := true) do
            if d.isOfKind \`\`Parser.Command.definition && d[1][0].getId == short &&
                d[3].isOfKind \`\`Parser.Command.declValSimple then
              let result := parsedResult d[3][1] (successPath short)
              if evidenceAt short result offset then
                found := true
                break
          unless found do
            throwError "Spec tactic outside returned evidence of {decl} at {pos}"
          unless audited.contains decl do
            MetaM.run' (checkEvidence decl)
            audited := audited.insert decl
          checked := checked + 1
  unless parsedStrings == interpolations.length do
    throwError "Spec interpolation mismatch ({parsedStrings} vs {interpolations.length})"
  unless checked == evidence.length do
    throwError "Spec evidence mismatch: parsed {checked}, expected {evidence.length}"
  IO.println s!"SPEC_EVIDENCE_SITES={checked}"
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
} | run_clean lake env lean --stdin

"${checker[@]}" "${pin[@]}" --compare-elab-edges "$ELAB_EDGES"
echo "ELAB_IMPORT_PARITY=PASS"

echo "[6/6] PASS: clean build (0 warnings, 0 errors), independent leanchecker kernel replay,"
echo "      <= 100 cols, 0 Spec noncomputable, 0 lexical/header errors, strict vertical layering &"
echo "      role DAG (0 import/role/citation/pin violations, exact elaborated import parity"
echo "      including external imports), exact UPProtocol module"
echo "      coverage, 0 opaque/local axioms, and 0 disallowed axioms in every declaration."
