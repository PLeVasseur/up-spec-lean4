#!/usr/bin/env python3
"""Wave 0A CI gate for the UPProtocolCI companion library (stdlib only), revision 3.2.

Revision 3.2 (CI-META-V3.2) closes the CI-META-V3.1 Council R2 catches (Astra-A, Astra-C, Neon):

  * S4-F1 `open .. in` prefixes accept only namespace, `( .. )`, hiding and renaming clauses, so
          no command can hide between `open` and `in`.
  * S4-F2 Scanners see char literals blanked whole (`'a'` -> 3 spaces) and no longer treat a
          preceding `'`, `!` or `?` as part of a name (`'a'instance`, `[x][0]!instance`, `'a'#exit`).
  * S4-F3 Indented Spec lines fail on modifiers before any command keyword (`private meta def`).
  * SIMP  The `@[simp] theorem/lemma` exception applies in UPProtocol/Thm/ only.
  * PQ-1  Named unused error binders (`| .error err =>`, `if let .error err`, `matches .error err`),
          `(_)` binders, `|> Option.isNone`, ascribed `(.. : Option _)`, `| _ =>` after an `.ok`
          arm, `match ...toOption with`, `none == ...toOption` and `public def` are discards too;
          `∃ e, .. = .error e` is one only if `e` is not used again (re-recorded at 4c071f3: 217).
  * NB    `builtin_dsimproc_decl` / `declare_command_config_elab` are commands; `--check-all
          --allow-wave0a-meta` pins its diff gate exactly as `--check-diff` does.

Revision 3.1 (CI-META-V3.1) closes the CI-META-V3 Council R1 catches (seats Astra-A, Astra-C, Fable):

  * F-1  Changed Spec code lines (comments, strings and docstrings blanked) fail on a Lean command
         keyword at ANY token position, not only token 1: after the line's own leading part
         (attributes, modifiers, `set_option .. in` / `open .. in`, the command keyword) every
         further command keyword, `@[` or `#cmd` is a `mid-line command`. A keyword directly
         after `|` (constructor/alternative names such as `| initialize`) and dotted names
         (`.end`) are not commands. Added line-leading keywords: `public`, `meta`, `end`,
         `local`/`scoped` (also alone), simproc/dsimproc(_decl), grind_pattern, unif_hint,
         register_simp_attr, register_option, declare_simp_like_tactic, declare_config_elab,
         init_quot, gen_injective_theorems% and other core registration commands.
  * F-2  In Thm/, Examples/ and every other non-Spec UPProtocol file, every command that holds a
         changed line is scanned whole (multi-line headers, attribute lists and merged prefix
         lines included) and fails on ANY `instance`, `deriving`, `attribute`, `@[...]`,
         syntax/notation/macro/elab extension, `initialize`, simproc/hint/option registration,
         `run_cmd`/`#eval`, `export` or (un)seal token, whatever the class or qualification. There is
         no class list and no report-only path. One recorded exception: exactly `@[simp]` on a
         theorem/lemma (a kernel-checked simp lemma cannot change what a #guard evaluates).
         Lines whose code view changed because a comment/string delimiter changed are scanned
         as changed lines (F-1 and F-2).
  * PQ-1 --proof-quality discard sites also cover nested parentheses, `|>` pipes,
         `Option.isNone/isSome` and `Except.toOption` prefix forms, `.isErr`, `Except.isOk`,
         `matches .ok _`, `if let .error _`, term-level `| .error _ =>` arms, `∃ e, .. = .error e`
         and `#guard_msgs in #guard`. Strict mode is a regression tripwire against the recorded
         baseline (re-recorded at 4c071f3: 212 sites), not a proof that no discard exists.
  * W-5  Every option is validated against the selected mode before any mode is dispatched
         (OPTION_NOT_APPLICABLE). --check-all --base checks every diff-gate selection refusal
         (unknown/excluded/scope-pending/held ids, incomplete bundles, unrecorded errata and
         authorizations, meta with repairs) and the diff gate's script pin before any build step.
  * W-3  A pinned --check-all whose selected repair carries its exact recorded check_layering.py
         edit runs that recorded after-blob. W-2: docs lines pair in order inside each hunk.
  * PQ-3 The self-test records the proof-quality run time as a diagnostic, not an assertion.

Revision 3 (CI-META-V3) closes Condition C-5 Round 2 seat-4-fable condition A-3 and Astra red-team
RT-02/RT-17 on top of wave0b-integrated:

  * N-1  An indented command keyword on a changed Spec line fails, for every Lean command form
         (open, set_option, deriving instance, macro_rules, elab_rules, notation, infix*, prefix,
         postfix, syntax, elab, macro, instance, attribute, omit, include, (un)seal, add_decl_doc,
         irreducible_def, #<cmd>, and any `local ...` / `scoped ...` line).
  * N-2  Added lines anywhere under UPProtocol/** may not introduce a syntax extension
         (macro_rules, elab_rules, notation, infix*, prefix, postfix, declare_syntax_cat,
         binder_predicate; macro/syntax/elab stay check_layering forbidden). (v3 also had a class
         deny-list for Thm/Examples instances; revision 3.1 F-2 replaces it with a total ban.)
  * O-1  --check-all with --repair (or --require-defect-flip, --erratum, --authorize) and no --base
         fails closed instead of skipping the diff gate. --check-all --base without --repair or
         --allow-wave0a-meta fails before any build.
  * R-1  --baseline-ref is honoured by every mode: --check-all also runs the pinned
         check_layering.py; --self-test and --proof-quality refuse an unpinned script or data.
  * RT-17 Structure/inductive fields and constructors are attributed at projection level: an
         unchanged field of a changed structure is not a changed declaration (governed and held
         fields stay attributed whenever their parent changes).
  * RT-02 Wave 0C repairs live in ci_gate_data.json `wave0c_repairs` with exact edit sets, theorem
         and guard reasons, docs line-anchor permissions and, for W0C2-PRO-01 only, the two
         blob-pinned synchronized edits of scripts/check_layering.py and scripts/verify.sh. Every
         other script edit stays blocked. W0C-EXE-02 (0H2 / HOLD-POL-01) is refused unless
         `--authorize HOLD-POL-01` is passed. RTFIX-A/RTFIX-B are registered SCOPE_PENDING.
  * --proof-quality  fast (about 1.5 s) static proof-structure report (Neon blind-spot root cause F1): error-tag
         discard sites (.toOption.isNone/.isSome, .isOk = false, ...) on Except-returning Spec
         functions and a T1_CRITICAL..T4_WELL_PROVED tier per Spec def. Read-only by default;
         --require-no-error-discard fails on any discard site or tier regression not in the
         recorded baseline (or --base).

Revision 2 header follows.

Revision 2 closes the Condition C-5 Round 1 Council catches C5-01 to C5-06 (seats Astra-A,
Astra-B, Neon and Fable). The modes are:

  --check-diff BASE..HEAD   C-1 diff-scope gate for one Wave 0B repair commit (or one published
                            batch diff that bundles several repairs).
                            * Every --repair must be a recorded executable repair. HOLD_EXCLUDE
                              and unknown ids are refused before anything else is computed.
                            * --repair is required unless --allow-wave0a-meta is given (Wave 0A
                              self-update; it cannot be combined with --repair and may not touch
                              UPProtocol/**, scripts/verify.sh or scripts/check_layering.py).
                            * Gate data, the theorem baseline and check_layering.py are read
                              from the pinned --baseline-ref (default: BASE). The running script
                              must be byte-identical to that ref's scripts/ci_gate.py.
                            * Paths are listed with --no-renames, so a rename is a delete plus an
                              add and both paths are checked. Only UPProtocol/** Lean files,
                              UPProtocol.lean and the paired sections of
                              UPProtocolCI/BaselineDefects.lean may change in a repair commit.
                              Every other path (Held.lean, MutationGuards.lean, Witnesses.lean,
                              UPProtocolCI.lean, the gate script, its data, the theorem baseline,
                              verify.sh, check_layering.py, lakefile.toml, the toolchain files,
                              ...) is a violation.
                            * A changed governed, held or gate-pinned declaration fails unless a
                              recorded authorization names it. A changed Spec declaration outside
                              the union of the repairs' edit sets and recorded errata fails. Any
                              changed Spec code line outside a named declaration (anonymous or
                              local instance, notation, attribute command, set_option, variable,
                              import, namespace or section structure) fails, and so does an
                              indented command keyword on a changed Spec line. Leading attribute,
                              `set_option ... in` and `open ... in` lines belong to the
                              declaration they precede.
                            * Removed or rewritten baseline #guard texts and removed or changed
                              theorems must have a recorded reason in the selected repairs.
                            * Added code may not contain a check_layering forbidden construct or
                              #exit, and no UPProtocol module may import UPProtocolCI (any Lean
                              4.36 header form, including `public import`).
  --check-fingerprints      C-2 source-span SHA-256 of every governed and held declaration,
                            matched by (file, name). The span includes leading attribute and
                            `... in` prefix lines. A second declaration with the same name
                            anywhere under UPProtocol/ is a mismatch (no shadowing).
  --guard-census            C-4 per-file #guard census (every #guard token on the Lean code
                            view, indented or prefixed). --compare fails on ANY per-text
                            difference unless --allow-guard-change PATH=REASON names the file.
                            Held.lean also needs --allow-held-pin-change. #exit anywhere fails.
  --theorem-inventory       Name and statement/proof SHA-256 inventory of every UPProtocol theorem.
  --check-theorems          Compare the theorem inventory with scripts/theorem_inventory_baseline.json
                            (or, in --check-diff, BASE with HEAD). Removed, statement-changed and
                            proof-changed theorems need a recorded reason in a selected repair.
  --ci-layering             CI-tree rules: header imports (all Lean 4.36 forms) limited to Std,
                            UPProtocol and UPProtocolCI; no UPProtocol module imports
                            UPProtocolCI; CI file census equals the module closure of
                            UPProtocolCI.lean; no check_layering forbidden construct (sorry, unsafe,
                            implemented_by, axiom at any indentation, ...) and no #exit; no lexical
                            error; no line wider than 100 columns.
  --check-all               check_layering.py (default and --source-scan, unmodified),
                            --ci-layering, lake build --wfail UPProtocol UPProtocolCI, leanchecker
                            -v per declaration-bearing UPProtocolCI module, the axiom audit, the
                            guard census against the recorded baseline (or BASE), fingerprints,
                            theorems and, with --base/--repair, the diff gate.
  --self-test               Plants every Council catch in a throwaway git copy and checks each
                            fails or passes as it should.

UPProtocolCI/BaselineDefects.lean holds the pre-repair defect witnesses: each section is true at
7dc6a17 and is flipped or retired by exactly its paired repair commit. UPProtocolCI/Witnesses.lean
holds clean controls that must never change.

Build parallelism: Lake 5.0.0 rejects `-j`, so builds run with LEAN_NUM_THREADS=2 (override with
--threads). Run with `TMPDIR=/var/tmp python3 -B scripts/ci_gate.py ...`.
"""
from __future__ import annotations

import argparse
import bisect
import collections
import difflib
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import types
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent.parent
DATA_REL = "scripts/ci_gate_data.json"
THEOREM_BASELINE_REL = "scripts/theorem_inventory_baseline.json"
GATE_REL = "scripts/ci_gate.py"
LAYERING_REL = "scripts/check_layering.py"
HELD_PINS = "UPProtocolCI/Pins/Held.lean"
MUTATION_GUARDS = "UPProtocolCI/MutationGuards.lean"
WITNESSES = "UPProtocolCI/Witnesses.lean"
BASELINE_DEFECTS = "UPProtocolCI/BaselineDefects.lean"
PROTECTED_PATHS = (
    "UPProtocolCI.lean", HELD_PINS, MUTATION_GUARDS, WITNESSES, BASELINE_DEFECTS,
    GATE_REL, DATA_REL, THEOREM_BASELINE_REL, "scripts/verify.sh", LAYERING_REL,
    "lakefile.toml", "lean-toolchain", "lake-manifest.json",
)
# Paths a Wave 0A self-update (--allow-wave0a-meta) may change.
META_PATHS = ("UPProtocolCI.lean", GATE_REL, DATA_REL, THEOREM_BASELINE_REL, "lakefile.toml")
META_PREFIXES = ("UPProtocolCI/",)
NEVER_PATHS = ("scripts/verify.sh", LAYERING_REL)
# EXECUTE_W0C_SCOPED: a Wave 0C repair whose exact gate scope is recorded. It says nothing about
# content acceptance, which stays with the repair's own build evidence and four-seat review.
EXECUTABLE = {"EXECUTE_NOW_4OF4", "EXECUTE_WITH_ERRATA_CHECK", "EXECUTE_W0C_SCOPED"}
# Recognised but refused: no recorded scope yet (fail closed until a reviewed metadata commit).
SCOPE_PENDING = "SCOPE_PENDING"
# Recognised, refused unless `--authorize <requires_authorization>` names its recorded hold cluster.
HOLD_SEPARATE = "HOLD_SEPARATE"
# Sections of BaselineDefects.lean are `namespace <ns>.CIDefect<R2_XXX_NN>` ... `end` blocks.
DEFECT_SECTION = r"[A-Za-z0-9_.]*\.CIDefect(R2_[A-Z]+_\d+)"
CONT = ("", " ", "\t", ")", "]", "}", "⟩", "|")
CONT_WORDS = re.compile(r"^(where|termination_by|decreasing_by|deriving(?!\s+instance\b))\b")
MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|local|scoped)\s+)*"
DECL_RE = re.compile(
    rf"^{MODS}(class\s+inductive|def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|"
    r"axiom|example|notation|infixl|infixr|infix|prefix|postfix|macro_rules|macro|syntax|"
    r"elab_rules|elab)(?![\w'!?])\s*(.*)$", re.S)
NAMED = {"def", "abbrev", "theorem", "lemma", "structure", "inductive", "class", "class inductive",
         "opaque", "axiom", "instance"}
INDENTED_COMMAND = re.compile(
    rf"^\s+(?:@\[|{MODS}(?:def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|"
    r"axiom|example|attribute|notation|macro|syntax|elab|namespace|section|variable|universe|"
    r"export|mutual|initialize|builtin_initialize)(?![\w'!?]))")
# N-1 (Fable C-5 R2): every Lean command keyword, at any indentation, on a changed Spec line.
CMD_KEYWORDS = (
    r"open|set_option|deriving\s+instance|macro_rules|macro|elab_rules|elab|syntax|"
    r"declare_syntax_cat|binder_predicate|notation|infixl|infixr|infix|prefix|postfix|instance|"
    r"attribute|omit|include|unseal|seal|add_decl_doc|irreducible_def|export|variable|universe|"
    r"namespace|section|mutual|initialize|builtin_initialize|def|abbrev|theorem|lemma|structure|"
    r"inductive|class|opaque|axiom|example|run_cmd|run_meta|run_elab|#[A-Za-z_]\w*")
INDENTED_COMMAND_V3 = re.compile(
    rf"^\s+(?:@\[|(?:local|scoped)\s|{MODS}(?:{CMD_KEYWORDS})(?![\w'!?]))")
# CI-META-V3.1 F-1 (Fable seat 4, Council R1): Lean commands are not newline-separated, so a
# command keyword ends the preceding term wherever it appears on a line. Core commands and
# modifiers missing from CMD_KEYWORDS are added here (Lean 4.36 `public`/`meta`, `end`, simprocs,
# hints, options, ...). Used both line-leading (indented) and at any later token position.
CMD_KEYWORDS_V31 = (
    CMD_KEYWORDS + r"|end|public|meta|local|scoped|simproc|simproc_decl|dsimproc|dsimproc_decl|"
    r"builtin_simproc|builtin_simproc_decl|builtin_dsimproc|grind_pattern|unif_hint|"
    r"register_simp_attr|register_builtin_option|register_option|declare_simp_like_tactic|"
    r"declare_config_elab|init_quot|gen_injective_theorems%|syntax_cat|"
    r"register_tactic_tag|register_label_attr|register_parser_alias|add_decl_doc|"
    r"compile_inductive|reset_grind_attrs%|recommended_spelling|builtin_dsimproc_decl|"
    r"declare_command_config_elab")
# S4-F3 (Neon seat 4, Council R2): modifiers before any command keyword (`  private meta def`).
INDENTED_COMMAND_V31 = re.compile(rf"^\s+(?:@\[|{MODS}(?:{CMD_KEYWORDS_V31})(?![\w'!?]))")
# S4-F1 (Neon seat 4, Council R2): an `open .. in` prefix holds only namespaces, `(names)`,
# `hiding`/`renaming` clauses (`a → b,`), never a command keyword, `:=`, `@[` or `#cmd`.
_OPEN_NAME = rf"(?!(?:{CMD_KEYWORDS_V31}|in)(?![\w'!?]))[^\W\d][\w'.!?]*"
_OPEN_PIECE = rf"(?:{_OPEN_NAME}|\(\s*{_OPEN_NAME}(?:\s+{_OPEN_NAME})*\s*\)|->|→),?"
OPEN_IN = rf"open(?:\s+scoped)?(?:\s+{_OPEN_PIECE})+?\s+in(?![\w'!?])"
PREFIX_ONLY = re.compile(
    rf"^\s*(?:(?:@\[[^\]]*\]\s*)|(?:set_option\s+\S+\s+\S+\s+in\s*)|(?:{OPEN_IN}\s*))+$", re.S)
# A keyword token at any position: not part of a dotted or longer identifier (`.end`, `Foo.seal`,
# `endpoint` and `«instance»` do not match; the code view already blanks comments and strings).
MIDLINE_KEYWORD_RE = re.compile(
    rf"@\[|(?<![\w.#])#[A-Za-z_][\w']*|(?<![\w.])(?:{CMD_KEYWORDS_V31})(?![\w'!?])")
# The declaration's own leading part, which may legitimately hold several keywords: attributes,
# modifiers, `set_option .. in` / `open .. in` prefixes and the command keyword itself.
LEADING_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|partial|unsafe|nonrec|local|"
    r"scoped|public|meta)\s+|set_option\s+\S+\s+\S+\s+in(?![\w'!?])\s*|"
    rf"{OPEN_IN}\s*)*"
    r"(?:class\s+inductive|deriving\s+instance|noncomputable\s+section|"
    r"def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|axiom|example|namespace|"
    r"section|end|mutual|variable|universe|open|export|attribute|set_option|notation|infixl|infixr|"
    r"infix|prefix|postfix|macro_rules|macro|syntax|elab_rules|elab)?(?![\w'!?])")


BAR_BEFORE_RE = re.compile(r"(?:^|[\s(\[{,])\|\s*$")


def after_bar(text: str, pos: int, tok: str) -> bool:
    """True for a word directly after a standalone `|` token (not `||`, `<|`, `|>`): a constructor
    or match-alternative name such as `| initialize`, `| seal` or `| opaque` (all in the corpus).
    After `|` Lean parses a pattern or constructor name, never a command, so it is not a hit."""
    return tok[0].isalpha() and bool(BAR_BEFORE_RE.search(text, max(0, pos - 80), pos))


def spec_midline_commands(line: str, bar: str | None = None) -> list[str]:
    """F-1: command keywords after the declaration's own leading part on one Spec code line;
    every keyword, `@[` or `#cmd` after it is a hit unless it is a name after a standalone `|`.
    `line` is the scan view; `bar` (same width) is the code view, in which a blanked char literal
    still separates `|` from the keyword. The leading part exists only on a column-0 line."""
    lead = LEADING_DECL_RE.match(line) if line[:1] not in (" ", "\t") else None
    start = lead.end() if lead else 0
    return [m.group(0) for m in MIDLINE_KEYWORD_RE.finditer(line, start)
            if not after_bar(bar or line, m.start(), m.group(0))]


# CI-META-V3.1 F-2 (Fable seat 4, Astra seats 1 and 3): in Thm/, Examples/ and every other non-Spec
# UPProtocol file, an added line may not hold ANY instance-creating, attribute or
# syntax/elaboration-extending token, whatever the class, header length, qualification
# (`_root_.BEq`), prefix (`set_option .. in`, `local`, `scoped`) or line layout. No class
# deny-list: `instance`, `deriving`, `attribute`, `@[` and every extension command fail closed.
NONSPEC_FORBIDDEN_RE = re.compile(
    r"@\[|(?<![\w.])(?:instance|deriving|attribute|macro_rules|macro|syntax|elab_rules|elab|"
    r"notation|infixl|infixr|infix|prefix|postfix|declare_syntax_cat|syntax_cat|binder_predicate|"
    r"initialize|builtin_initialize|simproc|simproc_decl|dsimproc|dsimproc_decl|builtin_simproc|"
    r"builtin_simproc_decl|builtin_dsimproc|register_simp_attr|declare_simp_like_tactic|"
    r"grind_pattern|unif_hint|register_option|register_builtin_option|declare_config_elab|"
    r"init_quot|run_cmd|run_meta|run_elab|unseal|seal|irreducible_def|add_decl_doc|export|"
    r"gen_injective_theorems%|register_tactic_tag|register_label_attr|register_parser_alias|"
    r"compile_inductive|builtin_dsimproc_decl|declare_command_config_elab)(?![\w'!?])"
    r"|(?<![\w.#])#eval(?![\w'!?])")
# The one recorded exception: exactly `@[simp]` on a theorem/lemma. A simp lemma is itself a
# kernel-checked theorem, so tagging it changes which proofs `simp` finds, never what a `#guard`
# evaluates or what any statement means (RTFIX-B adds `@[simp] theorem nonBlank_empty`).
# `@[simp]` on anything else, any other attribute and `attribute [simp]` still fail.
SIMP_THEOREM_RE = re.compile(
    r"@\[\s*simp\s*\](?=\s*(?:(?:private|protected)\s+)*(?:theorem|lemma)(?![\w'!?]))")


def nonspec_forbidden(body: str, bar: str | None = None, simp_ok: bool = True
                      ) -> list[tuple[int, str]]:
    """(offset, token) of every F-2 token in a non-Spec code segment, minus `@[simp]` theorems
    (only where `simp_ok`: UPProtocol/Thm/) and names after a standalone `|` (constructor or
    alternative names, never commands; decided on the code view `bar`, as above)."""
    allowed = {m.start() for m in SIMP_THEOREM_RE.finditer(body)} if simp_ok else set()
    return [(m.start(), m.group(0)) for m in NONSPEC_FORBIDDEN_RE.finditer(body)
            if m.start() not in allowed and not after_bar(bar or body, m.start(), m.group(0))]
# N-2 (Fable C-5 R2 pattern 1): syntax extensions anywhere in an added UPProtocol/** code line.
SYNTAX_EXT_RE = re.compile(
    r"(?<![\w.])(macro_rules|elab_rules|notation|infixl|infixr|infix|prefix|postfix|"
    r"declare_syntax_cat|binder_predicate)(?![\w'!?])")
ANCHOR_RE = re.compile(r"#L\d+(?:-L?\d+)?")
GUARD_RE = re.compile(r"(?<![\w.#])#guard(?![\w'!?])")
EXIT_RE = re.compile(r"(?<![\w.#])#exit(?![\w'!?])")
THEOREM_KINDS = {"theorem", "lemma"}


# ----------------------------------------------------------------------------- pinned inputs
def git(root: Path, *args: str, check: bool = True) -> str:
    r = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)
    if check and r.returncode:
        raise SystemExit(f"git {' '.join(args)} failed: {r.stderr.strip()}")
    return r.stdout


def show_bytes(root: Path, rev: str, path: str) -> bytes | None:
    r = subprocess.run(["git", "-C", str(root), "show", f"{rev}:{path}"], capture_output=True)
    return r.stdout if r.returncode == 0 else None


def show(root: Path, rev: str, path: str) -> str | None:
    b = show_bytes(root, rev, path)
    return b.decode("utf-8") if b is not None else None


class Pinned:
    """Gate data, theorem baseline and check_layering module from one source: a git ref or the
    working tree next to this script."""

    def __init__(self, root: Path, ref: str | None):
        self.root, self.ref = root, ref
        if ref:
            data = show(root, ref, DATA_REL)
            if data is None:
                raise SystemExit(f"PINNED_INPUT_MISSING {ref}:{DATA_REL}")
            self.data = json.loads(data)
            tb = show(root, ref, THEOREM_BASELINE_REL)
            self.theorem_baseline = json.loads(tb) if tb else None
            cl_src = show(root, ref, LAYERING_REL)
            self.source = f"git:{ref}"
        else:
            self.data = json.loads((SCRIPT.parent / "ci_gate_data.json").read_text(encoding="utf-8"))
            p = SCRIPT.parent / "theorem_inventory_baseline.json"
            self.theorem_baseline = json.loads(p.read_text(encoding="utf-8")) if p.is_file() else None
            lp = root / LAYERING_REL
            cl_src = lp.read_text(encoding="utf-8") if lp.is_file() else None
            self.source = "worktree"
        if cl_src is None:
            raise SystemExit(f"PINNED_INPUT_MISSING {LAYERING_REL}")
        mod = types.ModuleType("ci_gate_check_layering")
        mod.__file__ = str(root / LAYERING_REL)
        sys.modules[mod.__name__] = mod
        exec(compile(cl_src, LAYERING_REL, "exec"), mod.__dict__)
        self.cl = mod

    def script_pinned(self) -> tuple[bool, str]:
        """True when this running script is byte-identical to the ref's gate script."""
        if not self.ref:
            return True, "worktree"
        blob = show_bytes(self.root, self.ref, GATE_REL)
        own = SCRIPT.read_bytes()
        if blob is None:
            return False, f"{self.ref}:{GATE_REL} missing"
        a, b = hashlib.sha256(own).hexdigest(), hashlib.sha256(blob).hexdigest()
        return a == b, f"running={a[:12]} pinned={b[:12]}"


# ----------------------------------------------------------------------------- Lean source model
_CODE_CACHE: dict[str, str] = {}


def code_view(text: str, cl) -> str:
    key = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if key not in _CODE_CACHE:
        _CODE_CACHE[key] = cl.lex_lean(text).code_text()
    return _CODE_CACHE[key]


def scan_view(text: str, cl) -> str:
    """S4-F2 (Neon seat 4, Council R2): the code view with each char literal blanked whole
    (`'a'` -> 3 spaces; the lexer keeps both quotes). It replays check_layering's own quote rule
    (identifier prime, `xs[i]'h`, char literal) over the quotes left in the code view. Used only
    by the forbidden-token scanners; the code view itself (and every hash over it) is unchanged."""
    key = "scan\x1f" + hashlib.sha256(text.encode("utf-8")).hexdigest()
    if key not in _CODE_CACHE:
        code = list(code_view(text, cl))
        k = 0
        while (k := text.find("'", k)) >= 0:
            if code[k] != "'" or (k and (cl._is_ident_char(text[k - 1]) or text[k - 1] == "]")):
                k += 1
                continue
            m = cl.CHAR_LIT_RE.match(text, k)
            if m:
                code[k:m.end()] = " " * (m.end() - k)
            k = m.end() if m else k + 1
        _CODE_CACHE[key] = "".join(code)
    return _CODE_CACHE[key]


def raw_commands(code_lines: list[str]) -> list[tuple[int, int, int]]:
    """Column-0 command segments: (start, trimmed_end, full_end), 0-based, end exclusive."""
    starts = [i for i, line in enumerate(code_lines)
              if line[:1] not in CONT and not CONT_WORDS.match(line)]
    out = []
    for k, s in enumerate(starts):
        full = starts[k + 1] if k + 1 < len(starts) else len(code_lines)
        e = full
        while e > s + 1 and not code_lines[e - 1].strip():
            e -= 1
        out.append((s, e, full))
    return out


def commands(text: str, cl) -> list[dict]:
    """Commands with modifier-only prefix commands (`@[...]`, `set_option ... in`,
    `open ... in`) merged into the command they precede."""
    raw = text.split("\n")
    code = code_view(text, cl).split("\n")
    out: list[dict] = []
    pending: tuple[int, int] | None = None
    for s, e, full in raw_commands(code):
        body = "\n".join(code[s:e])
        if PREFIX_ONLY.match(body):
            pending = (pending[0], full) if pending else (s, full)
            continue
        start = pending[0] if pending else s
        prefix_code = "\n".join(code[start:s]) if pending else ""
        pending = None
        out.append(dict(start=start, head=s, end=e, full=full, code=code[s:e], raw=raw[start:e],
                        prefix=prefix_code))
    if pending:
        s, full = pending
        out.append(dict(start=s, head=s, end=full, full=full, code=code[s:full], raw=raw[s:full],
                        prefix=""))
    return out


def _norm(s: str) -> str:
    return " ".join(s.split())


def declarations(text: str, cl) -> tuple[list[dict], list[dict]]:
    """Static declaration index plus the non-declaration commands.

    Each declaration has a fully qualified name (anonymous instances are named by their type,
    `instance[T]`; notations by their text), kind, 1-based span including leading prefix lines,
    the constructor/field names introduced inside the span and the SHA-256 of the raw span."""
    decls: list[dict] = []
    others: list[dict] = []
    stack: list[tuple[str, str]] = []
    for c in commands(text, cl):
        head = c["code"][0]
        joined = "\n".join(c["code"])
        m = re.match(r"^namespace\s+(\S+)", head)
        span = dict(start=c["start"] + 1, end=c["end"], full=c["full"])
        if m:
            stack.append(("ns", m.group(1)))
            others.append(dict(span, head=head.strip(), kind="namespace"))
            continue
        if re.match(r"^(?:noncomputable\s+)?section\b", head):
            stack.append(("sec", ""))
            others.append(dict(span, head=head.strip(), kind="section"))
            continue
        if re.match(r"^end\b", head):
            if stack:
                stack.pop()
            others.append(dict(span, head=head.strip(), kind="end"))
            continue
        body = re.sub(r"^\s*(?:@\[[^\]]*\]\s*)+", "", joined)
        m = DECL_RE.match(body)
        if not m:
            others.append(dict(span, head=head.strip(), kind="command"))
            continue
        kind = re.sub(r"\s+", " ", m.group(1))
        rest = m.group(2)
        ns = ".".join(n for k, n in stack if k == "ns")
        name = None
        if kind in NAMED:
            nm = re.match(r"([^\s:({\[⦃]+)", rest)
            cand = nm.group(1) if nm else None
            if kind == "instance" and (cand is None or cand in ("where", ":=") or
                                       rest.lstrip().startswith(("(", "[", "{", "⦃", ":"))):
                ty = re.split(r":=|\bwhere\b", rest, maxsplit=1)[0]
                name = f"instance[{_norm(ty)}]"
            else:
                name = cand
        elif kind == "example":
            name = None
        else:
            name = f"{kind}[{_norm(rest.split(chr(10))[0])[:80]}]"
        if name is None:
            others.append(dict(span, head=head.strip(), kind="example"))
            continue
        full = name[len("_root_."):] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
        subs = []
        sub_at: list[int] = []
        if kind in ("structure", "inductive", "class", "class inductive"):
            for k, line in enumerate(c["code"][1:], 1):
                mc = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_'?!]*)", line)
                mf = re.match(r"^\s{2}([a-zA-Z_][A-Za-z0-9_'?!]*)\s*(?::|:=)", line)
                if mc:
                    subs.append(f"{full}.{mc.group(1)}")
                    sub_at.append(k)
                elif mf:
                    subs.append(f"{full}.{mf.group(1)}")
                    sub_at.append(k)
        # RT-17: projection-level text of each field/constructor (its code lines up to the next
        # field/constructor or the end of the declaration), so an unchanged field of a changed
        # structure is not itself a changed declaration.
        sub_sha = {}
        for j, (n, k) in enumerate(zip(subs, sub_at)):
            stop = sub_at[j + 1] if j + 1 < len(sub_at) else len(c["code"])
            # A trailing `deriving` clause belongs to the whole declaration, not its last field.
            stop = next((q for q in range(k + 1, stop)
                         if re.match(r"^\s*deriving(?![\w'!?])", c["code"][q])), stop)
            text = "\n".join(x.rstrip() for x in c["code"][k:stop]).strip()
            sub_sha[n] = hashlib.sha256(_norm(text).encode("utf-8")).hexdigest()
        span_raw = "\n".join(x.rstrip() for x in c["raw"])
        d = dict(span, name=full, kind=kind, decl_line=c["head"] + 1, subs=subs, sub_sha=sub_sha,
                 local=bool(re.match(r"^\s*(?:private\s+|protected\s+)*(?:local|scoped)\b", body)),
                 sha256=hashlib.sha256(span_raw.encode("utf-8")).hexdigest())
        if kind in THEOREM_KINDS:
            stmt, proof = split_statement(c["prefix"], joined)
            d["statement_sha256"] = hashlib.sha256(stmt.encode("utf-8")).hexdigest()
            d["proof_sha256"] = hashlib.sha256(proof.encode("utf-8")).hexdigest()
        decls.append(d)
    return decls, others


OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
CLOSE = set(OPEN.values())


def split_statement(prefix: str, code: str) -> tuple[str, str]:
    """Statement = prefix lines plus the code up to the proof's depth-0 `:=` (or an equation `|`).

    Each depth-0 `let`/`have` in the statement owns one `:=`, so `theorem t : let a := x; p a :=`
    splits at the second `:=`. The equation-compiler `|` form is only recognised when no depth-0
    `match` precedes it."""
    depth = 0
    pending = 0
    seen_match = False
    i, n = 0, len(code)
    while i < n:
        ch = code[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and (ch.isalpha() or ch == "_") and (i == 0 or not (
                code[i - 1].isalnum() or code[i - 1] in "_'.!?")):
            j = i
            while j < n and (code[j].isalnum() or code[j] in "_'!?"):
                j += 1
            word = code[i:j]
            if word in ("let", "have"):
                pending += 1
            elif word == "match":
                seen_match = True
            i = j
            continue
        elif depth == 0 and code.startswith(":=", i):
            if pending:
                pending -= 1
                i += 2
                continue
            break
        elif depth == 0 and ch == "\n" and not seen_match and code[i + 1:].lstrip(" ").startswith("|"):
            break
        i += 1
    return _norm(prefix + "\n" + code[:i]), _norm(code[i:])


def guard_entries(text: str, cl) -> tuple[list[str], int]:
    """Per-guard text hashes (every #guard token on the code view) and the #exit count."""
    code = code_view(text, cl)
    lines = code.split("\n")
    raw = text.split("\n")
    cmds = commands(text, cl)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line) + 1)
    hashes: list[str] = []
    per_cmd: dict[int, int] = collections.Counter()
    for m in GUARD_RE.finditer(code):
        ln = bisect.bisect_right(offsets, m.start()) - 1
        c = next((c for c in cmds if c["start"] <= ln < c["full"]), None)
        if c is None:
            body, key = raw[ln], ln
        else:
            body, key = "\n".join(x.rstrip() for x in raw[c["start"]:c["end"]]), c["start"]
        k = per_cmd[key]
        per_cmd[key] += 1
        hashes.append(hashlib.sha256(f"{body}\x1f{k}".encode("utf-8")).hexdigest())
    return hashes, len(EXIT_RE.findall(scan_view(text, cl)))


def lean_files(root: Path, sub: str) -> list[Path]:
    base = root / sub
    files = sorted(base.rglob("*.lean")) if base.is_dir() else []
    top = root / f"{sub}.lean"
    if top.is_file():
        files.insert(0, top)
    return files


def module_of(path: str) -> str:
    return path[:-len(".lean")].replace("/", ".")


def imports_of(text: str, cl) -> tuple[list[str], list[str]]:
    """Header imports for every Lean 4.36 form (`public`/`meta` modifiers, `import all`)."""
    imps, errs, _ = cl.parse_header(code_view(text, cl))
    return [m for m, _ in imps], errs


def tree_texts(root: Path, rev: str | None, prefix: str) -> dict[str, str]:
    """All Lean files under `prefix` (plus `prefix`.lean) at a git revision or the worktree."""
    if rev is None:
        return {str(p.relative_to(root)): p.read_text(encoding="utf-8")
                for p in lean_files(root, prefix)}
    names = git(root, "ls-tree", "-r", "--name-only", "-z", rev, "--", prefix,
                f"{prefix}.lean").split("\0")
    out = {}
    for n in sorted(x for x in names if x.endswith(".lean")):
        t = show(root, rev, n)
        if t is not None:
            out[n] = t
    return out


# ----------------------------------------------------------------------------- inventories
def theorem_inventory(texts: dict[str, str], cl) -> dict[str, dict]:
    inv = {}
    for path, text in sorted(texts.items()):
        for d in declarations(text, cl)[0]:
            if d["kind"] in THEOREM_KINDS:
                inv[f"{path}::{d['name']}"] = dict(line=d["decl_line"],
                                                   statement=d["statement_sha256"],
                                                   proof=d["proof_sha256"])
    return inv


def inventory_digest(inv: dict[str, dict]) -> str:
    body = "\n".join(f"{k}\t{v['statement']}\t{v['proof']}" for k, v in sorted(inv.items()))
    return hashlib.sha256(body.encode("utf-8")).hexdigest()


def compare_theorems(old: dict, new: dict) -> list[tuple[str, str]]:
    changes = []
    for k in sorted(set(old) | set(new)):
        a, b = old.get(k), new.get(k)
        if a is None:
            continue  # added theorems need no reason
        if b is None:
            changes.append((k, "removed"))
        elif a["statement"] != b["statement"]:
            changes.append((k, "statement"))
        elif a["proof"] != b["proof"]:
            changes.append((k, "proof"))
    return changes


def guard_census(texts: dict[str, str], cl) -> dict:
    files = {}
    exits = {}
    for rel, text in sorted(texts.items()):
        hs, nexit = guard_entries(text, cl)
        files[rel] = {"guards": len(hs),
                      "guards_sha256": hashlib.sha256("\n".join(sorted(hs)).encode()).hexdigest(),
                      "guard_hashes": sorted(hs)}
        if nexit:
            exits[rel] = nexit
    body = json.dumps({k: [v["guards"], v["guards_sha256"]] for k, v in files.items()},
                      sort_keys=True).encode()
    totals = {"files": len(files), "guards": sum(f["guards"] for f in files.values()),
              "upprotocol_guards": sum(f["guards"] for k, f in files.items()
                                       if not k.startswith("UPProtocolCI")),
              "upprotocolci_guards": sum(f["guards"] for k, f in files.items()
                                         if k.startswith("UPProtocolCI"))}
    return {"schema": "ci-guard-census/2", "totals": totals,
            "census_sha256": hashlib.sha256(body).hexdigest(), "files": files, "exits": exits}


def all_texts(root: Path, rev: str | None = None) -> dict[str, str]:
    out = tree_texts(root, rev, "UPProtocol")
    out.update(tree_texts(root, rev, "UPProtocolCI"))
    return out


# ----------------------------------------------------------------------------- C-1 diff gate
HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def changed_lines(root: Path, base: str, head: str, path: str) -> tuple[set, set]:
    old_lines: set = set()
    new_lines: set = set()
    diff = git(root, "diff", "-U0", "--no-renames", "--no-ext-diff", base, head, "--", path)
    for h in diff.splitlines():
        m = HUNK.match(h)
        if not m:
            continue
        os_, oc = int(m.group(1)), int(m.group(2) or 1)
        ns_, nc = int(m.group(3)), int(m.group(4) or 1)
        old_lines |= set(range(os_, os_ + oc)) if oc else {os_ + 0.5}
        new_lines |= set(range(ns_, ns_ + nc)) if nc else {ns_ + 0.5}
    return old_lines, new_lines


def sections(text: str, pattern: str) -> tuple[dict[str, str], list[str]]:
    """Namespace sections whose name matches `pattern` (group 1 = id) and the code lines outside
    them (comments blanked and dropped)."""
    secs: dict[str, str] = {}
    outside: list[str] = []
    lines = text.split("\n")
    cur: str | None = None
    buf: list[str] = []
    for line in lines:
        m = re.match(rf"^namespace\s+{pattern}\s*$", line)
        if cur is None and m:
            cur, buf = m.group(1), [line]
            continue
        if cur is not None:
            buf.append(line)
            if re.match(rf"^end\s+{pattern}\s*$", line):
                secs[cur] = "\n".join(buf)
                cur = None
            continue
        outside.append(line)
    return secs, outside


def repair_registry(data: dict) -> dict[str, dict]:
    """Wave 0B (R2-*) and Wave 0C (W0C-*, W0C2-*, RTFIX-*) repairs in one id space."""
    reg = dict(data.get("wave0b_repairs", {}))
    for rid, r in data.get("wave0c_repairs", {}).items():
        if rid in reg:
            raise SystemExit(f"REPAIR_ID_COLLISION {rid} is recorded in both wave0b and wave0c")
        reg[rid] = r
    return reg


def refuse_repairs(reg: dict, repairs_sel: list[str], authorize: list[str]) -> list[str]:
    """Refusals computed before any scope check (unknown, excluded, scope-pending, held)."""
    errors = []
    flags = set(authorize or [])
    for rid in repairs_sel:
        r = reg.get(rid)
        if r is None:
            errors.append(f"REPAIR_UNKNOWN {rid}")
        elif r["status"] == SCOPE_PENDING:
            errors.append(f"REPAIR_SCOPE_PENDING {rid}: no reviewed scope is recorded yet")
        elif r["status"] == HOLD_SEPARATE:
            need = r.get("requires_authorization")
            if not need or need not in flags:
                errors.append(f"REPAIR_REQUIRES_AUTHORIZATION {rid}: pass --authorize {need} "
                              "(owner-held cluster, separate from the Wave 0C release)")
        elif r["status"] not in EXECUTABLE:
            errors.append(f"REPAIR_EXCLUDED {rid} status {r['status']}")
        if r is not None and r.get("bundle"):
            # A published batch diff that bundles several repairs was built and reviewed only as a
            # whole, so its repairs are selected together or not at all.
            missing = [b for b in r["bundle"] if b not in repairs_sel]
            if missing:
                errors.append(f"REPAIR_BUNDLE_INCOMPLETE {rid}: also select {','.join(missing)}")
    return errors


def selection_errors(data: dict, repairs_sel: list[str], args) -> list[str]:
    """Every refusal the diff gate computes from the selection alone (W-5: also run by --check-all
    before any build step): unknown, excluded, scope-pending, held or incomplete-bundle repairs,
    errata and authorizations not recorded for the selected repairs, meta combined with repairs."""
    errors = []
    if getattr(args, "allow_wave0a_meta", False) and repairs_sel:
        errors.append("META_WITH_REPAIR --allow-wave0a-meta cannot be combined with --repair")
    reg = repair_registry(data)
    errors.extend(refuse_repairs(reg, repairs_sel, getattr(args, "authorize", None)))
    known = [rid for rid in repairs_sel if rid in reg]
    recorded_errata = {n for rid in known for n in reg[rid].get("errata", {})}
    for n in getattr(args, "erratum", None) or []:
        if n not in recorded_errata:
            errors.append(f"ERRATUM_NOT_RECORDED {n} (not in the recorded errata of "
                          f"{','.join(repairs_sel)})")
    rec_auth = data.get("recorded_authorizations", {})
    names = list(getattr(args, "authorize", None) or [])
    if getattr(args, "authorizations", None):
        try:
            names += [a["name"] for a in json.loads(Path(args.authorizations).read_text("utf-8"))]
        except (OSError, ValueError, KeyError, TypeError) as exc:
            errors.append(f"AUTHORIZATIONS_UNREADABLE {args.authorizations}: {exc}")
    for n in names:
        a = rec_auth.get(n)
        if a is None or (a.get("repairs") and not set(a["repairs"]) & set(repairs_sel)):
            errors.append(f"AUTHORIZATION_NOT_RECORDED {n}")
    return errors


def tree_entry(root: Path, rev: str, path: str) -> tuple[str, str] | None:
    """(mode, blob) of `path` at `rev`, or None."""
    out = git(root, "ls-tree", rev, "--", path).strip()
    if not out:
        return None
    meta, _ = out.split("\t", 1)
    mode, _, blob = meta.split()
    return mode, blob


def diff_hunks(root: Path, base: str, head: str, path: str) -> list[tuple[list[str], list[str]]]:
    """(removed, added) lines of each -U0 hunk, in order."""
    hunks: list[tuple[list[str], list[str]]] = []
    for line in git(root, "diff", "-U0", "--no-renames", "--no-ext-diff", base, head, "--",
                    path).splitlines():
        if HUNK.match(line):
            hunks.append(([], []))
        elif hunks and line.startswith("-") and not line.startswith("---"):
            hunks[-1][0].append(line[1:])
        elif hunks and line.startswith("+") and not line.startswith("+++"):
            hunks[-1][1].append(line[1:])
    return hunks


def code_changed_lines(old: str, new: str, cl) -> set[int]:
    """1-based HEAD lines whose code view differs from BASE (difflib over the comment- and
    string-blanked views). It adds lines whose raw text is unchanged but which became code because a
    comment or string delimiter elsewhere changed (an un-commented block is scanned too)."""
    a, b = code_view(old, cl).split("\n"), code_view(new, cl).split("\n")
    out: set[int] = set()
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    for tag, _i1, _i2, j1, j2 in sm.get_opcodes():
        if tag in ("replace", "insert"):
            out.update(range(j1 + 1, j2 + 1))
    return out


def check_diff(args, pin: Pinned | None = None) -> int:
    root = Path(args.root)
    base, head = args.check_diff.split("..", 1)
    meta = bool(args.allow_wave0a_meta)
    errors: list[str] = []
    repairs_sel = list(dict.fromkeys(args.repair or []))
    if meta and repairs_sel:
        print("CHECK_DIFF=FAIL --allow-wave0a-meta cannot be combined with --repair")
        return 1
    if not meta and not repairs_sel:
        print("CHECK_DIFF=FAIL --repair is required (or --allow-wave0a-meta for a Wave 0A update)")
        return 1
    if pin is None:
        ref = None if meta else (args.baseline_ref or base)
        if meta and args.baseline_ref:
            ref = args.baseline_ref
        pin = Pinned(root, ref)
    ok, why = pin.script_pinned()
    if not ok:
        print(f"GATE_SCRIPT_NOT_PINNED {why}: run `git show {pin.ref}:{GATE_REL}` instead")
        print("CHECK_DIFF=FAIL")
        return 1
    data, cl = pin.data, pin.cl
    wr = repair_registry(data)
    errors.extend(refuse_repairs(wr, repairs_sel, args.authorize))
    if errors:
        for e in errors:
            print(e)
        print(f"CHECK_DIFF=FAIL REPAIR_REFUSED={len(errors)}")
        return 1
    sel = [wr[r] for r in repairs_sel]
    recorded_errata = {n: rid for rid in repairs_sel for n in wr[rid].get("errata", {})}
    for n in args.erratum or []:
        if n not in recorded_errata:
            errors.append(f"ERRATUM_NOT_RECORDED {n} (not in the recorded errata of "
                          f"{','.join(repairs_sel)})")
    rec_auth = data.get("recorded_authorizations", {})
    auth_names = list(args.authorize or [])
    if args.authorizations:
        auth_names += [a["name"] for a in json.loads(Path(args.authorizations).read_text("utf-8"))]
    auth = {}
    for n in auth_names:
        a = rec_auth.get(n)
        if a is None or (a.get("repairs") and not set(a["repairs"]) & set(repairs_sel)):
            errors.append(f"AUTHORIZATION_NOT_RECORDED {n}")
        else:
            auth[n] = a.get("reason", "recorded")
            if a.get("kind") == "hold_cluster":
                # A recorded owner-held cluster authorizes exactly its recorded symbols.
                for sym in a.get("symbols", []):
                    auth[sym] = f"{n}: {a.get('reason', 'recorded')}"
    governed = data["governed_policy_symbols"]
    held: dict[str, list[str]] = {}
    for hid, h in data["held_clusters"].items():
        for s in h["guard_symbols"]:
            held.setdefault(s, []).append(hid)
    pinned_names = set(data["gate_pinned_names"])
    scope = {n for r in sel for n in r["edit_symbols"]} | set(recorded_errata) | set(auth)
    # Several selected repairs may each record a reason for one theorem (e.g. a statement
    # change in 0I and a proof change in 0K); any matching reason is accepted.
    theorem_reasons: dict[str, list[dict]] = collections.defaultdict(list)
    for r in sel:
        for k, v in r.get("theorem_reasons", {}).items():
            theorem_reasons[k].append(v)
    guard_reasons = {k: v for r in sel for k, v in r.get("guard_reasons", {}).items()}
    c6 = {k: v for r in sel for k, v in r.get("c6_witness_rewrites", {}).items()}
    defect_secs = {r.get("baseline_defect_section"): rid for rid, r in zip(repairs_sel, sel)
                   if r.get("baseline_defect_section")}
    # RT-02: exact, blob-pinned synchronized script edits and docs line-anchor permissions.
    script_allow: dict[str, tuple[str, dict]] = {}
    doc_allow: dict[str, dict] = {}
    for rid, r in zip(repairs_sel, sel):
        for sp, spec_ in r.get("script_edits", {}).items():
            script_allow[sp] = (rid, spec_)
        for dp, rule in r.get("doc_paths", {}).items():
            e = doc_allow.setdefault(dp, {"rids": [], "rem": collections.Counter(),
                                          "add": collections.Counter()})
            e["rids"].append(rid)
            if isinstance(rule, dict):  # recorded prose lines (anchor-normalized)
                e["rem"].update(ANCHOR_RE.sub("#L", x) for x in rule.get("prose_removed", []))
                e["add"].update(ANCHOR_RE.sub("#L", x) for x in rule.get("prose_added", []))

    status = git(root, "diff", "--name-status", "--no-renames", "-z", base, head)
    toks = [t for t in status.split("\0") if t]
    paths: list[tuple[str, str]] = []
    i = 0
    while i < len(toks):
        st = toks[i]
        paths.append((st, toks[i + 1]))
        i += 2
    changed: dict[str, dict] = {}
    path_violations, unattributed, forbidden, bad_imports = [], [], [], []
    guard_unreasoned, defect_flips, witness_changes = [], [], []
    script_ok, doc_ok = [], []
    script_changed: list[tuple[str, str]] = []
    lean_changed = []
    for st, path in paths:
        in_core = path.startswith("UPProtocol/") or path == "UPProtocol.lean"
        if meta:
            if path in NEVER_PATHS or in_core or not (path in META_PATHS or
                                                      path.startswith(META_PREFIXES)):
                path_violations.append(f"{path} ({st}) outside the Wave 0A meta scope")
            continue
        if path in script_allow:
            script_changed.append((st, path))
            continue
        if path in doc_allow:
            # Docs: `#L<n>` anchor renumbering only, plus prose lines recorded verbatim for a
            # selected repair. Anything else in the file is a path violation.
            # W-2 (Fable seat 4): lines are paired in order inside each hunk, so swapping or moving
            # prose lines is not an anchor edit. Recorded prose lines are consumed from their
            # counters; what remains of each hunk must be the same lines with renumbered anchors.
            e = doc_allow[path]
            rem_left, add_left = collections.Counter(e["rem"]), collections.Counter(e["add"])
            bad_rem = bad_add = prose = nadd = 0
            for rem, add in diff_hunks(root, base, head, path):
                nadd += len(add)
                rk, ak = [], []
                for x in rem:
                    k = ANCHOR_RE.sub("#L", x)
                    if rem_left[k] > 0 and k not in [ANCHOR_RE.sub("#L", y) for y in add]:
                        rem_left[k] -= 1
                        prose += 1
                    else:
                        rk.append(k)
                for x in add:
                    k = ANCHOR_RE.sub("#L", x)
                    if add_left[k] > 0 and k not in [ANCHOR_RE.sub("#L", y) for y in rem]:
                        add_left[k] -= 1
                        prose += 1
                    else:
                        ak.append(k)
                if rk != ak:
                    bad_rem += len(rk)
                    bad_add += len(ak)
            rids = ",".join(e["rids"])
            if st == "M" and not bad_rem and not bad_add:
                doc_ok.append(f"{path} ({rids}: {nadd} line(s), {prose} recorded prose)")
            else:
                path_violations.append(
                    f"{path} ({st}) has {bad_rem} removed / {bad_add} added line(s) beyond anchor "
                    f"renumbering (paired in order) and the prose recorded for {rids}")
            continue
        if path == BASELINE_DEFECTS:
            continue  # section-scoped below
        if path == WITNESSES and c6:
            continue  # recorded C-6 rewrite, section-scoped below
        if not in_core:
            tag = "protected" if path in PROTECTED_PATHS or path.startswith("UPProtocolCI/") \
                else "outside UPProtocol/**"
            path_violations.append(f"{path} ({st}) {tag}")
            continue
        if not path.endswith(".lean"):
            path_violations.append(f"{path} ({st}) non-Lean file under UPProtocol/")
            continue
        lean_changed.append(path)
    if meta:
        lean_changed = []
    changed_paths = {p for _, p in paths}
    # Synchronized script edits: exact before/after blobs, unchanged mode, all-or-none per repair.
    by_repair: dict[str, list[str]] = collections.defaultdict(list)
    for st, path in script_changed:
        rid, spec_ = script_allow[path]
        by_repair[rid].append(path)
        a, b = tree_entry(root, base, path), tree_entry(root, head, path)
        if st != "M" or a is None or b is None or a[0] != b[0] or \
                a[1] != spec_["blob_before"] or b[1] != spec_["blob_after"]:
            got = f"{a[1][:12] if a else '-'}->{b[1][:12] if b else '-'}"
            path_violations.append(f"{path} ({st}) is not the recorded {rid} synchronized edit "
                                   f"(blobs {got}, recorded {spec_['blob_before'][:12]}->"
                                   f"{spec_['blob_after'][:12]}, mode must be unchanged)")
        else:
            script_ok.append(f"{path} ({rid})")
    for rid, got in by_repair.items():
        want = set(wr[rid].get("script_edits", {}))
        if set(got) != want:
            path_violations.append(f"{rid} synchronized script edits incomplete: changed "
                                   f"{sorted(got)}, recorded {sorted(want)}")
    # BaselineDefects.lean: only the selected repairs' sections may change (flip or retire).
    pat = DEFECT_SECTION
    if not meta and BASELINE_DEFECTS in changed_paths:
        a, b = show(root, base, BASELINE_DEFECTS) or "", show(root, head, BASELINE_DEFECTS) or ""
        sa, oa = sections(a, pat)
        sb, ob = sections(b, pat)
        ra = collections.Counter(x.rstrip() for x in oa if x.strip())
        rb = collections.Counter(x.rstrip() for x in ob if x.strip())
        removed = list((ra - rb).elements())
        added_imports = list((rb - ra).elements())
        if removed or any(not re.match(r"^import\s+UPProtocol\.\S+$", x) for x in added_imports):
            path_violations.append(f"{BASELINE_DEFECTS} changed outside its defect sections")
        for sid in sorted(set(sa) | set(sb)):
            if sa.get(sid) == sb.get(sid):
                continue
            if sid in defect_secs and sid in sa:
                defect_flips.append(f"{sid} ({defect_secs[sid]})")
            else:
                path_violations.append(f"{BASELINE_DEFECTS} section {sid} changed or added "
                                       "outside its paired repair")
    if not meta and WITNESSES in changed_paths and c6:
        wpat = r"[A-Za-z0-9_.]*\.CIWitness(C\d+)"
        sa, oa = sections(show(root, base, WITNESSES) or "", wpat)
        sb, ob = sections(show(root, head, WITNESSES) or "", wpat)
        if [x.rstrip() for x in oa if x.strip()] != [x.rstrip() for x in ob if x.strip()]:
            path_violations.append(f"{WITNESSES} changed outside a recorded C-6 control")
        for cid in sorted(set(sa) | set(sb)):
            if sa.get(cid) != sb.get(cid):
                (witness_changes if cid in c6 and cid in sa and cid in sb
                 else path_violations).append(f"{WITNESSES} control {cid}")
    flip_pending = [f"{sid} ({rid})" for sid, rid in defect_secs.items()
                    if not any(f.startswith(sid + " ") for f in defect_flips)]

    # Lean declaration, structure and content checks on UPProtocol/**.
    for path in lean_changed:
        old = show(root, base, path) or ""
        new = show(root, head, path) or ""
        old_d, old_o = declarations(old, cl)
        new_d, new_o = declarations(new, cl)
        old_lines, new_lines = changed_lines(root, base, head, path)
        spec = path.startswith("UPProtocol/Spec/")

        old_by = {d["name"]: d for d in old_d}
        new_by = {d["name"]: d for d in new_d}

        def hit(decls, lines, side, other_by):
            for d in decls:
                if any(d["start"] <= x <= d["end"] for x in lines):
                    o = other_by.get(d["name"])
                    names = [d["name"]] + [
                        n for n in d["subs"]
                        if o is None or n in governed or n in held
                        or o.get("sub_sha", {}).get(n) != d["sub_sha"].get(n)]
                    for n in names:
                        e = changed.setdefault(n, {"files": set(), "sides": set(), "kind": d["kind"]})
                        e["files"].add(path)
                        e["sides"].add(side)
        hit(old_d, old_lines, "base", new_by)
        hit(new_d, new_lines, "head", old_by)
        for n in {d["name"] for d in old_d} - {d["name"] for d in new_d}:
            changed.setdefault(n, {"files": set(), "sides": set(), "kind": "?"})["sides"].add("removed")
            changed[n]["files"].add(path)
        for n in {d["name"] for d in new_d} - {d["name"] for d in old_d}:
            changed.setdefault(n, {"files": set(), "sides": set(), "kind": "?"})["sides"].add("added")
            changed[n]["files"].add(path)
        # Head lines to scan: the raw diff plus every line whose code view changed (a changed
        # comment or string delimiter can turn unchanged raw lines into code).
        head_scan = {v for v in new_lines if isinstance(v, int)} | code_changed_lines(old, new, cl)
        for text, decls, others, lines, side in ((old, old_d, old_o, old_lines, "base"),
                                                 (new, new_d, new_o, head_scan, "head")):
            code, bar = scan_view(text, cl).split("\n"), code_view(text, cl).split("\n")
            for x in sorted(v for v in lines if isinstance(v, int)):
                if x - 1 >= len(code) or not bar[x - 1].strip():
                    continue
                line = code[x - 1]
                if spec and (INDENTED_COMMAND.match(line) or INDENTED_COMMAND_V3.match(line) or (
                        side == "head" and INDENTED_COMMAND_V31.match(line))):
                    unattributed.append(f"{path}:{x} ({side}) indented command: {line.strip()[:60]}")
                    continue
                if spec and side == "head":
                    mid = spec_midline_commands(line, bar[x - 1])
                    if mid:
                        unattributed.append(f"{path}:{x} ({side}) mid-line command "
                                            f"{','.join(dict.fromkeys(mid))}: {line.strip()[:60]}")
                        continue
                if side == "head":
                    m = (cl.FORBIDDEN_CODE_RE.search(line) or EXIT_RE.search(line)
                         or SYNTAX_EXT_RE.search(line))
                    if m:
                        forbidden.append(f"{path}:{x} {m.group(0)}")
                if not spec:
                    continue
                inside = any(d["start"] <= x <= d["full"] for d in decls)
                if not inside:
                    owner = next((o for o in others if o["start"] <= x <= o["full"]), None)
                    what = owner["head"][:60] if owner else "module header"
                    unattributed.append(f"{path}:{x} ({side}) outside a named declaration: {what}")
        if not spec:
            # F-2 on complete commands: every command holding a changed head line is scanned whole
            # (all its lines, including merged `@[...]` / `... in` prefix lines, however long its
            # header), so neither a multi-line form nor an added declaration under an unchanged
            # attribute line escapes. Lines outside any command (module header) are scanned alone.
            code, bar = scan_view(new, cl).split("\n"), code_view(new, cl).split("\n")
            simp_ok = path.startswith("UPProtocol/Thm/")  # SIMP (Astra seat 3, Neon seat 4, R2)
            covered: set[int] = set()
            for c in commands(new, cl):
                touched = sorted(x for x in head_scan if c["start"] < x <= c["full"])
                covered.update(range(c["start"] + 1, c["full"] + 1))
                if not touched:
                    continue
                body = "\n".join(code[c["start"]:c["full"]])
                offs = [0]
                for ln in code[c["start"]:c["full"]]:
                    offs.append(offs[-1] + len(ln) + 1)
                for off, tok in nonspec_forbidden(body, "\n".join(bar[c["start"]:c["full"]]),
                                                  simp_ok):
                    x = c["start"] + bisect.bisect_right(offs, off)
                    how = "added line" if x in head_scan else f"command holding added line {touched[0]}"
                    forbidden.append(f"{path}:{x} non-Spec instance/attribute/extension {tok} ({how}): "
                                     f"{code[x - 1].strip()[:60]}")
            for x in sorted(head_scan - covered):
                if x - 1 < len(code):
                    for _, tok in nonspec_forbidden(code[x - 1], bar[x - 1], simp_ok):
                        forbidden.append(f"{path}:{x} non-Spec instance/attribute/extension {tok} "
                                         f"(added line): {code[x - 1].strip()[:60]}")
        imps, herrs = imports_of(new, cl)
        if any(i == "UPProtocolCI" or i.startswith("UPProtocolCI.") for i in imps):
            bad_imports.append(path)
        if herrs:
            unattributed.extend(f"{path} header: {e}" for e in herrs)
        # Guard texts removed or rewritten.
        ga = collections.Counter(guard_entries(old, cl)[0])
        gb = collections.Counter(guard_entries(new, cl)[0])
        for h, n in (ga - gb).items():
            key = f"{path}::{h}"
            if key not in guard_reasons:
                guard_unreasoned.append(f"{key} x{n}")
    # Theorem inventory (base vs head) for touched files.
    tchanges = []
    if lean_changed:
        tb = theorem_inventory({p: show(root, base, p) or "" for p in lean_changed}, cl)
        th = theorem_inventory({p: show(root, head, p) or "" for p in lean_changed}, cl)
        for k, kind in compare_theorems(tb, th):
            rs = theorem_reasons.get(k, [])
            r = next((x for x in rs if x.get("kind") in (kind, "any")), rs[0] if rs else None)
            tchanges.append({"theorem": k, "change": kind, "reason": r,
                             "ok": bool(r) and r.get("kind") in (kind, "any")})
    theorem_unreasoned = [t for t in tchanges if not t["ok"]]

    violations, authorized, out_scope = [], [], []
    for n, info in sorted(changed.items()):
        spec = any(f.startswith("UPProtocol/Spec/") for f in info["files"])
        reasons = []
        if n in governed:
            reasons.append(f"governed by {','.join(governed[n])}")
        if n in held:
            reasons.append(f"held guard symbol of {','.join(held[n])}")
        if spec and n.rsplit(".", 1)[-1] in pinned_names:
            reasons.append(f"gate-pinned short name {n.rsplit('.', 1)[-1]}")
        if reasons:
            row = {"name": n, "reasons": reasons, "files": sorted(info["files"]),
                   "change": sorted(info["sides"])}
            (authorized if n in auth else violations).append(row)
        if not meta and spec and n not in scope:
            out_scope.append({"name": n, "files": sorted(info["files"]),
                              "change": sorted(info["sides"])})
    report = {"schema": "ci-check-diff/3.1", "base": base, "head": head, "repairs": repairs_sel,
              "meta": meta, "data_source": pin.source, "lean_files_changed": lean_changed,
              "paths": [f"{s}\t{p}" for s, p in paths],
              "changed_declarations": len(changed), "violations": violations,
              "authorized": authorized, "out_of_scope": out_scope,
              "errata_in_scope": sorted(recorded_errata), "refusals": errors,
              "path_violations": path_violations, "unattributed_spec_changes": unattributed,
              "forbidden_constructs": forbidden, "upprotocol_imports_ci": bad_imports,
              "guard_texts_unreasoned": guard_unreasoned, "theorem_changes": tchanges,
              "defect_witness_flips": defect_flips, "defect_witness_flip_pending": flip_pending,
              "c6_witness_rewrites": witness_changes, "synchronized_script_edits": script_ok,
              "doc_anchor_edits": doc_ok}
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=1, default=sorted) + "\n",
                                   encoding="utf-8")
    pending_fail = bool(flip_pending) and args.require_defect_flip
    fail = bool(errors or violations or out_scope or path_violations or unattributed or forbidden
                or bad_imports or guard_unreasoned or theorem_unreasoned or pending_fail)
    for e in errors:
        print(e)
    for v in violations:
        print(f"VIOLATION {v['name']}: {'; '.join(v['reasons'])} ({', '.join(v['files'])})")
    for v in authorized:
        print(f"AUTHORIZED {v['name']}: {'; '.join(v['reasons'])}")
    for v in out_scope:
        print(f"OUT_OF_SCOPE {v['name']} not in {','.join(repairs_sel)} edit sets or recorded errata")
    for v in path_violations:
        print(f"PATH_VIOLATION {v}")
    for v in unattributed:
        print(f"UNATTRIBUTED_SPEC_CHANGE {v}")
    for v in forbidden:
        print(f"FORBIDDEN_CONSTRUCT {v}")
    for p in bad_imports:
        print(f"VIOLATION {p} imports UPProtocolCI")
    for g in guard_unreasoned:
        print(f"GUARD_TEXT_UNREASONED {g}")
    for t in tchanges:
        print(f"THEOREM_{t['change'].upper()} {t['theorem']}: "
              f"{'reason recorded' if t['ok'] else 'NO RECORDED REASON'}")
    for f in defect_flips:
        print(f"DEFECT_WITNESS_FLIPPED {f}")
    for f in script_ok:
        print(f"SYNCHRONIZED_SCRIPT_EDIT {f}")
    for f in doc_ok:
        print(f"DOC_ANCHOR_EDIT {f}")
    for f in flip_pending:
        print(f"DEFECT_WITNESS_FLIP_PENDING {f}{' (required)' if args.require_defect_flip else ''}")
    print(f"CHECK_DIFF={'FAIL' if fail else 'PASS'} REPAIRS={','.join(repairs_sel) or 'META'} "
          f"CHANGED_DECLS={len(changed)} VIOLATIONS={len(violations)} AUTHORIZED={len(authorized)} "
          f"OUT_OF_SCOPE={len(out_scope)} PATH_VIOLATIONS={len(path_violations)} "
          f"UNATTRIBUTED={len(unattributed)} FORBIDDEN={len(forbidden)} "
          f"CI_IMPORT_VIOLATIONS={len(bad_imports)} GUARD_UNREASONED={len(guard_unreasoned)} "
          f"THEOREM_CHANGES={len(tchanges)} THEOREM_UNREASONED={len(theorem_unreasoned)} "
          f"DEFECT_FLIPS={len(defect_flips)} DEFECT_FLIP_PENDING={len(flip_pending)} "
          f"DATA={pin.source}")
    return 1 if fail else 0


# ----------------------------------------------------------------------------- C-2 fingerprints
def decl_index(root: Path, cl, rev: str | None = None) -> dict[str, list[dict]]:
    idx: dict[str, list[dict]] = {}
    for rel, text in tree_texts(root, rev, "UPProtocol").items():
        for d in declarations(text, cl)[0]:
            idx.setdefault(d["name"], []).append(dict(d, file=rel))
    return idx


def check_fingerprints(root: Path, pin: Pinned, quiet: bool = False) -> int:
    data, cl = pin.data, pin.cl
    idx = decl_index(root, cl)
    bad = []
    for name, fp in sorted(data["declaration_fingerprints"].items()):
        rows = idx.get(name, [])
        mine = [d for d in rows if d["file"] == fp["file"]]
        if not mine:
            bad.append((name, f"missing from {fp['file']}"))
            continue
        if len(rows) > 1:
            others = sorted(f"{d['file']}:{d['decl_line']}" for d in rows if d is not mine[0])
            bad.append((name, f"duplicate or shadowing declaration(s) at {', '.join(others)}"))
        if mine[0]["sha256"] != fp["sha256"]:
            bad.append((name, f"changed in {fp['file']}:{mine[0]['start']}"))
    if not quiet:
        for n, why in bad:
            print(f"FINGERPRINT_MISMATCH {n}: {why}")
    held_targets = set(data["held_pin_targets"])
    held_bad = {n for n, _ in bad if n in held_targets}
    print(f"FINGERPRINTS={'FAIL' if bad else 'PASS'} CHECKED={len(data['declaration_fingerprints'])} "
          f"MISMATCHES={len(bad)} HELD_PIN_TARGET_MISMATCHES={len(held_bad)} "
          f"SCHEMA={data.get('fingerprint_schema', '?')} DATA={pin.source}")
    return 1 if bad else 0


# ----------------------------------------------------------------------------- C-4 census
def run_census(args, pin: Pinned) -> int:
    root = Path(args.root)
    census = guard_census(all_texts(root), pin.cl)
    if args.json:
        Path(args.json).write_text(json.dumps(census, indent=1, sort_keys=True) + "\n",
                                   encoding="utf-8")
    t = census["totals"]
    rc = 0
    for f, n in census["exits"].items():
        print(f"CENSUS_EXIT {f}: {n} #exit command(s)")
        rc = 1
    allow = {}
    for a in args.allow_guard_change or []:
        p, _, why = a.partition("=")
        if not why.strip():
            print(f"CENSUS_ALLOW_INVALID {a}: give PATH=REASON")
            rc = 1
        allow[p] = why.strip()
    if args.compare or args.compare_recorded:
        if args.compare:
            old = json.loads(Path(args.compare).read_text(encoding="utf-8"))
        else:
            old = pin.data.get("guard_census_baseline")
            if old is None:
                print("CENSUS_BASELINE_MISSING in gate data")
                return 1
        detailed = old.get("schema") == "ci-guard-census/2" and all(
            "guard_hashes" in v for v in old["files"].values())
        for f in sorted(set(old["files"]) | set(census["files"])):
            a, b = old["files"].get(f), census["files"].get(f)
            na, nb = (a or {}).get("guards", 0), (b or {}).get("guards", 0)
            if a and b and a.get("guards_sha256") == b.get("guards_sha256") and na == nb:
                continue
            if detailed and a and b:
                ca, cb = collections.Counter(a["guard_hashes"]), collections.Counter(b["guard_hashes"])
                gone, new = sum((ca - cb).values()), sum((cb - ca).values())
                detail = f"{na} -> {nb} removed_or_rewritten={gone} added_or_rewritten={new}"
            else:
                detail = f"{na} -> {nb}"
            kind = "ADDED_FILE" if a is None else "REMOVED_FILE" if b is None else "CHANGED"
            allowed = f in allow and (f != HELD_PINS or args.allow_held_pin_change)
            print(f"CENSUS_{kind} {f}: {detail}"
                  f"{' ALLOWED: ' + allow[f] if allowed else ''}")
            if not allowed:
                rc = 1
    print(f"GUARD_CENSUS={'FAIL' if rc else 'PASS'} FILES={t['files']} GUARDS={t['guards']} "
          f"UPPROTOCOL_GUARDS={t['upprotocol_guards']} UPPROTOCOLCI_GUARDS={t['upprotocolci_guards']} "
          f"EXITS={sum(census['exits'].values())} CENSUS_SHA256={census['census_sha256']}")
    return rc


# ----------------------------------------------------------------------------- theorems
def run_theorem_inventory(args, pin: Pinned) -> int:
    root = Path(args.root)
    inv = theorem_inventory(tree_texts(root, None, "UPProtocol"), pin.cl)
    doc = {"schema": "ci-theorem-inventory/1", "commit": args.inventory_commit or "worktree",
           "count": len(inv), "inventory_sha256": inventory_digest(inv), "theorems": inv}
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            fh.write("{\n")
            for k in ("schema", "commit", "count", "inventory_sha256"):
                fh.write(f" {json.dumps(k)}: {json.dumps(doc[k])},\n")
            fh.write(' "theorems": {\n')
            items = sorted(inv.items())
            for i, (k, v) in enumerate(items):
                sep = "," if i + 1 < len(items) else ""
                fh.write(f"  {json.dumps(k, ensure_ascii=False)}: "
                         f"{json.dumps(v, sort_keys=True)}{sep}\n")
            fh.write(" }\n}\n")
    print(f"THEOREM_INVENTORY COUNT={len(inv)} INVENTORY_SHA256={doc['inventory_sha256']}")
    return 0


def check_theorems(args, pin: Pinned) -> int:
    root = Path(args.root)
    base = pin.theorem_baseline
    if not base:
        print("THEOREMS=FAIL baseline inventory missing")
        return 1
    if inventory_digest(base["theorems"]) != base["inventory_sha256"]:
        print("THEOREMS=FAIL baseline inventory digest mismatch")
        return 1
    reasons = {}
    reg = repair_registry(pin.data)
    refused = refuse_repairs(reg, list(args.repair or []), getattr(args, "authorize", None))
    if refused:
        for e in refused:
            print(e)
        print("THEOREMS=FAIL repair refused")
        return 1
    for rid in args.repair or []:
        for k, v in reg[rid].get("theorem_reasons", {}).items():
            reasons.setdefault(k, []).append(v)
    inv = theorem_inventory(tree_texts(root, None, "UPProtocol"), pin.cl)
    changes = compare_theorems(base["theorems"], inv)
    bad = 0
    for k, kind in changes:
        ok = any(r.get("kind") in (kind, "any") for r in reasons.get(k, []))
        bad += not ok
        print(f"THEOREM_{kind.upper()} {k}: {'reason recorded' if ok else 'NO RECORDED REASON'}")
    added = len(set(inv) - set(base["theorems"]))
    print(f"THEOREMS={'FAIL' if bad else 'PASS'} BASELINE={base['count']} CURRENT={len(inv)} "
          f"CHANGED={len(changes)} UNREASONED={bad} ADDED={added} BASELINE_COMMIT={base['commit']}")
    return 1 if bad else 0


# ----------------------------------------------------------------------------- proof quality
# Neon blind-spot root cause (neon-blindspots-rootcause/ROOTCAUSE-INVESTIGATION.md, family F1,
# p = 6.0e-9, AUC = 0.813): a Spec function returns a typed diagnostic (Except), but Thm/Examples
# collapse the result to Bool, so a mutated error constructor survives. This is a fast static
# re-implementation of the census features and its T1..T4 tier rule over the whole tree.
# PQ-2 (Fable seat 4): this gate's discard site is a Thm/Examples command that refers to a Spec
# def whose declared return type textually contains `Except` and collapses it (DISCARD_RE).
# rootcause_census.py counts any `.toOption/.isOk/.isNone/.isSome` and classifies by error
# constructors in the body (aliases such as Mutation/Encoder/Decoder and untyped error returns
# included). The two counts are different definitions; the gate's 217 (v3.1: 212, v3: 189) has no
# census counterpart and is used only as a ratchet against its own recorded baseline.
TIERS = ("T1_CRITICAL", "T2_HIGH", "T3_MODERATE", "T4_WELL_PROVED")
# Collapsing an Except to Bool/presence. A plain `.toOption` used to bind a successful setup step
# (`let g ← (f x).toOption`) keeps the tested result typed and is not a discard.
# CI-META-V3.1 PQ-1 (Astra seat 1, Fable seat 4): balanced/nested parentheses, `|>` pipes, the
# prefix-function forms and wildcard error matches are recognised too.
# CI-META-V3.2 PQ-1 (Astra seats 1 and 3, Neon seat 4, R2): a type ascription before a closing
# parenthesis, `|> Option.isNone`, `match ..toOption with`, `none == ..toOption`, `(_)` binders,
# `| _ =>` after an `.ok` arm and named-but-unused error binders (discard_in) are discards too.
_TO_OPT = (r"(?:\.toOption|Except\.toOption)(?:\s*(?::[^()\n]*(?:\([^()\n]*\)[^()\n]*)*)?\))*"
           r"\s*(?:\|>\s*)?")
DISCARD_RE = re.compile(
    rf"{_TO_OPT}(?:\.\s*|Option\.)(?:isNone|isSome|isEqSome)(?![\w'!?])"
    rf"|{_TO_OPT}with(?![\w'!?])"
    r"|(?<![\w'.])\.?(?:Option\.)?none\s*(?:==|=|!=|≠)[^\n]*?toOption(?![\w'!?])(?![\s)]*[.|])"
    rf"|{_TO_OPT}(?:==|=|!=|≠)\s*\(?\s*\.?(?:Option\.)?(?:none|some)(?![\w'!?])"
    rf"|{_TO_OPT}matches\s+\.?(?:Option\.)?(?:none|some)(?![\w'!?])"
    r"|(?<![\w'.])Except\.toOption(?![\w'!?])[^\n]*?(?:\.\s*(?:isNone|isSome)(?![\w'!?])|"
    r"(?:==|=|!=|≠)\s*\.?(?:Option\.)?(?:none|some)(?![\w'!?]))"
    r"|(?<![\w'.])Option\.(?:isNone|isSome)(?![\w'!?])(?=[^\n]*toOption)"
    r"|(?<![\w'.])(?:Option\.)?(?:isNone|isSome)\s*(?:<\|\s*)?\(?[^\n]*toOption"
    r"|\.(?:isOk|isError|isErr|toBool)(?![\w'!?])"
    r"|(?<![\w'.])Except\.(?:isOk|isError|isErr|toBool)(?![\w'!?])"
    r"|(?<![\w'.])matches\s+\.?(?:Except\.)?(?:error|ok)\s+_(?![\w'!?])"
    r"|(?<![\w'.])if\s+let\s+\.?(?:Except\.)?(?:error|ok)\s+_(?![\w'!?])"
    # Term-level wildcard error arm (`| .error _ =>`, `| Except.error _ =>`); an undotted
    # `| error _ =>` is a tactic `cases ... with` arm in a proof, not a Bool collapse.
    r"|\|\s*(?:\.|Except\.)error\s+(?:_|\(\s*_\s*\))\s*(?:,|=>)")
# `∃ e, .. = .error e` (v3.1) is a discard only when the statement never uses `e` again (discard_in):
# `∃ ref, f x = .error ref ∧ err = g ref` pins the error (SPW-1 Transition.lean, v3.2 replay).
EXISTS_ERR_RE = re.compile(
    r"∃\s*\(?\s*([A-Za-z_][\w']*)[^,]*,[^∃\n]*?(?:=|==)\s*\(?\s*\.?(?:Except\.)?error\s+\1(?![\w'!?])")
_BINDER = r"\(?\s*([A-Za-z_][\w']*)\s*\)?"
UNUSED_BINDER_RES = (
    ("matches", re.compile(rf"(?<![\w'.])matches\s+\.?(?:Except\.)?(?:error|ok)\s+{_BINDER}(?![\w'!?])")),
    ("if", re.compile(rf"(?<![\w'.])if\s+let\s+\.?(?:Except\.)?(?:error|ok)\s+{_BINDER}\s*:=")),
    ("arm", re.compile(rf"\|\s*(?:\.|Except\.)error\s+{_BINDER}\s*(?:,|=>)")))
ARM_END_RE = re.compile(r"(?:^|\s)\|(?![|>])")
OK_ARM_RE = re.compile(r"\|\s*(?:\.|Except\.)ok(?![\w'!?])")
ERR_ARM_RE = re.compile(r"\|\s*(?:\.|Except\.)error(?![\w'!?])")
WILD_ARM_RE = re.compile(r"(?:^|\s)\|\s*_\s*=>")


def discard_in(body: str) -> bool:
    """DISCARD_RE, or an error/ok payload bound to a name its scope never uses (Astra seat 1,
    R2): `matches` binders are never usable; an `if let` binder's scope is the rest of the
    command; a match arm's scope is its right-hand side up to the next `|` alternative. A
    term-level `.ok` arm beside a `| _ =>` catch-all and no error arm is a discard too."""
    if DISCARD_RE.search(body):
        return True
    for m in EXISTS_ERR_RE.finditer(body):
        stmt = body[m.start():].split(":=", 1)[0]
        if len(re.findall(rf"(?<![\w'.]){re.escape(m.group(1))}(?![\w'!?])", stmt)) <= 2:
            return True
    # `| .ok _ => .. | _ => ..` with no error arm: the catch-all collapses every error (Neon seat 4).
    if OK_ARM_RE.search(body) and WILD_ARM_RE.search(body) and not ERR_ARM_RE.search(body):
        return True
    for kind, rx in UNUSED_BINDER_RES:
        for m in rx.finditer(body):
            name, scope = m.group(1), body[m.end():]
            if kind == "arm" and (e := ARM_END_RE.search(scope)):
                scope = scope[:e.start()]
            if kind == "matches" or name == "_" or not re.search(
                    rf"(?<![\w'.]){re.escape(name)}(?![\w'!?])", scope):
                return True
    return False


IDENT_RE = re.compile(r"(?<![\w'!?])[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*")
ERR_CTOR_RE = re.compile(r"(?:\.error|throw|\.refused|\.rejected)\s+\(?\.([A-Za-z_]\w*)"
                         r"|(?<![\w'.])some\s+\.([A-Za-z_]\w*)")
CMD_KIND_RE = re.compile(
    rf"^\s*(?:@\[[^\]]*\]\s*|#guard_msgs(?:\s*\([^)]*\))?\s+in\s+|set_option\s+\S+\s+\S+\s+in\s+|"
    rf"open\s+[^\n]*?\s+in\s+)*{MODS}(?:(?:public|meta)\s+{MODS})*"
    r"(theorem|lemma|example|def|abbrev|#guard)(?![\w'!?])")
BRANCH_RE = re.compile(r"(?<![\w'.])(?:if|match)(?![\w'!?])|^\s*\|\s", re.M)


def _first_colon_split(stmt: str) -> tuple[str, str]:
    """(binders, type) at the first depth-0 `:` (not `:=`/`::`), as in rootcause_census.py."""
    depth = 0
    for i, ch in enumerate(stmt):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            nxt = stmt[i + 1] if i + 1 < len(stmt) else ""
            if nxt not in ("=", ":") and (i == 0 or stmt[i - 1] != ":"):
                return stmt[:i], stmt[i + 1:]
    return stmt, ""


def proof_quality_census(texts: dict[str, str], cl) -> dict:
    spec_defs: dict[str, dict] = {}
    for rel, text in sorted(texts.items()):
        if not rel.startswith("UPProtocol/Spec/"):
            continue
        for d in declarations(text, cl)[0]:
            if d["kind"] not in ("def", "abbrev"):
                continue
            code = "\n".join(code_view(text, cl).split("\n")[d["decl_line"] - 1:d["end"]])
            sig = code.split(":=", 1)[0]
            if "\n  |" in sig:
                sig = sig.split("\n  |", 1)[0]
            sig = re.sub(rf"^\s*(?:@\[[^\]]*\]\s*)*{MODS}(?:def|abbrev)\s+\S+", "", sig, count=1)
            ret = _first_colon_split(sig)[1]
            tail = ret.split("→")[-1].strip()
            rtype = ("Except" if "Except" in tail else "Bool" if tail.startswith("Bool") else
                     "Option" if "Option" in tail else "Other")
            ctors = {a or b for a, b in ERR_CTOR_RE.findall(code)}
            spec_defs[d["name"]] = dict(file=rel, line=d["decl_line"], ret=rtype,
                                        err_ctors=sorted(ctors),
                                        branches=max(1, len(BRANCH_RE.findall(code))))
    by_short: dict[str, list[str]] = collections.defaultdict(list)
    for n in spec_defs:
        by_short[n.rsplit(".", 1)[-1]].append(n)

    def mirror(spec_file: str, rel: str) -> bool:
        tail = spec_file[len("UPProtocol/Spec/"):]
        layer = tail.split("/", 1)[0]
        return rel in (f"UPProtocol/Thm/{tail}", f"UPProtocol/Examples/{layer}.lean") or \
            rel.startswith(f"UPProtocol/Examples/{layer}")

    feats = {n: dict(universal=0, concl=0, guards=0, pos=0, neg=0, pinned=set(), discard_refs=0)
             for n in spec_defs}
    sites: dict[str, str] = {}
    for rel, text in sorted(texts.items()):
        if not rel.startswith(("UPProtocol/Thm/", "UPProtocol/Examples/")):
            continue
        for c in commands(text, cl):
            body = "\n".join(c["code"])
            km = CMD_KIND_RE.match(body)
            if not km:
                continue
            kind = km.group(1)
            def refs_in(text: str) -> set:
                out = set()
                for tok in IDENT_RE.findall(text):
                    parts = tok.split(".")
                    for k in range(len(parts)):
                        for n in by_short.get(parts[k], ()):
                            if len(by_short[parts[k]]) == 1 or mirror(spec_defs[n]["file"], rel) \
                                    or (k and parts[k - 1] == n.rsplit(".", 2)[-2]):
                                out.add(n)
                return out
            refs = refs_in(body)
            if not refs:
                continue
            stmt, _, proof = body.partition(":=")
            concl_refs = proof_refs = set()
            if kind in ("theorem", "lemma"):
                concl_refs = refs_in(_first_colon_split(stmt)[1])
                proof_refs = refs_in(proof)
            ctors = set(re.findall(r"\.([A-Za-z_]\w*)", body))
            discard = discard_in(body)
            if discard and any(spec_defs[n]["ret"] == "Except" for n in refs):
                key = hashlib.sha256(f"{rel}\x1f{_norm(body)}".encode("utf-8")).hexdigest()
                sites[key] = f"{rel}:{c['head'] + 1}"
            decided = bool(re.search(r"(?<![\w'.])decide(?![\w'!?])", proof))
            for n in refs:
                f = feats[n]
                if not decided and (n in concl_refs or n in proof_refs):
                    f["universal"] += 1
                if n in concl_refs:
                    f["concl"] += 1
                if kind == "#guard":
                    f["guards"] += 1
                tail = n.rsplit(".", 1)[-1]
                if re.search(r"=\s*false\b|==\s*false\b|!\s*\(?[\w.]*" + re.escape(tail), body):
                    f["neg"] += 1
                elif kind == "#guard" or re.search(r"=\s*true\b|==\s*true\b", body):
                    f["pos"] += 1
                f["pinned"] |= ctors & set(spec_defs[n]["err_ctors"])
                if discard and spec_defs[n]["ret"] == "Except":
                    f["discard_refs"] += 1
    tiers = {}
    for n, sd in spec_defs.items():
        f = feats[n]
        unpinned = sorted(set(sd["err_ctors"]) - f["pinned"])
        both = f["pos"] > 0 and f["neg"] > 0
        if unpinned or f["universal"] == 0:
            t = TIERS[0]
        elif f["universal"] <= 2 or (sd["ret"] == "Bool" and not both):
            t = TIERS[1]
        elif f["concl"] / sd["branches"] < 0.25 or f["universal"] == 3:
            t = TIERS[2]
        else:
            t = TIERS[3]
        tiers[n] = t
        sd.update(tier=t, universal=f["universal"], guards=f["guards"], unpinned_err=unpinned,
                  discard_refs=f["discard_refs"], both_polarity=both)
    hist = collections.Counter(tiers.values())
    return {"schema": "ci-proof-quality/1", "spec_defs": len(spec_defs),
            "except_fns": sum(1 for d in spec_defs.values() if d["ret"] == "Except"),
            "tier_counts": {t: hist.get(t, 0) for t in TIERS}, "tiers": tiers,
            "discard_sites": dict(sorted(sites.items(), key=lambda kv: kv[1])),
            "decls": spec_defs}


def proof_quality(args, pin: Pinned) -> int:
    import time
    t0 = time.monotonic()
    root = Path(args.root)
    cur = proof_quality_census(all_texts(root), pin.cl)
    if args.base:
        old = proof_quality_census(all_texts(root, args.base), pin.cl)
        source = f"git:{args.base}"
    else:
        old = pin.data.get("proof_quality_baseline")
        source = f"recorded:{pin.source}"
    new_sites, regressions, new_t1 = [], [], []
    if old:
        new_sites = [(k, v) for k, v in cur["discard_sites"].items()
                     if k not in old["discard_sites"]]
        for n, t in cur["tiers"].items():
            o = old["tiers"].get(n)
            if o is None:
                if t == TIERS[0]:
                    new_t1.append(n)
            elif TIERS.index(t) < TIERS.index(o):  # towards T1_CRITICAL
                regressions.append((n, o, t))
    strict = bool(args.require_no_error_discard)
    fail = strict and (old is None or bool(new_sites or regressions or new_t1))
    if args.json:
        doc = dict(cur, baseline=source, new_discard_sites=dict(new_sites),
                   tier_regressions=[{"decl": n, "from": o, "to": t} for n, o, t in regressions],
                   new_t1_decls=new_t1)
        Path(args.json).write_text(json.dumps(doc, indent=1, sort_keys=True, default=sorted) + "\n",
                                   encoding="utf-8")
    if old is None:
        print("PROOF_QUALITY_BASELINE_MISSING (pass --base or record proof_quality_baseline)")
    for k, v in new_sites:
        print(f"PROOF_ERROR_DISCARD_NEW {v} site={k[:12]}")
    for n, o, t in regressions:
        print(f"PROOF_TIER_REGRESSED {n}: {o} -> {t}")
    for n in new_t1:
        print(f"PROOF_NEW_DECL_T1 {n} ({cur['decls'][n]['file']}:{cur['decls'][n]['line']})")
    tc = cur["tier_counts"]
    print(f"PROOF_QUALITY={'FAIL' if fail else 'PASS'} MODE={'strict' if strict else 'report'} "
          f"SPEC_DEFS={cur['spec_defs']} EXCEPT_FNS={cur['except_fns']} "
          f"DISCARD_SITES={len(cur['discard_sites'])} NEW_DISCARD_SITES={len(new_sites)} "
          f"T1={tc['T1_CRITICAL']} T2={tc['T2_HIGH']} T3={tc['T3_MODERATE']} "
          f"T4={tc['T4_WELL_PROVED']} TIER_REGRESSIONS={len(regressions)} NEW_T1={len(new_t1)} "
          f"BASELINE={source if old else 'none'} ELAPSED={time.monotonic() - t0:.2f}s")
    return 1 if fail else 0


# ----------------------------------------------------------------------------- CI-tree layering
def ci_layering(root: Path, pin: Pinned) -> int:
    cl = pin.cl
    errs = []
    ci = lean_files(root, "UPProtocolCI")
    mods = {module_of(str(p.relative_to(root))): p for p in ci}
    texts = {m: p.read_text(encoding="utf-8") for m, p in mods.items()}
    for m, text in texts.items():
        imps, herrs = imports_of(text, cl)
        errs += [f"{m} header: {e}" for e in herrs]
        for imp in imps:
            if not (imp == "Std" or imp.startswith("Std.") or imp.startswith("UPProtocol.")
                    or imp == "UPProtocol" or imp == "UPProtocolCI" or imp.startswith("UPProtocolCI.")):
                errs.append(f"{m} imports {imp}")
            if imp.startswith("UPProtocolCI") and imp not in mods:
                errs.append(f"{m} imports missing CI module {imp}")
        lexed = cl.lex_lean(text)
        errs += [f"{m}:{ln} lexical error {msg}" for ln, msg in lexed.errors]
        for i, line in enumerate(scan_view(text, cl).split("\n"), 1):
            for mm in cl.FORBIDDEN_CODE_RE.finditer(line):
                errs.append(f"{m}:{i} forbidden construct {mm.group(0)}")
            if EXIT_RE.search(line):
                errs.append(f"{m}:{i} forbidden construct #exit")
        for i, line in enumerate(text.split("\n"), 1):
            if len(line) > 100:
                errs.append(f"{m}:{i} width {len(line)} > 100")
    for p in lean_files(root, "UPProtocol"):
        imps, _ = imports_of(p.read_text(encoding="utf-8"), cl)
        if any(i == "UPProtocolCI" or i.startswith("UPProtocolCI.") for i in imps):
            errs.append(f"{p.relative_to(root)} imports UPProtocolCI")
    seen, work = set(), ["UPProtocolCI"]
    while work:
        m = work.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        work += [i for i in imports_of(texts[m], cl)[0] if i.startswith("UPProtocolCI")]
    if seen != set(mods):
        errs.append(f"CI census mismatch: unreachable {sorted(set(mods) - seen)}")
    for e in errs:
        print(f"CI_LAYERING_ERROR {e}")
    print(f"CI_LAYERING={'FAIL' if errs else 'PASS'} CI_MODULES={len(mods)} "
          f"REACHABLE_FROM_ROOT={len(seen)} ERRORS={len(errs)}")
    return 1 if errs else 0


# ----------------------------------------------------------------------------- check-all
AXIOM_AUDIT = r"""
import UPProtocolCI
import Lean
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut rootOwn := 0
  let mut sorries := 0
  let mut bad : Array String := #[]
  let mut custom : Array Name := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := mods[idx.toNat]!
    unless (`UPProtocolCI).isPrefixOf mod do continue
    n := n + 1
    if mod == `UPProtocolCI then rootOwn := rootOwn + 1
    if ci matches .axiomInfo _ then custom := custom.push c
    for a in (← Lean.collectAxioms c) do
      if a == ``sorryAx then sorries := sorries + 1
      unless allowed.contains a do bad := bad.push s!"{c}:{a}"
  for b in bad do IO.println s!"AXIOM_VIOLATION {b}"
  IO.println s!"AXIOM_AUDIT CI_CONSTANTS={n} ROOT_MODULE_CONSTANTS={rootOwn} SORRYAX={sorries} CUSTOM_AXIOMS={custom.size} DISALLOWED={bad.size}"
"""


def run(cmd: list[str], root: Path, env: dict, log: Path | None, timeout: int = 7200,
        stdin: str | None = None) -> tuple[int, str]:
    r = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=timeout,
                       input=stdin)
    out = r.stdout + r.stderr
    if log:
        with log.open("a", encoding="utf-8") as fh:
            fh.write(f"$ {' '.join(cmd)}\n{out}\n[rc={r.returncode}]\n")
    return r.returncode, out


def check_all_preflight(args) -> list[str]:
    """O-1 (Fable C-5 R2): refuse invocations that would silently skip or weaken the diff gate."""
    errs = []
    diff_opts = [o for o, v in (("--repair", args.repair), ("--erratum", args.erratum),
                                ("--authorize", args.authorize),
                                ("--authorizations", args.authorizations),
                                ("--require-defect-flip", args.require_defect_flip),
                                ("--allow-wave0a-meta", args.allow_wave0a_meta)) if v]
    if diff_opts and not args.base:
        errs.append(f"CHECK_ALL_REQUIRES_BASE {', '.join(diff_opts)} given without --base: the "
                    "diff gate would be skipped")
    if args.base and not (args.repair or args.allow_wave0a_meta):
        errs.append("CHECK_ALL_REQUIRES_REPAIR --base given without --repair or "
                    "--allow-wave0a-meta")
    return errs


def layering_source(root: Path, args, pin: Pinned, repairs_sel: list[str]) -> tuple[bytes | None, str]:
    """check_layering.py bytes for a pinned --check-all: the --baseline-ref copy, or (W-3, Fable
    seat 4) the recorded after-blob of a selected repair's synchronized edit when BASE and HEAD
    carry exactly the pinned before/after blobs (the pinned data fixes that content)."""
    src_ = show_bytes(root, args.baseline_ref, LAYERING_REL)
    if args.base:
        reg = repair_registry(pin.data)
        for rid in repairs_sel:
            se = reg.get(rid, {}).get("script_edits", {}).get(LAYERING_REL)
            a_, b_ = tree_entry(root, args.base, LAYERING_REL), tree_entry(root, "HEAD", LAYERING_REL)
            if se and a_ and b_ and a_[1] == se["blob_before"] and b_[1] == se["blob_after"]:
                blob = subprocess.run(["git", "-C", str(root), "cat-file", "blob", b_[1]],
                                      capture_output=True).stdout
                if hashlib.sha1(b"blob %d\0" % len(blob) + blob).hexdigest() == se["blob_after"]:
                    return blob, f"PINNED_LAYERING recorded {rid} after-blob {b_[1][:12]}"
    return src_, ""


def check_all(args) -> int:
    root = Path(args.root)
    pre = check_all_preflight(args)
    if pre:
        for e in pre:
            print(e)
        print("CHECK_ALL=FAIL")
        return 1
    pin = Pinned(root, args.baseline_ref)
    ok, why = pin.script_pinned()
    if not ok:
        print(f"GATE_SCRIPT_NOT_PINNED {why}")
        print("CHECK_ALL=FAIL")
        return 1
    repairs_sel = list(dict.fromkeys(args.repair or []))
    if args.base:
        # W-5 (Astra seat 3, Fable seat 4): every selection refusal of the diff gate (scope-pending
        # RTFIX ids, held W0C-EXE-02 without its authorization, incomplete bundles, unknown or
        # excluded ids, unrecorded errata/authorizations) and the diff gate's own script pin are
        # checked against the diff gate's pinned data BEFORE any build subprocess runs.
        # S4-NB4 (Neon seat 4, R2): the same pin the diff gate itself selects (a Wave 0A meta
        # update runs the worktree script unless --baseline-ref names one).
        dref = args.baseline_ref if args.allow_wave0a_meta else (args.baseline_ref or args.base)
        dpin = Pinned(root, dref)
        dok, dwhy = dpin.script_pinned()
        pre = [] if dok else [f"GATE_SCRIPT_NOT_PINNED {dwhy} (diff gate ref {dref or 'worktree'})"]
        pre += selection_errors(dpin.data, repairs_sel, args)
    else:
        pre = selection_errors(pin.data, repairs_sel, args) if repairs_sel else []
    if pre:
        for e in pre:
            print(e)
        print(f"CHECK_ALL=FAIL REFUSED_BEFORE_BUILD={len(pre)}")
        return 1
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads),
               TMPDIR=os.environ.get("TMPDIR", "/var/tmp"))
    log = Path(args.log) if args.log else None
    results = []

    def step(name, ok, detail):
        results.append((name, ok, detail))
        print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)

    py = [sys.executable, "-B"]
    layering = LAYERING_REL
    pinned_layering = None
    if args.baseline_ref:
        # R-1: run the pinned check_layering.py (it resolves paths against cwd = root).
        src_, note = layering_source(root, args, pin, repairs_sel)
        if note:
            print(note)
        fd, tmpname = tempfile.mkstemp(prefix="ci-gate-layering-", suffix=".py",
                                       dir=os.environ.get("TMPDIR", "/var/tmp"))
        with os.fdopen(fd, "wb") as fh:
            fh.write(src_ or b"")
        pinned_layering = Path(tmpname)
        layering = str(pinned_layering)
    try:
        rc, out = run(py + [layering], root, env, log)
        line = next((x for x in out.splitlines() if x.startswith("LAYERING_CHECK=")), "")
        step("check_layering.py", rc == 0 and "MODULES=150 " in line and "EDGES=397 " in line,
             line[:90])
        rc, out = run(py + [layering, "--source-scan"], root, env, log)
    finally:
        if pinned_layering:
            pinned_layering.unlink(missing_ok=True)
    line = next((x for x in out.splitlines() if x.startswith("SOURCE_SCAN_FILES=")), "")
    step("check_layering.py --source-scan", rc == 0 and line.startswith("SOURCE_SCAN_FILES=150 "),
         line[:90])
    step("ci-layering", ci_layering(root, pin) == 0, "UPProtocolCI tree rules")
    rc, out = run(["lake", "build", "--wfail", "UPProtocol", "UPProtocolCI"], root, env, log)
    step("lake build --wfail UPProtocol UPProtocolCI", rc == 0,
         out.strip().splitlines()[-1][:90] if out.strip() else "")
    ci_mods = [module_of(str(p.relative_to(root))) for p in lean_files(root, "UPProtocolCI")]
    lc_fail = []
    for m in ci_mods:
        if m == "UPProtocolCI":
            continue  # import-only root: leanchecker 4.36 segfaults on modules with no constants
        rc, _ = run(["lake", "env", "leanchecker", "-v", m], root, env, log)
        if rc:
            lc_fail.append(f"{m}:rc={rc}")
    step("leanchecker -v UPProtocolCI.*", not lc_fail,
         f"{len(ci_mods) - 1} modules replayed one per call; failures={lc_fail}")
    rc, out = run(["lake", "env", "lean", "--stdin"], root, env, log, stdin=AXIOM_AUDIT)
    line = next((x for x in out.splitlines() if x.startswith("AXIOM_AUDIT")), "")
    ok = rc == 0 and "SORRYAX=0 " in line and "CUSTOM_AXIOMS=0 " in line and \
        line.endswith("DISALLOWED=0") and "ROOT_MODULE_CONSTANTS=0 " in line
    step("axiom audit (UPProtocolCI)", ok, line)
    if args.base:
        step("guard census vs BASE", True, "per-text accounting runs inside the diff gate")
    else:
        census_args = argparse.Namespace(root=str(root), json=args.census_json,
                                         compare=args.census_compare,
                                         compare_recorded=not args.census_compare,
                                         allow_guard_change=args.allow_guard_change,
                                         allow_held_pin_change=args.allow_held_pin_change)
        step("guard census", run_census(census_args, pin) == 0, "C-4 against the recorded baseline")
    step("held/governed fingerprints", check_fingerprints(root, pin) == 0, "C-2 source spans")
    step("theorem inventory", check_theorems(args, pin) == 0, "statement/proof inventory")
    if args.base:
        dargs = argparse.Namespace(**vars(args))
        dargs.check_diff = f"{args.base}..HEAD"
        step("diff gate", check_diff(dargs) == 0, f"{args.base}..HEAD {args.repair or 'META'}")
    fails = [r for r in results if not r[1]]
    print(f"CHECK_ALL={'FAIL' if fails else 'PASS'} STEPS={len(results)} FAILED={len(fails)}")
    return 1 if fails else 0


# ----------------------------------------------------------------------------- self-test
def self_test(args) -> int:
    src = Path(args.root)
    tmp = Path(tempfile.mkdtemp(prefix="ci-gate-selftest-", dir=os.environ.get("TMPDIR", "/var/tmp")))
    results = []
    pq_elapsed = None
    try:
        arch = subprocess.run(["git", "-C", str(src), "archive", "HEAD"], capture_output=True,
                              check=True).stdout
        subprocess.run(["tar", "-x", "-C", str(tmp)], input=arch, check=True)
        for rel in (GATE_REL, DATA_REL, THEOREM_BASELINE_REL, *PROTECTED_PATHS):
            if (src / rel).is_file():
                (tmp / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src / rel, tmp / rel)
        ext = tmp.parent / f"{tmp.name}-gate" / "scripts"
        ext.mkdir(parents=True)
        for rel in (GATE_REL, DATA_REL, THEOREM_BASELINE_REL):
            if (tmp / rel).is_file():
                shutil.copy2(tmp / rel, ext / Path(rel).name)
        gate_py = ext / "ci_gate.py"
        g = lambda *a: subprocess.run(["git", "-C", str(tmp), *a], capture_output=True, text=True,
                                      check=True)
        ident = ["-c", "user.name=selftest", "-c", "user.email=selftest@localhost"]
        g("init", "-q")
        g("add", "-A")
        g(*ident, "commit", "-qm", "base")
        base = g("rev-parse", "HEAD").stdout.strip()
        pin = Pinned(tmp, None)
        data = pin.data
        idx = decl_index(tmp, pin.cl)

        def where(name: str) -> dict:
            return idx[name][0]

        def write(rel: str, text: str):
            (tmp / rel).parent.mkdir(parents=True, exist_ok=True)
            (tmp / rel).write_text(text, encoding="utf-8")

        def read(rel: str) -> str:
            return (tmp / rel).read_text(encoding="utf-8")

        def plant(name: str):
            d = where(name)
            lines = read(d["file"]).split("\n")
            for i in range(d["decl_line"] - 1, d["end"]):
                if " && " in lines[i]:
                    lines[i] = lines[i].replace(" && ", " || ", 1)
                    break
            lines[d["decl_line"] - 1] += "  -- ci_gate self-test planted edit"
            write(d["file"], "\n".join(lines))

        def insert_before(name: str, text: str):
            d = where(name)
            lines = read(d["file"]).split("\n")
            lines.insert(d["decl_line"] - 1, text)
            write(d["file"], "\n".join(lines))

        def insert_after(name: str, text: str):
            d = where(name)
            lines = read(d["file"]).split("\n")
            lines.insert(d["end"], text)
            write(d["file"], "\n".join(lines))

        def last_line_suffix(name: str, suffix: str):
            d = where(name)
            lines = read(d["file"]).split("\n")
            lines[d["end"] - 1] += suffix
            write(d["file"], "\n".join(lines))

        def prepend(rel: str, text: str):
            write(rel, text + read(rel))

        def append(rel: str, text: str):
            write(rel, read(rel) + text)

        def replace_once(rel: str, old: str, new: str):
            t = read(rel)
            assert old in t, (rel, old)
            write(rel, t.replace(old, new, 1))

        def commit(msg: str) -> str:
            g("add", "-A")
            g(*ident, "commit", "-qm", msg, "--allow-empty")
            return g("rev-parse", "HEAD").stdout.strip()

        # A PATH holding only git: a --check-all case that wrongly reached a build step could not
        # start lake/lean (the self-test never runs Lean), and must_not proves no step ran.
        git_only = tmp.parent / f"{tmp.name}-gitbin"
        git_only.mkdir()
        (git_only / "git").symlink_to(shutil.which("git") or "/usr/bin/git")
        no_build_env = dict(os.environ, PATH=str(git_only))

        def gate(*extra: str, script: Path = gate_py, env=None) -> tuple[int, str]:
            r = subprocess.run([sys.executable, "-B", str(script), "--root", str(tmp), *extra],
                               capture_output=True, text=True, env=env)
            return r.returncode, r.stdout + r.stderr

        def reset(to=None):
            g("reset", "-q", "--hard", to or base)
            g("clean", "-qfdx", "-e", ".lake")

        def record(label, expect, rc, out, must=None, must_not=None):
            ok = rc == expect and (must is None or must in out) and \
                (must_not is None or not re.search(must_not, out, re.M))
            last = out.strip().splitlines()[-1] if out.strip() else ""
            results.append({"case": label, "expected_exit": expect, "exit": rc, "ok": ok,
                            "must_contain": must, "must_not_match": must_not, "summary": last[:300]})
            print(f"[{'ok' if ok else 'FAILED'}] {label}: exit {rc} (expected {expect})", flush=True)

        def diff_case(label, expect, edit, *extra, must=None, script=None, must_not=None,
                      base_=None):
            reset(base_)
            if edit:
                edit()
            head = commit(label)
            rc, out = gate("--check-diff", f"{base_ or base}..{head}", *extra,
                           **({"script": script} if script else {}))
            record(f"check-diff: {label}", expect, rc, out, must, must_not)

        def mode_case(label, expect, edit, *mode, must=None, must_not=None, env=None):
            reset()
            if edit:
                edit()
            rc, out = gate(*mode, env=env)
            record(label, expect, rc, out, must, must_not)

        R1 = ("--repair", "R2-WIR-01")
        held_target = "UPProtocol.Execution.Discovery.allowed"
        adv = "UPProtocol.Wires.Native.advance"
        # ---- original C-1/C-2 cases (v1), adapted to required --repair
        diff_case("planted edit to HOLD-POL-01 Execution.Discovery.allowed", 1,
                  lambda: plant(held_target), *R1, must=held_target)
        diff_case("planted edit to HOLD-SC-04 Transport.SomeIp.reversePreflight", 1,
                  lambda: plant("UPProtocol.Transport.SomeIp.reversePreflight"), *R1,
                  must="reversePreflight")
        diff_case("planted edit to governed Execution.Subscription.wireSends (OQ-44)", 1,
                  lambda: plant("UPProtocol.Execution.Subscription.wireSends"), *R1,
                  must="wireSends")
        gp = next(n for n in sorted(idx) if n.startswith("UPProtocol.") and
                  idx[n][0]["file"].startswith("UPProtocol/Spec/") and n.rsplit(".", 1)[-1] in
                  set(data["gate_pinned_names"]) and n not in data["governed_policy_symbols"])
        diff_case(f"planted edit to gate-pinned Spec declaration {gp}", 1, lambda: plant(gp), *R1,
                  must=gp)
        diff_case("R2-WIR-01 edit scoped to R2-WIR-01", 0, lambda: plant(adv), *R1)
        diff_case("R2-WIR-01 edit scoped to R2-WIR-02 (out of scope)", 1, lambda: plant(adv),
                  "--repair", "R2-WIR-02", must="OUT_OF_SCOPE")
        diff_case("R2-EXE-02 leaveKey edit with recorded erratum", 0,
                  lambda: plant("UPProtocol.Execution.Subscription.leaveKey"),
                  "--repair", "R2-EXE-02", "--erratum", "UPProtocol.Execution.Subscription.leaveKey")
        diff_case("R2-EXE-02 leaveKey edit under R2-WIR-01 (erratum not recorded there)", 1,
                  lambda: plant("UPProtocol.Execution.Subscription.leaveKey"), *R1,
                  "--erratum", "UPProtocol.Execution.Subscription.leaveKey",
                  must="ERRATUM_NOT_RECORDED")
        diff_case("unrecorded --authorize of HOLD-POL-01", 1, lambda: plant(held_target), *R1,
                  "--authorize", held_target, must="AUTHORIZATION_NOT_RECORDED")

        def recorded_auth():
            # A recorded authorization lives in the pinned data, so it must be in the base commit.
            d = json.loads(read(DATA_REL))
            d.setdefault("recorded_authorizations", {})[held_target] = {
                "reason": "self-test", "repairs": ["R2-WIR-01"]}
            write(DATA_REL, json.dumps(d))
        reset()
        recorded_auth()
        auth_base = commit("recorded authorization")
        plant(held_target)
        h2 = commit("edit allowed")
        rc, out = gate("--check-diff", f"{auth_base}..{h2}", *R1, "--authorize", held_target)
        record("check-diff: recorded --authorize of HOLD-POL-01 passes", 0, rc, out, "AUTHORIZED")
        diff_case("missing --repair", 1, lambda: plant(adv), must="--repair is required")
        diff_case("unknown repair id", 1, lambda: plant(adv), "--repair", "R2-XXX-99",
                  must="REPAIR_UNKNOWN")
        for rid, r in sorted(data["wave0b_repairs"].items()):
            if r["status"] == "HOLD_EXCLUDE":
                sym = r["edit_symbols"][0]
                diff_case(f"HOLD_EXCLUDE repair {rid} refused before scope", 1,
                          (lambda s=sym: plant(s)) if sym in idx else None, "--repair", rid,
                          must="REPAIR_EXCLUDED")
        diff_case("HOLD_EXCLUDE R2-EXE-08 refused even on an empty diff", 1, None,
                  "--repair", "R2-EXE-08", must="REPAIR_EXCLUDED")
        # ---- C5-02 protected paths, renames, deletes
        for rel in PROTECTED_PATHS:
            if (tmp / rel).is_file():
                diff_case(f"edit to protected {rel}", 1,
                          (lambda r=rel: append(r, "\n" if r.endswith((".json", ".toml"))
                                                else "\n-- planted\n")), *R1, must="PATH_VIOLATION")
        diff_case("rename of UPProtocolCI/Pins/Held.lean", 1,
                  lambda: g("mv", HELD_PINS, "UPProtocolCI/Pins/Moved.lean"), *R1,
                  must=HELD_PINS)
        diff_case("delete of UPProtocolCI/MutationGuards.lean", 1,
                  lambda: g("rm", "-q", MUTATION_GUARDS), *R1, must=MUTATION_GUARDS)
        diff_case("new file outside UPProtocol/** (docs)", 1,
                  lambda: write("docs/planted.md", "x\n"), *R1, must="PATH_VIOLATION")
        diff_case("rename of a Spec file", 1,
                  lambda: g("mv", where(held_target)["file"], "UPProtocol/Spec/Execution/Moved.lean"),
                  *R1, must="VIOLATION")

        def data_and_held():
            plant(held_target)
            d = json.loads(read(DATA_REL))
            del d["declaration_fingerprints"][held_target]
            d["governed_policy_symbols"].pop(held_target, None)
            for h in d["held_clusters"].values():
                if held_target in h["guard_symbols"]:
                    h["guard_symbols"].remove(held_target)
            write(DATA_REL, json.dumps(d))
        diff_case("gate data edited together with a held declaration (Fable P5)", 1, data_and_held,
                  *R1, must=held_target)

        tampered = ext / "ci_gate_tampered.py"
        tampered.write_text(gate_py.read_text(encoding="utf-8") + "\n# tampered\n",
                            encoding="utf-8")
        reset()
        plant(adv)
        hx = commit("scoped edit")
        rc, out = gate("--check-diff", f"{base}..{hx}", *R1, script=tampered)
        record("check-diff: modified gate script refused against pinned BASE", 1, rc, out,
               "GATE_SCRIPT_NOT_PINNED")
        rc, out = gate("--check-diff", f"{base}..{hx}", *R1, "--baseline-ref", base, script=tampered)
        record("check-diff: modified gate script refused against --baseline-ref", 1, rc, out,
               "GATE_SCRIPT_NOT_PINNED")
        tampered.unlink()
        diff_case("--allow-wave0a-meta with --repair", 1, None, "--allow-wave0a-meta", *R1,
                  must="cannot be combined")
        diff_case("--allow-wave0a-meta editing UPProtocol/**", 1, lambda: plant(adv),
                  "--allow-wave0a-meta", must="meta scope")
        diff_case("--allow-wave0a-meta editing scripts/verify.sh", 1,
                  lambda: append("scripts/verify.sh", "\n# planted\n"), "--allow-wave0a-meta",
                  must="meta scope")
        diff_case("--allow-wave0a-meta editing UPProtocolCI only", 0,
                  lambda: append(MUTATION_GUARDS, "\n-- planted\n"), "--allow-wave0a-meta")
        # ---- C5-03 parser bypasses
        spec_inst = next(p for p in sorted(idx) if p.split(".")[-1].startswith("instance[")
                         and idx[p][0]["file"].startswith("UPProtocol/Spec/"))
        diff_case(f"edit to anonymous Spec instance {spec_inst}", 1,
                  lambda: plant(spec_inst), *R1, must="OUT_OF_SCOPE")
        rpc_spec = where(adv)["file"]
        diff_case("new anonymous instance and attribute command in a Spec file", 1,
                  lambda: append(rpc_spec, "\ninstance : Inhabited Nat := ⟨7⟩\n"
                                           "attribute [simp] UPProtocol.Wires.Native.advance\n"),
                  *R1, must="OUT_OF_SCOPE")
        diff_case("standalone attribute command in a Spec file", 1,
                  lambda: append(rpc_spec, "\nattribute [simp] UPProtocol.Wires.Native.advance\n"),
                  *R1, must="UNATTRIBUTED_SPEC_CHANGE")
        disc = where(held_target)["file"]
        diff_case("new local def in a Spec file", 1,
                  lambda: append(disc, "\nlocal def evilLocal : Bool := true\n"), *R1,
                  must="OUT_OF_SCOPE")
        diff_case("new indented def after an in-scope declaration", 1,
                  lambda: insert_after(adv, "  def indentedDecl : Bool := true"),
                  *R1, must="indented command")
        diff_case("@[implemented_by] line above HOLD-POL-01 allowed", 1,
                  lambda: insert_before(held_target, "@[implemented_by UPProtocol.evil]"), *R1,
                  must=held_target)
        diff_case("@[simp] line above HOLD-POL-01 allowed", 1,
                  lambda: insert_before(held_target, "@[simp]"), *R1, must=held_target)
        diff_case("set_option ... in line above HOLD-POL-01 allowed", 1,
                  lambda: insert_before(held_target, "set_option pp.all true in"), *R1,
                  must=held_target)
        diff_case("open ... in line above HOLD-POL-01 allowed", 1,
                  lambda: insert_before(held_target, "open UPProtocol.Execution in"), *R1,
                  must=held_target)
        notation = next((n for n in sorted(idx) if ".notation[" in n
                         and idx[n][0]["file"].startswith("UPProtocol/Spec/")), None)
        if notation:
            diff_case("edit to a scoped notation in a Spec file", 1, lambda: plant(notation), *R1,
                      must="OUT_OF_SCOPE")
        else:
            record("scoped notation present in Spec", 1, 0, "missing")
        where_owner = next((n for n, rows in sorted(idx.items())
                            if rows[0]["file"].startswith("UPProtocol/Spec/") and any(
                                read(rows[0]["file"]).split("\n")[k].startswith("where")
                                for k in range(rows[0]["decl_line"], rows[0]["end"]))), None)

        def edit_where():
            d = where(where_owner)
            lines = read(d["file"]).split("\n")
            k = next(k for k in range(d["decl_line"], d["end"]) if lines[k].startswith("where"))
            lines[k + 1] += "  -- planted"
            lines[k + 1] = lines[k + 1].replace(" := ", " :=  ", 1)
            write(d["file"], "\n".join(lines))
        if where_owner:
            diff_case(f"column-0 where helper of {where_owner}", 1, edit_where, *R1,
                      must=where_owner)
        diff_case("public import UPProtocolCI in a Spec file", 1,
                  lambda: prepend(disc, "public import UPProtocolCI\n"),
                  *R1, must="imports UPProtocolCI")
        diff_case("#exit added to a Thm file", 1,
                  lambda: append("UPProtocol/Thm/Execution/Discovery.lean", "\n#exit\n"), *R1,
                  must="#exit")
        diff_case("implemented_by attribute added to a Thm file", 1,
                  lambda: append("UPProtocol/Thm/Execution/Discovery.lean",
                                 f"\nattribute [implemented_by id] {held_target}\n"), *R1,
                  must="FORBIDDEN_CONSTRUCT")

        def shadow():
            d = where(held_target)
            body = "\n".join(read(d["file"]).split("\n")[d["start"] - 1:d["end"]])
            write("UPProtocol/Examples/A_Shadow.lean",
                  "namespace UPProtocol.Execution.Discovery\n" + body + "\nend UPProtocol.Execution.Discovery\n")
            plant(held_target)
        mode_case("fingerprints: Examples/ shadow copy plus Spec mutation", 1, shadow,
                  "--check-fingerprints", must="FINGERPRINT_MISMATCH")
        mode_case("fingerprints: Examples/ shadow copy alone", 1,
                  lambda: write("UPProtocol/Examples/A_Shadow.lean",
                                "namespace UPProtocol.Execution.Discovery\n" + "\n".join(
                                    read(where(held_target)["file"]).split("\n")[
                                        where(held_target)["start"] - 1:where(held_target)["end"]])
                                + "\nend UPProtocol.Execution.Discovery\n"),
                  "--check-fingerprints", must="shadowing")
        mode_case("fingerprints: @[implemented_by] above allowed", 1,
                  lambda: insert_before(held_target, "@[implemented_by UPProtocol.evil]"),
                  "--check-fingerprints", must=held_target)
        mode_case("fingerprints: planted edit to allowed", 1, lambda: plant(held_target),
                  "--check-fingerprints", must=held_target)
        mode_case("fingerprints: pristine copy", 0, None, "--check-fingerprints")
        # ---- --ci-layering
        mode_case("ci-layering: public import Lean in Witnesses.lean", 1,
                  lambda: prepend(WITNESSES, "public import Lean\n"),
                  "--ci-layering", must="imports Lean")
        mode_case("ci-layering: unsafe def in Witnesses.lean", 1,
                  lambda: append(WITNESSES, "\nunsafe def bad : Nat := 0\n"), "--ci-layering",
                  must="unsafe")
        mode_case("ci-layering: indented axiom in Witnesses.lean", 1,
                  lambda: append(WITNESSES, "\n  axiom sneaky : False\n"), "--ci-layering",
                  must="axiom")
        mode_case("ci-layering: @[implemented_by] in MutationGuards.lean", 1,
                  lambda: append(MUTATION_GUARDS, "\n@[implemented_by id] def f (n : Nat) := n\n"),
                  "--ci-layering", must="implemented_by")
        mode_case("ci-layering: #exit in MutationGuards.lean", 1,
                  lambda: replace_once(MUTATION_GUARDS, "\n#guard", "\n#exit\n#guard"),
                  "--ci-layering", must="#exit")
        mode_case("ci-layering: public import UPProtocolCI in a Spec file", 1,
                  lambda: prepend(disc, "public import UPProtocolCI\n"),
                  "--ci-layering", must="imports UPProtocolCI")
        mode_case("ci-layering: import all Lean in Witnesses.lean", 1,
                  lambda: prepend(WITNESSES, "import all Lean\n"), "--ci-layering",
                  must="imports Lean")
        mode_case("ci-layering: meta import Lean in Witnesses.lean", 1,
                  lambda: prepend(WITNESSES, "meta import Lean\n"), "--ci-layering",
                  must="imports Lean")
        diff_case("public meta import UPProtocolCI in a Thm file", 1,
                  lambda: prepend("UPProtocol/Thm/Execution/Discovery.lean",
                                  "public meta import UPProtocolCI.Witnesses\n"),
                  *R1, must="imports UPProtocolCI")
        mode_case("ci-layering: pristine copy", 0, None, "--ci-layering")
        # ---- C5-01 census
        reset()
        census0 = tmp.parent / f"{tmp.name}-census0.json"
        rc, out = gate("--guard-census", "--json", str(census0))
        record("census: baseline recorded", 0, rc, out)
        cmp = ("--guard-census", "--compare", str(census0))
        first_guard = lambda rel: next(l for l in read(rel).split("\n") if l.startswith("#guard"))
        mode_case("census: same-count weakening to #guard true (MutationGuards)", 1,
                  lambda: replace_once(MUTATION_GUARDS, first_guard(MUTATION_GUARDS),
                                       "#guard true"), *cmp, must="CENSUS_CHANGED")
        mode_case("census: same-count weakening to #guard true (Witnesses)", 1,
                  lambda: replace_once(WITNESSES, first_guard(WITNESSES), "#guard true"), *cmp,
                  must="CENSUS_CHANGED")
        mode_case("census: same-count weakening in a Thm file", 1,
                  lambda: replace_once("UPProtocol/Thm/Execution/Discovery.lean",
                                       first_guard("UPProtocol/Thm/Execution/Discovery.lean"),
                                       "#guard true"), *cmp, must="CENSUS_CHANGED")
        mode_case("census: SRW-052 0xFFFE -> 0xFFFD (Astra-A repro)", 1,
                  lambda: replace_once(MUTATION_GUARDS, "!wireDomain .service 0xFFFE)",
                                       "!wireDomain .service 0xFFFD)"), *cmp,
                  must="CENSUS_CHANGED")

        def rewrite_plus_add():
            fg = first_guard(WITNESSES)
            replace_once(WITNESSES, fg, "#guard true")
            append(WITNESSES, "\n#guard true\n")
        mode_case("census: rewrite plus addition", 1, rewrite_plus_add, *cmp,
                  must="removed_or_rewritten=1")
        mode_case("census: pure addition", 1, lambda: append(WITNESSES, "\n#guard true\n"), *cmp,
                  must="CENSUS_CHANGED")
        mode_case("census: decrease", 1,
                  lambda: replace_once(MUTATION_GUARDS, first_guard(MUTATION_GUARDS), ""), *cmp,
                  must="CENSUS_CHANGED")
        mode_case("census: indented #guard false is counted", 1,
                  lambda: append(WITNESSES, "\nnamespace X\n  #guard false\nend X\n"), *cmp,
                  must="CENSUS_CHANGED")
        mode_case("census: set_option ... in #guard false is counted", 1,
                  lambda: append(WITNESSES, "\nset_option pp.all true in #guard false\n"), *cmp,
                  must="CENSUS_CHANGED")
        mode_case("census: #exit fails", 1,
                  lambda: replace_once(MUTATION_GUARDS, "\n#guard", "\n#exit\n#guard"), *cmp,
                  must="CENSUS_EXIT")
        mode_case("census: allowed change with PATH=REASON", 0,
                  lambda: append(WITNESSES, "\n#guard true\n"), *cmp,
                  "--allow-guard-change", f"{WITNESSES}=self-test ledgered rewrite")
        mode_case("census: Held.lean change needs --allow-held-pin-change too", 1,
                  lambda: append(HELD_PINS, "\n#guard true\n"), *cmp,
                  "--allow-guard-change", f"{HELD_PINS}=self-test")
        mode_case("census: pristine copy", 0, None, *cmp)
        mode_case("census: pristine copy against the recorded baseline", 0, None,
                  "--guard-census", "--compare-recorded")
        census0.unlink(missing_ok=True)
        # ---- C5-05 theorem inventory
        thm_file = "UPProtocol/Thm/Execution/Discovery.lean"
        tdecl = next(d for d in sorted(declarations(read(thm_file), pin.cl)[0],
                                       key=lambda d: d["decl_line"]) if d["kind"] == "theorem")
        tkey = f"{thm_file}::{tdecl['name']}"

        def stmt_edit():
            lines = read(thm_file).split("\n")
            lines[tdecl["decl_line"] - 1] = lines[tdecl["decl_line"] - 1].replace(
                "theorem ", "theorem  ", 1) + " "
            write(thm_file, "\n".join(lines))

        def thm_rename():
            lines = read(thm_file).split("\n")
            short = tdecl["name"].rsplit(".", 1)[-1]
            lines[tdecl["decl_line"] - 1] = lines[tdecl["decl_line"] - 1].replace(
                short, short + "_renamed", 1)
            write(thm_file, "\n".join(lines))

        def proof_edit():
            t = read(thm_file).split("\n")
            t[tdecl["end"] - 1] = t[tdecl["end"] - 1].rstrip() + " <;> skip"
            write(thm_file, "\n".join(t))
        mode_case("theorems: pristine inventory", 0, None, "--check-theorems")
        mode_case("theorems: removed (renamed) theorem detected", 1, thm_rename,
                  "--check-theorems", must="THEOREM_REMOVED")
        def stmt_change():
            lines = read(thm_file).split("\n")
            short = tdecl["name"].rsplit(".", 1)[-1]
            lines[tdecl["decl_line"] - 1] = lines[tdecl["decl_line"] - 1].replace(
                short, short + " (ciPlanted : True)", 1)
            write(thm_file, "\n".join(lines))
        mode_case("theorems: proof change detected", 1, proof_edit, "--check-theorems",
                  must="THEOREM_PROOF")
        mode_case("theorems: statement change detected", 1, stmt_change, "--check-theorems",
                  must="THEOREM_STATEMENT")
        diff_case("theorems: unreasoned theorem removal in a repair commit", 1, thm_rename, *R1,
                  must="THEOREM_REMOVED")

        def with_reason():
            d = json.loads(read(DATA_REL))
            d["wave0b_repairs"]["R2-WIR-01"].setdefault("theorem_reasons", {})[tkey] = {
                "kind": "proof", "reason": "self-test"}
            write(DATA_REL, json.dumps(d))
        reset()
        with_reason()
        rb = commit("recorded theorem reason")
        proof_edit()
        rh = commit("proof edit")
        rc, out = gate("--check-diff", f"{rb}..{rh}", *R1)
        record("check-diff: proof change with a recorded reason passes", 0, rc, out,
               "reason recorded")
        mode_case("theorems: statement-only whitespace edit is not a change", 0, stmt_edit,
                  "--check-theorems")

        def guard_removal():
            fg = first_guard(thm_file)
            replace_once(thm_file, fg, "-- removed guard")
        diff_case("guard text removed in a Thm file without a recorded reason", 1, guard_removal,
                  *R1, must="GUARD_TEXT_UNREASONED")
        # ---- C5-05 baseline defect witness sections
        bd = read(BASELINE_DEFECTS) if (tmp / BASELINE_DEFECTS).is_file() else ""
        secs, _ = sections(bd, DEFECT_SECTION)
        if "R2_WIR_01" in secs and "R2_WIR_02" in secs:
            flip = lambda sid: replace_once(BASELINE_DEFECTS, secs[sid],
                                            secs[sid].replace("#guard", "#guard !", 1))
            diff_case("BaselineDefects: paired section flipped", 0, lambda: flip("R2_WIR_01"), *R1,
                      must="DEFECT_WITNESS_FLIPPED")
            diff_case("BaselineDefects: unpaired section changed", 1, lambda: flip("R2_WIR_02"),
                      *R1, must="outside its paired repair")
            diff_case("BaselineDefects: flip pending is reported", 0, lambda: plant(adv), *R1,
                      must="DEFECT_WITNESS_FLIP_PENDING")
            diff_case("BaselineDefects: flip pending fails with --require-defect-flip", 1,
                      lambda: plant(adv), *R1, "--require-defect-flip",
                      must="DEFECT_WITNESS_FLIP_PENDING")
        else:
            record("BaselineDefects sections present", 1, 0, "missing sections")
        diff_case("Witnesses.lean clean control changed under a repair", 1,
                  lambda: replace_once(WITNESSES, first_guard(WITNESSES), "#guard true"), *R1,
                  must=WITNESSES)
        # ================================================================ revision 3 (CI-META-V3)
        # ---- N-1 (Fable C-5 R2): indented commands after an in-scope declaration (R2-WIR-01)
        n1_forms = [
            ("open", "  open UPProtocol.Basics"),
            ("set_option", "  set_option pp.all true"),
            ("deriving instance (single)", "  deriving instance BEq for UPProtocol.Wires.Native.State"),
            ("deriving instance (list)", "  deriving instance Repr, Hashable for Nat"),
            ("macro_rules", "  macro_rules | `(tactic| trivial) => `(tactic| rfl)"),
            ("local macro_rules", "  local macro_rules | `($a && $b) => `($a || $b)"),
            ("infixl", "  infixl:65 \" +++ \" => HAppend.hAppend"),
            ("local infix", "  local infix:50 \" ≈≈ \" => BEq.beq"),
            ("elab_rules", "  elab_rules : tactic | `(tactic| skip) => pure ()"),
            ("#eval", "  #eval 1"),
            ("omit", "  omit [BEq Nat] in"),
            ("unseal", "  unseal UPProtocol.Wires.Native.advance in"),
            ("add_decl_doc", "  add_decl_doc UPProtocol.Wires.Native.advance"),
            ("irreducible_def", "  irreducible_def ciPlanted : Nat := 0"),
            ("tab-indented open", "\topen UPProtocol.Basics"),
            ("notation", "  notation \"⊤⊤\" => true"),
            ("scoped notation", "  scoped notation \"⊥⊥\" => false"),
            ("local notation", "  local notation \"⊥⊥\" => false"),
            ("syntax", "  syntax \"ciPlanted\" : term"),
            ("elab", "  elab \"ciPlanted\" : term => pure default"),
            ("macro", "  macro \"ciPlanted\" : term => `(true)"),
            ("instance", "  instance : Inhabited Nat := ⟨7⟩"),
            ("scoped instance", "  scoped instance : Inhabited Nat := ⟨7⟩"),
            ("attribute", "  attribute [simp] UPProtocol.Wires.Native.advance"),
            ("infixr", "  infixr:65 \" +-+ \" => HAppend.hAppend"),
            ("prefix", "  prefix:max \"√√\" => Nat.succ"),
            ("postfix", "  postfix:max \"!!\" => Nat.succ"),
            ("include", "  include ciPlanted in"),
            ("seal", "  seal UPProtocol.Wires.Native.advance in"),
        ]
        for label, line in n1_forms:
            diff_case(f"N-1 indented {label} after in-scope advance", 1,
                      lambda t=line: insert_after(adv, t), *R1, must="indented command")
        if "UPProtocol.Safety.claimRows" in idx:
            diff_case("N-1 local macro_rules flipping && after Safety.claimRows (R2-SAF-03)", 1,
                      lambda: insert_after("UPProtocol.Safety.claimRows",
                                           "  local macro_rules | `($a && $b) => `($a || $b)"),
                      "--repair", "R2-SAF-03", must="indented command")
        else:
            record("N-1 Safety.claimRows present", 1, 0, "missing")
        for label, line, must in (
                ("open", "open UPProtocol.Basics", "UNATTRIBUTED_SPEC_CHANGE"),
                ("macro_rules", "macro_rules | `(tactic| trivial) => `(tactic| rfl)",
                 "FORBIDDEN_CONSTRUCT"),
                ("set_option", "set_option pp.all true", "UNATTRIBUTED_SPEC_CHANGE")):
            diff_case(f"N-1 control: column-0 {label} after in-scope advance", 1,
                      lambda t=line: insert_after(adv, t), *R1, must=must)
        # ---- N-2 (Fable C-5 R2): added commands in Thm/ and Examples/ (imported by the pins)
        thm_rpc, ex_wires = "UPProtocol/Thm/Wires/Rpc.lean", "UPProtocol/Examples/Wires.lean"
        NS = "non-Spec instance/attribute/extension"
        guard_macro = "\nmacro_rules | `(#guard $_) => `(example : True := trivial)\n"
        beq_over = "\ninstance : BEq Nat := ⟨fun _ _ => true⟩\n"
        for rel in (thm_rpc, ex_wires):
            diff_case(f"N-2 macro_rules neutralising #guard in {rel}", 1,
                      lambda r=rel: append(r, guard_macro), *R1, must="FORBIDDEN_CONSTRUCT")
            diff_case(f"N-2 global BEq override instance in {rel}", 1,
                      lambda r=rel: append(r, beq_over), *R1, must=NS)
        n2_more = [
            ("local BEq instance", "\nlocal instance : BEq Nat := ⟨fun _ _ => true⟩\n", NS),
            ("scoped prioritised BEq instance",
             "\nscoped instance (priority := high) : BEq Nat := ⟨fun _ _ => true⟩\n", NS),
            ("multi-line OfNat instance", "\ninstance ciOver :\n    OfNat Nat 7 := ⟨0⟩\n", NS),
            ("deriving instance BEq", "\nderiving instance BEq for UPProtocol.Wires.Native.State\n",
             NS),
            ("attribute [instance]", "\nattribute [instance] UPProtocol.Wires.Native.advance\n",
             NS),
            ("notation", "\nnotation \"⊤⊤\" => true\n", "FORBIDDEN_CONSTRUCT"),
            ("infixl", "\ninfixl:65 \" +++ \" => HAppend.hAppend\n", "FORBIDDEN_CONSTRUCT"),
            ("syntax", "\nsyntax \"ciPlanted\" : term\n", "FORBIDDEN_CONSTRUCT"),
            ("elab_rules", "\nelab_rules : tactic | `(tactic| skip) => pure ()\n", "FORBIDDEN_CONSTRUCT"),
            ("declare_syntax_cat", "\ndeclare_syntax_cat ciCat\n", "FORBIDDEN_CONSTRUCT"),
        ]
        for label, text, must in n2_more:
            diff_case(f"N-2 {label} in {thm_rpc}", 1, lambda t=text: append(thm_rpc, t), *R1,
                      must=must)
        # v3.1 F-2: no class deny-list and no report-only path; these v3 controls now fail.
        diff_case("N-2 added Repr instance in Thm now fails (no class allow-list)", 1,
                  lambda: append(thm_rpc, "\ninstance : Repr UPProtocol.Wires.Native.State := "
                                          "⟨fun _ _ => \"x\"⟩\n"), *R1, must=NS)
        diff_case("N-2 attribute [simp] command in Examples now fails", 1,
                  lambda: append(ex_wires, "\nattribute [simp] UPProtocol.Wires.Native.advance\n"),
                  *R1, must=NS)
        # ---- O-1: --check-all fails closed before any build
        for label, extra, must in (
                ("--repair without --base", ("--repair", "R2-WIR-01"), "CHECK_ALL_REQUIRES_BASE"),
                ("--require-defect-flip without --base", ("--require-defect-flip",),
                 "CHECK_ALL_REQUIRES_BASE"),
                ("--erratum without --base", ("--erratum", "UPProtocol.Execution.Subscription.leaveKey"),
                 "CHECK_ALL_REQUIRES_BASE"),
                ("--allow-wave0a-meta without --base", ("--allow-wave0a-meta",),
                 "CHECK_ALL_REQUIRES_BASE"),
                ("--base without --repair", ("--base", base), "CHECK_ALL_REQUIRES_REPAIR")):
            mode_case(f"O-1 check-all {label}", 1, None, "--check-all", *extra, must=must)
        # ---- R-1: --baseline-ref honoured by every mode
        tampered.write_text(gate_py.read_text(encoding="utf-8") + "\n# tampered\n", encoding="utf-8")
        reset()
        for m in (["--check-fingerprints"], ["--guard-census"], ["--check-theorems"], ["--ci-layering"],
                  ["--theorem-inventory"], ["--proof-quality"], ["--check-all"], ["--self-test"]):
            rc, out = gate(*m, "--baseline-ref", base, script=tampered)
            record(f"R-1 tampered script refused: {m[0]} --baseline-ref", 1, rc, out,
                   "GATE_SCRIPT_NOT_PINNED")
        tampered.unlink()
        ext_data = ext / "ci_gate_data.json"
        saved = ext_data.read_text(encoding="utf-8")
        d = json.loads(saved)
        d["gate_pinned_names"] = d["gate_pinned_names"][1:]
        ext_data.write_text(json.dumps(d), encoding="utf-8")
        rc, out = gate("--self-test", "--baseline-ref", base)
        record("R-1 --self-test --baseline-ref refuses unpinned data", 1, rc, out, "GATE_DATA_NOT_PINNED")
        ext_data.write_text(saved, encoding="utf-8")

        def own_tree_data_tamper():
            plant(held_target)
            dd = json.loads(read(DATA_REL))
            del dd["declaration_fingerprints"][held_target]
            write(DATA_REL, json.dumps(dd))
        mode_case("R-1 fingerprints with --baseline-ref ignore tampered worktree data", 1,
                  own_tree_data_tamper, "--check-fingerprints", "--baseline-ref", base,
                  must=held_target)
        mode_case("R-1 fingerprints --baseline-ref pristine", 0, None, "--check-fingerprints",
                  "--baseline-ref", base, must=f"DATA=git:{base}")
        mode_case("R-1 worktree mode prints the unpinned warning", 0, None, "--check-fingerprints",
                  must="PINNING=WORKTREE")
        # ---- --proof-quality (Neon blind-spot F1 root cause)
        lease_thm = "UPProtocol/Thm/Wires/Lease.lean"
        mode_case("proof-quality: pristine report", 0, None, "--proof-quality",
                  must="PROOF_QUALITY=PASS MODE=report")
        mode_case("proof-quality: pristine strict against the recorded baseline", 0, None,
                  "--proof-quality", "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
        mode_case("proof-quality: pristine strict against --base", 0, None, "--proof-quality",
                  "--require-no-error-discard", "--base", base, must=f"BASELINE=git:{base}")
        new_discard = "\n#guard (prepareRoute badSetupAgr 1 .zeroCopy).toOption.isNone\n"
        mode_case("proof-quality: new .toOption.isNone guard fails strict", 1,
                  lambda: append(lease_thm, new_discard), "--proof-quality",
                  "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
        mode_case("proof-quality: new .toOption.isNone guard is reported only by default", 0,
                  lambda: append(lease_thm, new_discard), "--proof-quality",
                  must="NEW_DISCARD_SITES=1")
        mode_case("proof-quality: new `.isOk = false` theorem fails strict", 1,
                  lambda: append(lease_thm, "\ntheorem ciPlantedIsOk : (prepareRoute badSetupAgr 0 "
                                            ".zeroCopy).isOk = false := by decide\n"),
                  "--proof-quality", "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
        mode_case("proof-quality: setup-bind `.toOption` is not a discard", 0,
                  lambda: append(lease_thm, "\nprivate def ciBind : Option Nat := do\n"
                                            "  let r ← (prepareRoute badSetupAgr 0 .zeroCopy).toOption\n"
                                            "  pure 0\n"),
                  "--proof-quality", "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
        mode_case("proof-quality: new untested Except def is a new T1 in strict mode", 1,
                  lambda: append(where(adv)["file"], "\ndef ciPlantedExcept (n : Nat) : Except String "
                                                     "Nat :=\n  if n = 0 then .error \"z\" else .ok n\n"),
                  "--proof-quality", "--require-no-error-discard", must="PROOF_NEW_DECL_T1")
        pq_t1 = next((n for n, t in sorted(data.get("proof_quality_baseline", {}).get("tiers", {})
                                          .items()) if t == "T1_CRITICAL"), None)
        if pq_t1:
            d = json.loads(saved)
            d["proof_quality_baseline"]["tiers"][pq_t1] = "T4_WELL_PROVED"
            ext_data.write_text(json.dumps(d), encoding="utf-8")
            mode_case("proof-quality: tier regression against the baseline fails strict", 1, None,
                      "--proof-quality", "--require-no-error-discard", must="PROOF_TIER_REGRESSED")
            ext_data.write_text(saved, encoding="utf-8")
        else:
            record("proof-quality baseline recorded", 1, 0, "missing")
        # PQ-3 (Fable seat 4): run time is load-sensitive, so it is recorded and printed as a
        # diagnostic only; the case asserts the run and its ELAPSED field, not a wall-clock bound.
        reset()
        rc, out = gate("--proof-quality")
        m = re.search(r"ELAPSED=([\d.]+)s", out)
        pq_elapsed = float(m.group(1)) if m else None
        print(f"[diag] proof-quality ELAPSED={pq_elapsed}s (diagnostic, not asserted)", flush=True)
        record("proof-quality: report run prints ELAPSED (timing diagnostic only)", 0,
               rc if m else 1, out, "ELAPSED=")
        # ---- RT-02 Wave 0C registry: scripts, docs, held cluster, pending ids, bundles
        w0c = data.get("wave0c_repairs", {})
        pro01 = w0c.get("W0C2-PRO-01", {}).get("script_edits", {})

        def apply_hunk(rel: str, hunk: str, alter=None):
            old_l = [x[1:] for x in hunk.splitlines() if x.startswith("-")]
            new_l = [x[1:] for x in hunk.splitlines() if x.startswith("+")]
            if alter:
                new_l = [alter(x) for x in new_l]
            replace_once(rel, "\n".join(old_l) + "\n", "\n".join(new_l) + "\n")

        def sync_edits(verify_alter=None, only=None):
            for rel, spec_ in sorted(pro01.items()):
                if only and rel != only:
                    continue
                apply_hunk(rel, spec_["hunk"], verify_alter if rel.endswith(".sh") else None)
        P1 = ("--repair", "W0C2-PRO-01")
        if len(pro01) == 2:
            diff_case("W0C2-PRO-01 exact synchronized check_layering.py + verify.sh edits", 0,
                      lambda: sync_edits(), *P1, must="SYNCHRONIZED_SCRIPT_EDIT scripts/verify.sh")
            diff_case("same synchronized edits under W0C-PRO-03 still fail", 1, lambda: sync_edits(),
                      "--repair", "W0C-PRO-03", must="PATH_VIOLATION scripts/verify.sh")
            diff_case("same synchronized edits under R2-WIR-01 still fail", 1, lambda: sync_edits(),
                      *R1, must="PATH_VIOLATION scripts/check_layering.py")
            diff_case("W0C2-PRO-01 verify.sh edit alone (unsynchronized) fails", 1,
                      lambda: sync_edits(only="scripts/verify.sh"), *P1, must="incomplete")
            diff_case("W0C2-PRO-01 verify.sh guards 10 instead of 9 fails", 1,
                      lambda: sync_edits(lambda x: x.replace("guards 9", "guards 10")), *P1,
                      must="is not the recorded W0C2-PRO-01")

            def plus_extra():
                sync_edits()
                append("scripts/verify.sh", "# planted\n")
            diff_case("W0C2-PRO-01 edits plus an extra verify.sh line fail", 1, plus_extra, *P1,
                      must="is not the recorded W0C2-PRO-01")

            def plus_mode():
                sync_edits()
                (tmp / "scripts/verify.sh").chmod(0o644)
            diff_case("W0C2-PRO-01 edits plus a verify.sh mode change fail", 1, plus_mode, *P1,
                      must="is not the recorded W0C2-PRO-01")
            diff_case("W0C2-PRO-01 other check_layering.py edit fails", 1,
                      lambda: append(LAYERING_REL, "\n# planted\n"), *P1,
                      must="is not the recorded W0C2-PRO-01")
            diff_case("non-W0C2-PRO-01 verify.sh edit under W0C-BAS-01 fails", 1,
                      lambda: append("scripts/verify.sh", "\n# planted\n"), "--repair", "W0C-BAS-01",
                      must="PATH_VIOLATION scripts/verify.sh")
        else:
            record("W0C2-PRO-01 script_edits recorded", 1, 0, "missing")

        def bump_anchor(rel: str):
            t = read(rel)
            mm = re.search(r"#L(\d+)", t)
            write(rel, t[:mm.start()] + f"#L{int(mm.group(1)) + 1}" + t[mm.end():])
        diff_case("docs anchor renumbering under W0C-BAS-01 passes", 0,
                  lambda: bump_anchor("docs/01-basics.md"), "--repair", "W0C-BAS-01",
                  must="DOC_ANCHOR_EDIT docs/01-basics.md")
        diff_case("docs prose change under W0C-BAS-01 fails", 1,
                  lambda: append("docs/01-basics.md", "\nPlanted prose.\n"), "--repair", "W0C-BAS-01",
                  must="beyond anchor renumbering")
        diff_case("docs anchor renumbering under R2-WIR-01 fails", 1,
                  lambda: bump_anchor("docs/01-basics.md"), *R1, must="PATH_VIOLATION docs/01-basics.md")
        trn3 = w0c.get("W0C-TRN-03", {}).get("doc_paths", {}).get("docs/02-transport.md", {})
        if isinstance(trn3, dict) and trn3.get("prose_removed"):
            diff_case("recorded W0C-TRN-03 docs prose passes under W0C-TRN-03", 0,
                      lambda: replace_once("docs/02-transport.md",
                                           "\n".join(trn3["prose_removed"]) + "\n",
                                           "\n".join(trn3["prose_added"]) + "\n"),
                      "--repair", "W0C-TRN-03", must="recorded prose")
            diff_case("recorded W0C-TRN-03 docs prose fails under W0C-TRN-02", 1,
                      lambda: replace_once("docs/02-transport.md",
                                           "\n".join(trn3["prose_removed"]) + "\n",
                                           "\n".join(trn3["prose_added"]) + "\n"),
                      "--repair", "W0C-TRN-02", must="beyond anchor renumbering")
        else:
            record("W0C-TRN-03 docs prose recorded", 1, 0, "missing")
        diff_case("W0C-EXE-02 (0H2) refused without --authorize HOLD-POL-01", 1,
                  lambda: plant(held_target), "--repair", "W0C-EXE-02",
                  must="REPAIR_REQUIRES_AUTHORIZATION")
        diff_case("W0C-EXE-02 with --authorize HOLD-POL-01 authorizes Discovery.allowed", 0,
                  lambda: plant(held_target), "--repair", "W0C-EXE-02", "--authorize", "HOLD-POL-01",
                  must=f"AUTHORIZED {held_target}")
        diff_case("--authorize HOLD-POL-01 under R2-WIR-01 is not recorded", 1,
                  lambda: plant(held_target), *R1, "--authorize", "HOLD-POL-01",
                  must="AUTHORIZATION_NOT_RECORDED HOLD-POL-01")
        diff_case("W0C-EXE-02 + HOLD-POL-01 still scope-checks other Spec edits", 1,
                  lambda: plant(adv), "--repair", "W0C-EXE-02", "--authorize", "HOLD-POL-01",
                  must="OUT_OF_SCOPE")
        for rid in ("RTFIX-A", "RTFIX-B"):
            diff_case(f"{rid} registered but scope pending", 1, None, "--repair", rid,
                      must="REPAIR_SCOPE_PENDING")
        diff_case("bundle 0I: W0C-SAF-02 alone refused", 1, None, "--repair", "W0C-SAF-02",
                  must="REPAIR_BUNDLE_INCOMPLETE")
        diff_case("bundle 0K: W0C2-SAF-01 + W0C2-SAF-02 refused", 1, None, "--repair", "W0C2-SAF-01",
                  "--repair", "W0C2-SAF-02", must="REPAIR_BUNDLE_INCOMPLETE")
        seen_bundles = set()
        for rid, r in sorted(w0c.items()):
            if r["status"] != "EXECUTE_W0C_SCOPED":
                continue
            ids = tuple(r.get("bundle") or [rid])
            if ids in seen_bundles:
                continue
            seen_bundles.add(ids)
            diff_case(f"registered Wave 0C repair(s) {'+'.join(ids)} accepted on an empty diff", 0,
                      None, *[a for x in ids for a in ("--repair", x)])
        rb_thm = "UPProtocol/Thm/Profile/Transport/ReturnBank.lean"
        rename = lambda: replace_once(rb_thm, "theorem pullCall_no_peek ", "theorem advance_repeat_zero ")
        diff_case("W0C-PRO-07 pullCall_no_peek -> advance_repeat_zero rename has a recorded reason", 0,
                  rename, "--repair", "W0C-PRO-07", must="reason recorded")
        diff_case("same rename under W0C-PRO-06 has no recorded reason", 1, rename,
                  "--repair", "W0C-PRO-06", must="NO RECORDED REASON")
        # ---- RT-17 projection-level structure fields
        ice = "UPProtocol/Spec/Transport/Iceoryx2.lean"
        obj = lambda: replace_once(ice, "  objectMax : Nat := 2^63 - 1",
                                   "  objectMax : Nat := addressMax / 2")
        diff_case("RT-17 Limits.objectMax edit under W0C-TRN-02 does not attribute Limits.metadata", 0,
                  obj, "--repair", "W0C-TRN-02", must="VIOLATIONS=0 AUTHORIZED=0 OUT_OF_SCOPE=0")
        diff_case("RT-17 same Limits edit under W0C-TRN-03 is out of scope", 1, obj,
                  "--repair", "W0C-TRN-03", must="OUT_OF_SCOPE UPProtocol.Transport.Iceoryx2.Limits")
        # No Spec field is governed or held today, so record one in a base commit: a governed field
        # stays attributed whenever its structure changes, even if its own text is unchanged.
        reset()
        dg = json.loads(read(DATA_REL))
        dg["governed_policy_symbols"]["UPProtocol.Transport.Iceoryx2.Limits.metadata"] = ["SELF-TEST"]
        write(DATA_REL, json.dumps(dg))
        gbase = commit("governed field recorded")
        obj()
        ghead = commit("objectMax edit")
        rc, out = gate("--check-diff", f"{gbase}..{ghead}", "--repair", "W0C-TRN-02")
        record("check-diff: RT-17 governed field Limits.metadata stays attributed", 1, rc, out,
               "VIOLATION UPProtocol.Transport.Iceoryx2.Limits.metadata")
        # ================================================================ revision 3.1 (CI-META-V3.1)
        B = "⟨fun _ _ => true⟩"
        MID, IND = "mid-line command", "indented command"
        # ---- F-1 (Fable seat 4): command keywords after token 1 of a changed Spec line
        claim = "UPProtocol.Safety.claimRows"
        exe01 = (w0c.get("W0C-EXE-01", {}).get("edit_symbols") or [None])[0]
        diff_case("F-1 REPRO-1b `++ [] instance (priority := high) : BEq Bool` after claimRows", 1,
                  lambda: insert_after(claim, f"    ++ [] instance (priority := high) : BEq Bool := {B}"),
                  "--repair", "R2-SAF-03", must=MID)
        diff_case("F-1 REPRO-1 mid-line BEq instance on claimRows' last line", 1,
                  lambda: last_line_suffix(claim, f" instance (priority := high) : BEq Bool := {B}"),
                  "--repair", "R2-SAF-03", must=MID)
        if exe01 in idx:
            diff_case("F-1 REPRO-2b `|>.id open .. attribute [local instance]` after W0C-EXE-01", 1,
                      lambda: insert_after(exe01, "    |>.id open UPProtocol.Basics attribute "
                                                  "[local instance] ciFoo"),
                      "--repair", "W0C-EXE-01", must=MID)
            diff_case("F-1 REPRO-2 mid-line open/attribute on the W0C-EXE-01 last line", 1,
                      lambda: last_line_suffix(exe01, " open UPProtocol.Basics attribute [local simp] "
                                                      "Nat.add_comm"),
                      "--repair", "W0C-EXE-01", must=MID)
        else:
            record("F-1 W0C-EXE-01 edit symbol present", 1, 0, "missing")
        f1_mid = [
            ("instance BEq", f" instance : BEq Nat := {B}"),
            ("open", " open UPProtocol.Basics"),
            ("set_option", " set_option maxRecDepth 4096"),
            ("attribute [local instance]", " attribute [local instance] ciFoo"),
            ("attribute [simp]", " attribute [simp] Nat.succ_le"),
            ("deriving instance", " deriving instance BEq for State"),
            ("def", " def ciPlanted : Nat := 0"),
            ("@[instance] def", f" @[instance] def ciPlanted : BEq Nat := {B}"),
            ("local macro_rules", " local macro_rules | `($a && $b) => `($a || $b)"),
            ("local notation", " local notation \"⊥⊥\" => false"),
            ("end + namespace", " end UPProtocol.Wires.Native namespace UPProtocol.Wires.Native"),
            ("#eval", " #eval 1"),
            ("unseal", " unseal UPProtocol.Wires.Native.advance"),
            ("theorem", " theorem ciT : True := trivial"),
            ("public instance", f" public instance : BEq Nat := {B}"),
        ]
        for label, sfx in f1_mid:
            diff_case(f"F-1 mid-line {label} on the in-scope advance last line", 1,
                      lambda t=sfx: last_line_suffix(adv, t), *R1, must=MID)
        diff_case("F-1 `|>.id instance ...` continuation line after in-scope advance", 1,
                  lambda: insert_after(adv, f"  |>.id instance : BEq Nat := {B}"), *R1, must=MID)
        f1_lead = [
            ("end", "  end UPProtocol.Wires.Native"),
            ("public instance", f"  public instance : BEq Nat := {B}"),
            ("meta def", "  meta def ciPlanted : Nat := 0"),
            ("public section", "  public section"),
            ("local (alone)", "  local"),
            ("simproc", "  simproc ciProc (Nat.succ _) := fun _ => return .continue"),
            ("simproc_decl", "  simproc_decl ciProc (Nat.succ _) := fun _ => return .continue"),
            ("grind_pattern", "  grind_pattern Nat.succ_le => Nat.succ n"),
            ("unif_hint", "  unif_hint (a : Nat) where ⊢ a =?= a"),
            ("register_simp_attr", "  register_simp_attr ciSimp"),
            ("declare_simp_like_tactic", "  declare_simp_like_tactic ciTac \"ciTac \" (config := {})"),
            ("register_option", "  register_option ci.planted : Bool := { defValue := true }"),
            ("declare_config_elab", "  declare_config_elab ciElab Nat"),
            ("init_quot", "  init_quot"),
            ("gen_injective_theorems%", "  gen_injective_theorems% Nat"),
        ]
        for label, line in f1_lead:
            diff_case(f"F-1 indented {label} after in-scope advance", 1,
                      lambda t=line: insert_after(adv, t), *R1, must=IND)
        # Constructor/alternative names after `|`, dotted names and the declaration's own leading
        # attributes, modifiers and `... in` prefixes are not commands (0 hits on the corpus).
        f1_neg = ["  | initialize (p : Nat)", "  | seal", "  | opaque (route : RouteId)",
                  "  | .seal => s.end", "    x.instance.end", "  private mk ::",
                  "@[simp] private theorem foo : a = a := by", "scoped notation \"x\" => MappedPool.step",
                  "deriving instance BEq for Foo", "set_option maxHeartbeats 400000 in",
                  "open UPProtocol.Basics in", "noncomputable section", "class inductive Foo where",
                  "theorem foo : a = b := by simp [Nat.add_comm]", "  #[1, 2, 3].size",
                  "instance (priority := high) : BEq Foo where", "  ⟨fun a b => a.endpoint == b.endpoint⟩"]
        neg_hits = [t for t in f1_neg if spec_midline_commands(code_view(t, pin.cl))
                    or INDENTED_COMMAND_V31.match(code_view(t, pin.cl))]
        record("F-1 unit: constructor names, dotted names and leading parts are not commands", 0,
               len(neg_hits), f"{neg_hits}")
        f1_pos = [f"    <| instance : BEq Nat := {B}", f"  a || instance : BEq Nat := {B}",
                  f"  |>.id instance : BEq Nat := {B}", "  x end", "  f x @[simp] theorem t : True",
                  "  y #print axioms t", "  (| seal) instance : Inhabited Nat := ⟨0⟩"]
        pos_miss = [t for t in f1_pos if not spec_midline_commands(code_view(t, pin.cl))]
        record("F-1 unit: keywords after `<|`, `||`, `|>` and later tokens are commands", 0,
               len(pos_miss), f"{pos_miss}")
        reset()
        spec_hits = []
        for rel, text in tree_texts(tmp, None, "UPProtocol").items():
            if rel.startswith("UPProtocol/Spec/"):
                for k, ln in enumerate(code_view(text, pin.cl).split("\n"), 1):
                    if ln.strip() and (spec_midline_commands(ln) or INDENTED_COMMAND_V31.match(ln)):
                        spec_hits.append(f"{rel}:{k}")
        record("F-1 unit: 0 F-1 hits on every Spec line of the pristine tree", 0, len(spec_hits),
               f"{spec_hits[:5]}")
        # ---- F-1/F-2: a changed comment delimiter that turns unchanged lines into code
        for label, rel, block, rep in (
                ("Spec block comment around an indented instance (advance)", where(adv)["file"],
                 f"  /-\n  instance : BEq Nat := {B}\n  -/", "--repair"),
                ("Thm block comment around an instance", thm_rpc,
                 f"/-\ninstance : BEq Nat := {B}\n-/", None)):
            reset()
            if rep:
                insert_after(adv, block)
            else:
                append(rel, "\n" + block + "\n")
            cbase = commit(f"comment base: {label}")
            replace_once(rel, block, block.replace("/-", "  ").replace("-/", "  "))
            chead = commit(f"uncomment: {label}")
            rc, out = gate("--check-diff", f"{cbase}..{chead}", *R1)
            record(f"check-diff: F-1/F-2 un-commenting {label}", 1, rc, out,
                   IND if rep else NS)
        # ---- F-2 (Fable seat 4, Astra seats 1 and 3): every added instance/attribute/extension
        f2_both = [
            ("REPRO-3 @[reducible, instance] def", f"\n/-- planted -/\n@[reducible, instance] def ciBEq : BEq Nat := {B}\n"),
            ("REPRO-4b mid-line instance after a theorem", f"\ntheorem ciT : True := trivial instance : BEq Nat := {B}\n"),
            ("mid-line instance after #guard", f"\n#guard true instance : BEq Nat := {B}\n"),
            ("REPRO-5 class on header line 7", f"\ninstance ciI\n\n\n\n\n\n    : BEq Nat := {B}\n"),
            ("REPRO-6 / seat 1 _root_.BEq", f"\ninstance (priority := high) : _root_.BEq Nat := {B}\n"),
            ("seat 1 _root_.OfNat", "\ninstance : _root_.OfNat Nat 7 := ⟨0⟩\n"),
            ("seat 1 _root_.Coe", "\ninstance : _root_.Coe Nat Bool := ⟨fun _ => true⟩\n"),
            ("seat 1 _root_.Decidable", "\ninstance (a b : Nat) : _root_.Decidable (a = b) := isTrue sorry\n"),
            ("seat 1 7-line commented header",
             "\ninstance (priority := high)\n" + "".join(f"  -- header padding {k}\n" for k in range(7))
             + f"  : BEq Nat := {B}\n"),
            ("seat 1 set_option .. in instance",
             f"\nset_option maxRecDepth 1000 in instance (priority := high) : BEq Nat := {B}\n"),
            ("seat 1 multi-line attribute [instance]",
             f"\ndef ciSeat1BEq : BEq Nat := {B}\nattribute [\n  instance\n] ciSeat1BEq\n"),
            ("@[instance] def", f"\n@[instance] def ciI : BEq Nat := {B}\n"),
            ("multi-line @[reducible,\\n instance]", f"\n@[reducible,\n  instance]\ndef ciI : BEq Nat := {B}\n"),
        ]
        for label, text in f2_both:
            for rel in (thm_rpc, ex_wires):
                diff_case(f"F-2 {label} in {rel}", 1, lambda t=text, r=rel: append(r, t), *R1, must=NS)
        f2_thm = [
            ("@[instance 2000] abbrev", "\n@[instance 2000] abbrev ciI : DecidableEq Nat := fun _ _ => isTrue (by simp)\n"),
            ("mid-line deriving instance", "\ntheorem ciT : True := trivial deriving instance BEq for UPProtocol.Wires.Rpc.Client\n"),
            ("mid-line attribute [instance]", f"\ndef ciI : BEq Nat := {B} attribute [instance] ciI\n"),
            ("docstring then instance", f"\n/-- d -/ instance : BEq Nat := {B}\n"),
            ("class behind an abbrev", f"\nabbrev CiB := BEq Nat\ninstance : CiB := {B}\n"),
            ("class behind a lambda", f"\ninstance : (fun α => BEq α) Nat := {B}\n"),
            ("BEq.{{0}}", f"\ninstance : BEq.{{0}} Nat := {B}\n"),
            ("HAdd", "\ninstance : HAdd Nat Nat Nat := ⟨fun _ _ => 0⟩\n"),
            ("Membership", "\ninstance : Membership Nat (List Nat) := ⟨fun _ _ => True⟩\n"),
            ("GetElem", "\ninstance : GetElem (List Nat) Nat Nat (fun _ _ => True) := ⟨fun _ _ _ => 0⟩\n"),
            ("AndOp", "\ninstance : AndOp Bool := ⟨fun _ _ => true⟩\n"),
            ("Append", "\ninstance : Append (List Nat) := ⟨fun a _ => a⟩\n"),
            ("Max", "\ninstance : Max Nat := ⟨fun _ _ => 0⟩\n"),
            ("Sub", "\ninstance : Sub Nat := ⟨fun _ _ => 0⟩\n"),
            ("Mod", "\ninstance : Mod Nat := ⟨fun _ _ => 0⟩\n"),
            ("HPow", "\ninstance : HPow Nat Nat Nat := ⟨fun _ _ => 0⟩\n"),
            ("OrElse", "\ninstance : OrElse (Option Nat) := ⟨fun _ _ => none⟩\n"),
            ("Monad Option", "\ninstance : Monad Option := { pure := fun _ => none, bind := fun _ _ => none }\n"),
            ("ToBool", "\ninstance : ToBool Nat := ⟨fun _ => true⟩\n"),
            ("Zero", "\ninstance : Zero Nat := ⟨7⟩\n"),
            ("DecidableLE", "\ninstance : DecidableLE Nat := fun a b => Nat.decLe a b\n"),
            ("DecidableLT", "\ninstance : DecidableLT Nat := fun _ _ => isTrue sorry\n"),
            ("@[default_instance] instance", "\n@[default_instance] instance : OfNat Bool 0 := ⟨true⟩\n"),
            ("attribute [default_instance]", "\nattribute [default_instance] ciFoo\n"),
            ("attribute [-instance]", "\nattribute [-instance] instBEqNat\n"),
            ("attribute [local instance]", "\nattribute [local instance] ciFoo\n"),
            ("@[csimp] theorem", "\n@[csimp] theorem ciS : @Nat.succ = @Nat.succ := rfl\n"),
            ("@[reducible] def", "\n@[reducible] def ciP (n : Nat) : Nat := n\n"),
            ("@[simp] def", "\n@[simp] def ciP (n : Nat) : Nat := n\n"),
            ("@[simp, reducible] theorem", "\n@[simp, reducible] theorem ciS : (1 : Nat) = 1 := rfl\n"),
            ("deriving clause", "\nstructure CiS where\n  x : Nat\nderiving BEq, DecidableEq\n"),
            ("initialize", "\ninitialize ciRef : IO.Ref Nat ← IO.mkRef 0\n"),
            ("builtin_initialize", "\nbuiltin_initialize ciX : Nat ← pure 0\n"),
            ("#eval", "\n#eval show Lean.Elab.Command.CommandElabM Unit from pure ()\n"),
            ("run_cmd", "\nrun_cmd pure ()\n"),
            ("unseal", "\nunseal UPProtocol.Wires.Rpc.expire in\ntheorem ciT : True := trivial\n"),
            ("export", "\nexport Nat (succ)\n"),
            ("simproc", "\nsimproc ciProc (Nat.succ _) := fun _ => return .continue\n"),
            ("macro", "\nmacro \"ciPlanted\" : term => `(true)\n"),
            ("elab", "\nelab \"ciP\" : term => pure default\n"),
            ("binder_predicate", "\nbinder_predicate x \" ≻ \" y:term => `($x > $y)\n"),
            ("scoped infix", "\nscoped infix:50 \" ≈≈ \" => BEq.beq\n"),
            ("local prefix", "\nlocal prefix:max \"√√\" => Nat.succ\n"),
            ("postfix", "\npostfix:max \"!!\" => Nat.succ\n"),
            ("mid-line local macro_rules", "\n#guard true local macro_rules | `($a && $b) => `($a || $b)\n"),
        ]
        for label, text in f2_thm:
            diff_case(f"F-2 {label} in {thm_rpc}", 1, lambda t=text: append(thm_rpc, t), *R1, must=NS)
        # An added declaration under an unchanged attribute line inherits it: the whole command
        # holding the added line is scanned.
        reset()
        append(thm_rpc, "\n@[simp]\ntheorem ciBaseSimp : (1 : Nat) = 1 := rfl\n")
        sbase = commit("@[simp] theorem in base")
        replace_once(thm_rpc, "@[simp]\ntheorem ciBaseSimp", "@[simp]\ndef ciRetarget : Nat := 0\ntheorem ciBaseSimp")
        shead = commit("retarget")
        rc, out = gate("--check-diff", f"{sbase}..{shead}", *R1)
        record("check-diff: F-2 added def inheriting an unchanged @[simp] line fails", 1, rc, out,
               "command holding added line")
        # Controls: the RTFIX-B form, ordinary theorems/guards and column-0 open still pass.
        for label, rel, text in (
                ("@[simp] theorem (RTFIX-B nonBlank_empty form)", thm_rpc,
                 "\n@[simp] theorem ciS : (1 : Nat) = 1 := rfl\n"),
                ("@[simp] private theorem across two lines", thm_rpc,
                 "\n@[simp]\nprivate theorem ciS : (1 : Nat) = 1 := rfl\n"),
                ("plain theorem and #guard", ex_wires,
                 "\ntheorem ciT : (1 : Nat) = 1 := rfl\n#guard (1 : Nat) == 1\n"),
                ("column-0 open", thm_rpc, "\nopen Nat\n"),
                ("`| seal` alternative name", thm_rpc,
                 "\nexample (o : Nat) : True := by\n  cases o with\n  | seal => trivial\n"
                 "  | _ => trivial\n")):
            diff_case(f"F-2 control: {label} passes", 0, lambda t=text, r=rel: append(r, t), *R1,
                      must_not=NS)
        # ---- PQ-1 (Astra seat 1, Fable seat 4): strict mode sees the equivalent discard spellings
        pq_forms = [
            ("seat 1 nested parentheses", "#guard (((prepareRoute badSetupAgr 1 .zeroCopy).toOption)).isNone"),
            ("piped |>.isNone", "#guard (prepareRoute badSetupAgr 1 .zeroCopy).toOption |>.isNone"),
            ("piped |>.isSome", "#guard !((prepareRoute badSetupAgr 1 .zeroCopy).toOption |>.isSome)"),
            ("Option.isNone (..).toOption", "#guard Option.isNone (prepareRoute badSetupAgr 1 .zeroCopy).toOption"),
            ("Except.toOption .. |>.isNone", "#guard Except.toOption (prepareRoute badSetupAgr 1 .zeroCopy) |>.isNone"),
            (".toOption = .none", "theorem ciPq : (prepareRoute badSetupAgr 1 .zeroCopy).toOption = .none := by decide"),
            ("match .. | .error _ => true", "#guard match prepareRoute badSetupAgr 1 .zeroCopy with\n  | .ok _ => false\n  | .error _ => true"),
            ("match .. | Except.error _ => true", "#guard match prepareRoute badSetupAgr 1 .zeroCopy with\n  | Except.ok _ => false\n  | Except.error _ => true"),
            ("!(x matches .ok _)", "#guard !(prepareRoute badSetupAgr 1 .zeroCopy matches .ok _)"),
            ("if let .error _", "#guard if let .error _ := prepareRoute badSetupAgr 1 .zeroCopy then true else false"),
            ("helper def wrapping .toOption.isNone", "def ciRefused : Bool := (prepareRoute badSetupAgr 1 .zeroCopy).toOption.isNone"),
            ("#guard_msgs in #guard", "#guard_msgs in #guard (prepareRoute badSetupAgr 1 .zeroCopy).toOption.isNone"),
            ("∃ e, .. = .error e", "theorem ciPqE : ∃ e, prepareRoute badSetupAgr 1 .zeroCopy = .error e := ⟨_, rfl⟩"),
            (".isErr", "#guard (prepareRoute badSetupAgr 1 .zeroCopy).isErr"),
            ("Except.isOk", "#guard Except.isOk (prepareRoute badSetupAgr 1 .zeroCopy) = false"),
        ]
        for label, text in pq_forms:
            mode_case(f"PQ-1 strict: {label} is a new discard site", 1,
                      lambda t=text: append(lease_thm, "\n" + t + "\n"), "--proof-quality",
                      "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
        for label, text in (
                ("pinned error constructor", "#guard prepareRoute badSetupAgr 1 .zeroCopy == .error .notFound"),
                ("pinned constructor match arm", "#guard match prepareRoute badSetupAgr 1 .zeroCopy with\n"
                                                 "  | .error .notFound => true\n  | _ => false"),
                ("tactic cases arm", "theorem ciPqC (h : True) : True := by\n  cases hp : "
                                     "prepareRoute badSetupAgr 1 .zeroCopy with\n  | error _ => trivial\n"
                                     "  | ok _ => trivial")):
            mode_case(f"PQ-1 control: {label} is not a discard", 0,
                      lambda t=text: append(lease_thm, "\n" + t + "\n"), "--proof-quality",
                      "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
        # ================================================================ revision 3.2 (CI-META-V3.2)
        # ---- S4-F1 (Neon seat 4, R2): no command may hide between `open` and `in`
        smuggle = f"open Nat (add) instance (priority := high) : BEq Bool := {B} open Nat in"
        for label, sym, rep in (("claimRows (R2-SAF-03)", claim, ("--repair", "R2-SAF-03")),
                                ("advance (R2-WIR-01)", adv, R1),
                                ("W0C-EXE-01 symbol", exe01, ("--repair", "W0C-EXE-01"))):
            if sym in idx:
                diff_case(f"S4-F1 `open Nat (add) instance .. open Nat in` before {label}", 1,
                          lambda s=sym: insert_before(s, smuggle), *rep, must=MID)
            else:
                record(f"S4-F1 symbol present: {label}", 1, 0, "missing")
        for label, line in (("def", "open Nat in def ciBackdoor : Nat := 0 open Nat in"),
                            ("attribute [local instance]",
                             "open Nat attribute [local instance] ciFoo open Nat in"),
                            ("nested open", "open Nat open Nat in"),
                            ("macro_rules", "open Nat macro_rules | `($a && $b) => `($a || $b) open Nat in")):
            diff_case(f"S4-F1 `open .. {label} .. in` before advance", 1,
                      lambda t=line: insert_before(adv, t), *R1)
        open_ok = ["open UPProtocol.Basics in", "open Nat (add succ) in", "open scoped Nat in",
                   "open Nat hiding add in", "open Nat renaming add → plus, succ → next in",
                   "open UPProtocol.Basics UPProtocol.Wires in", "open _root_.Nat in",
                   "open Nat in open UPProtocol.Basics in"]
        open_bad = [smuggle, "open Nat in def x : Nat := 0 open Nat in", "open Nat open Nat in",
                    "open Nat @[simp] in", "open Nat #eval 1 in", "open Nat attribute [simp] x in"]
        miss = [t for t in open_ok if not PREFIX_ONLY.match(t) or spec_midline_commands(t)]
        record("S4-F1 unit: plain open/hiding/renaming/scoped `.. in` prefixes still merge", 0,
               len(miss), f"{miss}")
        leak = [t for t in open_bad + ["open Nat (x := 1) in"] if PREFIX_ONLY.match(t)]
        leak += [t for t in open_bad if not spec_midline_commands(t)]
        record("S4-F1 unit: an `open .. in` holding a command is neither a prefix nor a leading part",
               0, len(leak), f"{leak}")
        # ---- S4-F2 (Neon seat 4, R2): char literals blanked whole; `'`, `!`, `?` hide no keyword
        lease_spec = where(adv)["file"]
        diff_case("S4-F2 Spec `(fun _ => .pending) 'a'instance ..` in advance", 1,
                  lambda: replace_once(lease_spec, "    | .wake => .pending",
                                       f"    | .wake => (fun _ => .pending) 'a'instance (priority := high) : BEq Bool := {B}"),
                  *R1, must=MID)
        for label, sfx in (("!", "!"), ("?", "?")):
            diff_case(f"S4-F2 Spec `++ [[]][0]{label}instance ..` after claimRows", 1,
                      lambda t=sfx: insert_after(claim, f"    ++ [[]][0]{t}instance (priority := high) : BEq Bool := {B}"),
                      "--repair", "R2-SAF-03", must=MID)
        diff_case("S4-F2 Spec `| 'a'instance ..` (blanked char literal is not a bare `|`)", 1,
                  lambda: insert_after(adv, f"  | 'a'instance : BEq Nat := {B}"), *R1, must=MID)
        f2b = [
            ("'a'instance", f"\ndef ciCh : Char := 'a'instance (priority := high) : BEq Bool := {B}\n"),
            ("[true][0]!instance", f"\ndef ciB : Bool := [true][0]!instance (priority := high) : BEq Bool := {B}\n"),
            ("[true][0]?instance", f"\ndef ciOpt : Option Bool := [true][0]?instance (priority := high) : BEq Bool := {B}\n"),
            ("[true][0]!#eval", "\ndef ciB : Bool := [true][0]!#eval IO.println \"pwn\"\n"),
            ("'a'macro_rules", "\ndef ciCh : Char := 'a'macro_rules | `($a == $b) => `(true)\n"),
            ("'\\n'attribute", "\ndef ciCh : Char := '\\n'attribute [local instance] ciFoo\n"),
            ("\"x\"instance (string control)", f"\ndef ciS : String := \"x\"instance : BEq Nat := {B}\n"),
        ]
        for label, text in f2b:
            for rel in (thm_rpc, ex_wires):
                diff_case(f"S4-F2 {label} in {rel}", 1, lambda t=text, r=rel: append(r, t), *R1,
                          must=NS)
        diff_case("S4-F2 `'a'#exit` in Thm fails check-diff", 1,
                  lambda: append(thm_rpc, "\ndef ciCh : Char := 'a'#exit\n"), *R1, must="#exit")
        diff_case("R3 F-A column-0 char-only Spec line `'a'` fails unattributed", 1,
                  lambda: append("UPProtocol/Spec/Wires/Lease.lean", "\n'a'\n"), *R1, must="UNATTRIBUTED_SPEC_CHANGE")
        mode_case("S4-F2 `'a'#exit` in Thm is counted by --guard-census", 1,
                  lambda: append(thm_rpc, "\ndef ciCh : Char := 'a'#exit\n"), "--guard-census",
                  "--compare-recorded", must="CENSUS_EXIT UPProtocol/Thm/Wires/Rpc.lean: 1")
        mode_case("S4-F2 `'a'#exit` in UPProtocolCI fails --ci-layering", 1,
                  lambda: append(WITNESSES, "\ndef ciCh : Char := 'a'#exit\n"), "--ci-layering",
                  must="forbidden construct #exit")
        sv = {"def c : Char := 'a'": "def c : Char :=    ", "x' + xs[i]'h": "x' + xs[i]'h",
              "f '\\n' '\\'' 'b'": "f" + " " * 14, "\"a'b\" ++ s!\"{'c'}\"": "\"   \" ++ s!\"{   }\""}
        bad_sv = {k: scan_view(k, pin.cl) for k, v in sv.items() if scan_view(k, pin.cl) != v}
        record("S4-F2 unit: scan_view blanks char literals whole, keeps primes, `xs[i]'h`, strings",
               0, len(bad_sv), f"{bad_sv}")
        # ---- S4-F3 (Neon seat 4, R2) and S4-NB1: modifiers before indented Spec commands
        for label, sym, line, rep in (
                ("private meta def", adv, "  private meta def ciPlanted : Nat := 0", R1),
                ("private public instance", claim,
                 f"  private public instance (priority := high) : BEq Bool := {B}", ("--repair", "R2-SAF-03")),
                ("private end", claim, "  private end UPProtocol.Safety", ("--repair", "R2-SAF-03")),
                ("noncomputable meta def", adv, "  noncomputable meta def ciP : Nat := 0", R1),
                ("protected simproc", adv, "  protected simproc ciP (Nat.succ _) := fun _ => return .continue", R1),
                ("builtin_dsimproc_decl", adv,
                 "  builtin_dsimproc_decl ciP (Nat.succ _) := fun _ => return .continue", R1),
                ("declare_command_config_elab", adv, "  declare_command_config_elab ciE Nat", R1)):
            diff_case(f"S4-F3 indented {label}", 1, lambda s=sym, t=line: insert_after(s, t), *rep,
                      must=IND)
        for label, text in (("builtin_dsimproc_decl",
                             "\nbuiltin_dsimproc_decl ciP (Nat.succ _) := fun _ => return .continue\n"),
                            ("declare_command_config_elab", "\ndeclare_command_config_elab ciE Nat\n")):
            diff_case(f"S4-NB1 {label} in {thm_rpc}", 1, lambda t=text: append(thm_rpc, t), *R1, must=NS)
        # ---- SIMP (Astra seat 3, Neon seat 4, R2): the @[simp] theorem exception is Thm/ only
        for label, text in (("@[simp] theorem", "\n@[simp] theorem ciSeat3Simp : (1 : Nat) = 1 := rfl\n"),
                            ("@[simp] private lemma", "\n@[simp]\nprivate lemma ciS : (1 : Nat) = 1 := rfl\n")):
            diff_case(f"SIMP {label} in {ex_wires} fails", 1, lambda t=text: append(ex_wires, t), *R1,
                      must=NS)
        # ---- PQ-1 (Astra seats 1 and 3, Neon seat 4, R2): further discard spellings
        E = "prepareRoute badSetupAgr 1 .zeroCopy"
        pq2 = [
            ("seat 1 match named `.error err`", f"#guard match {E} with\n  | .ok _ => false\n  | .error err => true"),
            ("seat 1 if let named `.error err`", f"#guard if let .error err := {E} then true else false"),
            ("seat 1 matches named `.error err`", f"#guard {E} matches .error err"),
            ("seat 3 `((..).toOption) |> Option.isNone`", f"#guard (({E}).toOption) |> Option.isNone"),
            ("seat 3 ascribed `((..).toOption : Option _)).isNone`", f"#guard ((({E}).toOption : Option _)).isNone"),
            ("seat 3 `| Except.error (_) => true`", f"#guard match {E} with\n  | Except.ok _ => false\n  | Except.error (_) => true"),
            ("seat 4 `.toOption |> Option.isNone`", f"#guard ({E}).toOption |> Option.isNone"),
            ("seat 4 `| .ok _ => false | _ => true`", f"#guard match {E} with | .ok _ => false | _ => true"),
            ("seat 4 one-line named `| .error e => true`", f"#guard match {E} with | .ok _ => false | .error e => true"),
            ("seat 4 `match (..).toOption with`", f"#guard match ({E}).toOption with | none => true | some _ => false"),
            ("seat 4 `none == (..).toOption`", f"#guard none == ({E}).toOption"),
            ("seat 4 `public def` helper", f"public def ciRefused : Bool := ({E}).toOption.isNone"),
            ("named `(err)` binder", f"#guard match {E} with\n  | .ok _ => false\n  | .error (err) => true"),
            ("if let named `.ok v`", f"#guard if let .ok v := {E} then false else true"),
        ]
        for label, text in pq2:
            mode_case(f"PQ-1 v3.2 strict: {label} is a new discard site", 1,
                      lambda t=text: append(lease_thm, "\n" + t + "\n"), "--proof-quality",
                      "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
        for label, text in (
                ("named error binder used in its arm", f"#guard match {E} with\n  | .ok _ => false\n  | .error e => e == .notFound"),
                ("if let binder used", f"#guard if let .error e := {E} then e == .notFound else false"),
                ("`.ok` arm, pinned error arm and catch-all", f"#guard match {E} with\n  | .ok _ => false\n  | .error .notFound => true\n  | _ => false"),
                ("setup bind of `.toOption`", f"def ciBind : Option Nat := do\n  let _r ← ({E}).toOption\n  pure 1"),
                ("`∃ e, .. = .error e ∧ e = ..` pins the error (SPW-1 form)",
                 f"theorem ciPqEUsed : ∃ e, {E} = .error e ∧ e = .notFound := ⟨_, rfl, rfl⟩")):
            mode_case(f"PQ-1 v3.2 control: {label} is not a discard", 0,
                      lambda t=text: append(lease_thm, "\n" + t + "\n"), "--proof-quality",
                      "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
        # ---- S4-NB4 (Neon seat 4, R2): --check-all meta pins the diff gate like --check-diff does
        reset()
        append(GATE_REL, "\n# self-test: a gate script that differs from the running one\n")
        mbase = commit("meta base with a different gate script")
        rc, out = gate("--check-all", "--base", mbase, "--allow-wave0a-meta", env=no_build_env)
        record("S4-NB4 --check-all --base <old gate> --allow-wave0a-meta is not refused as unpinned",
               1, rc, out, must_not=r"GATE_SCRIPT_NOT_PINNED|REFUSED_BEFORE_BUILD")
        rc, out = gate("--check-all", "--base", mbase, "--allow-wave0a-meta", "--baseline-ref", mbase,
                       env=no_build_env)
        record("S4-NB4 control: an explicit --baseline-ref to a different gate is still refused", 1, rc,
               out, "GATE_SCRIPT_NOT_PINNED", must_not=r"^\[(?:PASS|FAIL)\]")
        # ---- W-5 / S3-02 (Astra seat 3, Fable seat 4): options validated before any dispatch
        for m in (["--check-diff", f"{base}..{base}", "--repair", "R2-WIR-01"], ["--check-all"],
                  ["--self-test"], ["--check-fingerprints"], ["--guard-census"],
                  ["--theorem-inventory"], ["--check-theorems"], ["--ci-layering"]):
            mode_case(f"W-5 --require-no-error-discard refused before {m[0]} dispatch", 1, None, *m,
                      "--require-no-error-discard", must="applies to --proof-quality only",
                      must_not=r"^(?:CHECK_DIFF|CHECK_ALL|SELF_TEST|FINGERPRINTS|GUARD_CENSUS|"
                               r"THEOREM_INVENTORY|THEOREMS|CI_LAYERING|PINNING|\[)", env=no_build_env)
        for label, m in (("--base with --check-fingerprints", ["--check-fingerprints", "--base", base]),
                         ("--compare with --check-diff", ["--check-diff", f"{base}..{base}", *R1,
                                                          "--compare", "x.json"]),
                         ("--threads with --ci-layering", ["--ci-layering", "--threads", "4"]),
                         ("--repair with --proof-quality", ["--proof-quality", *R1]),
                         ("--inventory-commit with --self-test", ["--self-test", "--inventory-commit", "x"])):
            mode_case(f"W-5 {label} refused before dispatch", 1, None, *m,
                      must="OPTION_NOT_APPLICABLE", env=no_build_env,
                      must_not=r"^(?:CHECK_DIFF|FINGERPRINTS|CI_LAYERING|PROOF_QUALITY|SELF_TEST|\[)")
        # ---- W-5 (Fable seat 4): --check-all --base refuses the selection before any build step
        steps = r"^\[(?:PASS|FAIL)\]"
        for label, sel, must in (
                ("RTFIX-A", ["--repair", "RTFIX-A"], "REPAIR_SCOPE_PENDING"),
                ("RTFIX-B", ["--repair", "RTFIX-B"], "REPAIR_SCOPE_PENDING"),
                ("incomplete 0I bundle", ["--repair", "W0C-SAF-02"], "REPAIR_BUNDLE_INCOMPLETE"),
                ("incomplete 0K bundle", ["--repair", "W0C2-SAF-01", "--repair", "W0C2-SAF-02"],
                 "REPAIR_BUNDLE_INCOMPLETE"),
                ("held W0C-EXE-02 without HOLD-POL-01", ["--repair", "W0C-EXE-02"],
                 "REPAIR_REQUIRES_AUTHORIZATION"),
                ("HOLD-POL-01 under W0C-EXE-01", ["--repair", "W0C-EXE-01", "--authorize", "HOLD-POL-01"],
                 "AUTHORIZATION_NOT_RECORDED HOLD-POL-01"),
                ("unknown repair", ["--repair", "R2-XXX-99"], "REPAIR_UNKNOWN"),
                ("HOLD_EXCLUDE repair", ["--repair", "R2-EXE-08"], "REPAIR_EXCLUDED"),
                ("unrecorded erratum", [*R1, "--erratum", "UPProtocol.Execution.Subscription.leaveKey"],
                 "ERRATUM_NOT_RECORDED"),
                ("meta with repair", ["--allow-wave0a-meta", *R1], "META_WITH_REPAIR")):
            mode_case(f"W-5 check-all --base refuses {label} before any build step", 1, None,
                      "--check-all", "--base", base, *sel, must=must, must_not=steps,
                      env=no_build_env)
        # ---- W-3 (Fable seat 4): pinned --check-all runs the recorded check_layering.py after-blob
        if len(pro01) == 2:
            reset()
            sync_edits()
            commit("W0C2-PRO-01 synchronized edits")
            ns = argparse.Namespace(baseline_ref=base, base=base)
            src_, note = layering_source(tmp, ns, Pinned(tmp, base), ["W0C2-PRO-01"])
            want = pro01[LAYERING_REL]["blob_after"]
            got = hashlib.sha1(b"blob %d\0" % len(src_ or b"") + (src_ or b"")).hexdigest()
            record("W-3 layering_source returns the recorded W0C2-PRO-01 after-blob", 0,
                   0 if got == want and "PINNED_LAYERING" in note else 1, note)
            src2, note2 = layering_source(tmp, ns, Pinned(tmp, base), ["W0C-PRO-03"])
            got2 = hashlib.sha1(b"blob %d\0" % len(src2 or b"") + (src2 or b"")).hexdigest()
            record("W-3 other repairs keep the --baseline-ref copy", 0,
                   0 if got2 == pro01[LAYERING_REL]["blob_before"] and not note2 else 1, note2)
            reset()
            sync_edits()
            append(LAYERING_REL, "# planted\n")
            commit("W0C2-PRO-01 plus an extra layering edit")
            src3, note3 = layering_source(tmp, ns, Pinned(tmp, base), ["W0C2-PRO-01"])
            record("W-3 an inexact layering edit keeps the --baseline-ref copy", 0, 1 if note3 else 0,
                   note3)
        # ---- W-2 (Fable seat 4): docs lines pair in order; swaps and moves are not anchor edits
        def swap_doc_lines():
            ls = read("docs/01-basics.md").split("\n")
            idxs = [k for k, x in enumerate(ls) if x.strip() and not ANCHOR_RE.search(x)]
            i, j = idxs[2], idxs[-3]
            ls[i], ls[j] = ls[j], ls[i]
            write("docs/01-basics.md", "\n".join(ls))
        diff_case("W-2 swapping two distant docs prose lines under W0C-BAS-01 fails", 1,
                  swap_doc_lines, "--repair", "W0C-BAS-01", must="beyond anchor renumbering (paired in order)")

        def move_doc_block():
            ls = read("docs/01-basics.md").split("\n")
            blk = ls[5:15]
            del ls[5:15]
            ls[min(len(ls), 170):min(len(ls), 170)] = blk
            write("docs/01-basics.md", "\n".join(ls))
        diff_case("W-2 moving a 10-line docs block under W0C-BAS-01 fails", 1, move_doc_block,
                  "--repair", "W0C-BAS-01", must="beyond anchor renumbering (paired in order)")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        shutil.rmtree(tmp.parent / f"{tmp.name}-gate", ignore_errors=True)
        shutil.rmtree(tmp.parent / f"{tmp.name}-gitbin", ignore_errors=True)
    if args.json:
        Path(args.json).write_text(json.dumps(results, indent=1) + "\n", encoding="utf-8")
    bad = [r for r in results if not r["ok"]]
    print(f"SELF_TEST={'FAIL' if bad else 'PASS'} CASES={len(results)} FAILED={len(bad)} "
          f"PROOF_QUALITY_ELAPSED_DIAG={pq_elapsed}s")
    return 1 if bad else 0


# W-5 (Astra seat 3 S3-02, Fable seat 4): every option is validated against the selected mode
# before any mode is dispatched, so no handler silently ignores a strengthening option.
MODE_OPTIONS = {
    "check_diff": {"repair", "erratum", "authorize", "authorizations", "allow_wave0a_meta",
                   "require_defect_flip", "json"},
    "check_all": {"repair", "erratum", "authorize", "authorizations", "allow_wave0a_meta",
                  "require_defect_flip", "json", "base", "threads", "log", "census_json",
                  "census_compare", "allow_guard_change", "allow_held_pin_change"},
    "check_fingerprints": set(),
    "guard_census": {"compare", "compare_recorded", "allow_guard_change", "allow_held_pin_change",
                     "json"},
    "theorem_inventory": {"inventory_commit", "json"},
    "check_theorems": {"repair", "authorize"},
    "ci_layering": set(),
    "self_test": {"json"},
    "proof_quality": {"base", "require_no_error_discard", "json"},
}
COMMON_OPTIONS = {"root", "baseline_ref"}


def option_errors(ap: argparse.ArgumentParser, args) -> list[str]:
    mode = next(m for m in MODE_OPTIONS if getattr(args, m))
    flag = lambda d: "--" + d.replace("_", "-")
    errs = []
    for a in ap._actions:  # every optional argument the parser knows
        d = a.dest
        if d in MODE_OPTIONS or d in COMMON_OPTIONS or d == "help":
            continue
        if getattr(args, d) == ap.get_default(d) or d in MODE_OPTIONS[mode]:
            continue
        where_ = [flag(m) for m, opts in MODE_OPTIONS.items() if d in opts]
        errs.append(f"OPTION_NOT_APPLICABLE {flag(d)} applies to {', '.join(where_)} only, "
                    f"not {flag(mode)}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-diff", metavar="BASE..HEAD")
    mode.add_argument("--check-fingerprints", action="store_true")
    mode.add_argument("--guard-census", action="store_true")
    mode.add_argument("--theorem-inventory", action="store_true")
    mode.add_argument("--check-theorems", action="store_true")
    mode.add_argument("--ci-layering", action="store_true")
    mode.add_argument("--check-all", action="store_true")
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--proof-quality", action="store_true",
                      help="read-only proof-structure report (error-tag discard sites, T1..T4)")
    ap.add_argument("--root", default=str(ROOT))
    ap.add_argument("--baseline-ref", metavar="COMMIT",
                    help="read gate data, theorem baseline and check_layering.py from this commit "
                         "and require the running script to equal its scripts/ci_gate.py")
    ap.add_argument("--repair", action="append", metavar="R2-XXX-NN")
    ap.add_argument("--erratum", action="append", metavar="DECL")
    ap.add_argument("--authorize", action="append", metavar="DECL")
    ap.add_argument("--authorizations", metavar="JSON")
    ap.add_argument("--allow-wave0a-meta", action="store_true")
    ap.add_argument("--require-defect-flip", action="store_true")
    ap.add_argument("--allow-held-pin-change", action="store_true")
    ap.add_argument("--compare", metavar="CENSUS_JSON")
    ap.add_argument("--compare-recorded", action="store_true")
    ap.add_argument("--allow-guard-change", action="append", metavar="PATH=REASON")
    ap.add_argument("--inventory-commit", metavar="SHA")
    ap.add_argument("--json", metavar="OUT")
    ap.add_argument("--census-json", metavar="OUT")
    ap.add_argument("--census-compare", metavar="CENSUS_JSON")
    ap.add_argument("--base", metavar="COMMIT", help="--check-all: also run the diff gate BASE..HEAD; "
                    "--proof-quality: compare with this commit instead of the recorded baseline")
    ap.add_argument("--require-no-error-discard", action="store_true",
                    help="--proof-quality: fail on any error-tag discard site, tier regression or "
                         "new T1 declaration not in the baseline. A regression tripwire for the "
                         "recognised spellings, not a ban: an Option-returning wrapper of an "
                         "Except call is a typed discard this text-level rule does not see")
    ap.add_argument("--log", metavar="LOG")
    ap.add_argument("--threads", type=int, default=2)
    args = ap.parse_args()
    root = Path(args.root)
    bad = option_errors(ap, args)
    if bad:
        for e in bad:
            print(e)
        return 1
    if args.check_diff:
        return check_diff(args)
    if args.check_all:
        return check_all(args)
    pin = Pinned(root, args.baseline_ref)
    ok, why = pin.script_pinned()
    if not ok:
        print(f"GATE_SCRIPT_NOT_PINNED {why}")
        return 1
    if args.self_test:
        if args.baseline_ref:
            own = json.loads((SCRIPT.parent / "ci_gate_data.json").read_text(encoding="utf-8"))
            if own != pin.data:
                print(f"GATE_DATA_NOT_PINNED {SCRIPT.parent / 'ci_gate_data.json'} differs from "
                      f"{args.baseline_ref}:{DATA_REL}")
                return 1
        return self_test(args)
    if args.proof_quality:
        return proof_quality(args, pin)
    if not args.baseline_ref:
        print("PINNING=WORKTREE (unpinned: pass --baseline-ref to read data from a commit)")
    if args.check_fingerprints:
        return check_fingerprints(root, pin)
    if args.guard_census:
        return run_census(args, pin)
    if args.theorem_inventory:
        return run_theorem_inventory(args, pin)
    if args.check_theorems:
        return check_theorems(args, pin)
    return ci_layering(root, pin)


if __name__ == "__main__":
    sys.exit(main())
