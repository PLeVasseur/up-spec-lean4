#!/usr/bin/env python3
"""Wave 0A CI gate for the UPProtocolCI companion library (stdlib only), revision 3.2.4.

Revision 3.2.4 (v0.11.0) checks the 180-module, 488-edge graph and adds one recorded
script pair. Reverse hunk_v0110 before hunk_v090 to reconstruct the same pre-0J fixture.
The synchronized edit permission still applies only from blob_before to blob_after.

Revision 3.2.3 (v0.9.0) keeps every gate and baseline rule of 3.2.2. It changes one self-test
fixture and how a check_layering.py that cannot be loaded is reported:

  * F-2'  v0.9.0 edits scripts/check_layering.py and scripts/verify.sh after 0J (the E03
          evidence entries left the Spec). The W0C2-PRO-01 record in ci_gate_data.json therefore
          pins three states of the script pair: `blob_before` (pre-0J), `blob_after` (post-0J)
          and `blob_v090` (landed v0.9.0). The self-test accepts a base only if BOTH scripts
          carry the blobs of the SAME recorded state and both have the recorded mode 100755. Any
          other content, a mixed pair or another mode fails closed. The preimage is rebuilt from
          the base's own bytes by undoing the recorded patches (`hunk_v090`, then `hunk`) at
          their exact lines; every step must reproduce the recorded blob id. No Git object
          outside HEAD is read, so a `--depth 1` clone works. A later edit of either script must
          record its new state here before --self-test passes again.
  * F-2'' An exception or SystemExit raised while check_layering.py is loaded is a gate failure
          (PINNED_LAYERING_FAILED, exit 1). `raise SystemExit(0)` there used to end the gate with
          exit 0.

Revision 3.2.2 (CI-META-V3.2.2) refreshes the recorded floor to wave0c-hardened-integrated 695061f
and closes the W0C Council R1/R2 follow-ups (F-2, S1-3):

  * F-2   The W0C2-PRO-01 self-test fixture runs on a known preimage: on a base that already
          carries the landed 0J after-blobs it commits a fixture that reverse-applies the recorded
          hunks and is accepted only if both recorded before-blobs are reproduced exactly; the
          positive and negative synchronized-edit cases (and W-3) run against that fixture.
  * S1-3  --proof-quality no longer counts a command's local binders as references to a
          short-named Spec def: `(code : UCode)` is not evidence for `Classic.Refusal.code`.
          Binders are header binders, quantifier/`fun` binders, tactic-positioned intro-family
          names (`intro`, `rintro`, `rename_i`, `ext`, `funext`, `next .. =>`, `case .. =>`),
          obtain/rcases/let/have/set patterns, named `h :` hypotheses and match-arm patterns.
          Each binder hides its name only at its own token and inside its lexical scope, which
          starts after the binder's group or initializer (`let f := f x` still references `f`, as
          does any earlier expression) and ends at an unmatched bracket, a less indented line or
          the next arm. Calls inside a binder's type stay references (`have c : g (f x) = []`).
          Qualified (`Refusal.code`, `r.code`) and leading-dot forms still count. This can only
          lower a tier; discard sites are unchanged (216). Council R1 revision: S1, S3-01..03 and
          S4-F1..F4. Council R2 revision (R3): a bare constructor tag (`| sample =>`) binds
          nothing (R2-F1); a helper's parameters are local only to the helper, and a term-level
          `let`/`if let` ends at its enclosing arm or branch (R2-F2); a colon-less header
          instance `[C (f x)]` binds nothing (R2-F3); term scopes close at an unowned `;`/`,`/`|`
          /`then`/`else` and the statement's `:=`, and a `:= by` initializer owns its `;`s
          (R2-F4); tactic-only words bind only inside a `by` block (R2-F5); `then`/`with` stops
          need word boundaries (R2-F6).
  * T1    --proof-quality also reports T1_PUBLIC / T1_PRIVATE (`private def`s, including a
          `private` alone on the line above the `def`, S3-04, across blank or comment lines,
          S2-R2-06) beside the unchanged T1 total (report line and JSON `t1_split`); strict mode
          is unchanged.
  * Baselines (theorem inventory 4933, guard census 4622, proof quality v3.2.2) are re-recorded
    at 695061f with change records in their history entries.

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
        try:
            exec(compile(cl_src, LAYERING_REL, "exec"), mod.__dict__)
        except (Exception, SystemExit) as e:
            # Never let the loaded script choose this gate's exit code (SystemExit(0) is a pass).
            raise SystemExit(f"PINNED_LAYERING_FAILED {self.source}:{LAYERING_REL} did not load: "
                             f"{type(e).__name__}: {e}") from None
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


def git_blob_id(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def reverse_patch(new: bytes, patch: str) -> bytes | None:
    """Undo one recorded unified diff (old -> new, `@@` hunks only) on `new`. Every hunk must match
    whole lines at exactly its recorded position; otherwise the result is None."""
    lines, plines = new.decode("utf-8").split("\n"), patch.split("\n")
    if plines.pop() != "" or not plines:
        return None
    eof = len(lines) - (lines[-1] == "")  # split() leaves "" after a final newline; not a line
    out: list[str] = []
    pos = k = 0
    while k < len(plines):
        m = HUNK.match(plines[k])
        if not m:
            return None
        a, b, c, d = (int(x) if x is not None else 1 for x in m.groups())
        k += 1
        old_l: list[str] = []
        new_l: list[str] = []
        while k < len(plines) and not plines[k].startswith("@@"):
            tag, body = plines[k][:1], plines[k][1:]
            if tag not in (" ", "-", "+"):
                return None
            if tag != "+":
                old_l.append(body)
            if tag != "-":
                new_l.append(body)
            k += 1
        start = c - 1 if d else c
        if (len(old_l), len(new_l)) != (b, d) or start < pos or start + d > eof or \
                lines[start:start + d] != new_l:
            return None
        out += lines[pos:start]
        if len(out) != (a - 1 if b else a):
            return None
        out += old_l
        pos = start + d
    return "\n".join(out + lines[pos:]).encode("utf-8")


# Recorded states of a synchronized script pair, newest first, with the patch that produced each.
SCRIPT_STATES = (("blob_v0110", "hunk_v0110"),
                 ("blob_v090", "hunk_v090"), ("blob_after", "hunk"), ("blob_before", None))


def script_states(edits: dict, entries: dict) -> tuple[list[tuple[str, dict[str, bytes]]], str]:
    """Match a script pair with one recorded state and rebuild its older recorded states.

    `edits` is a repair's script_edits record; `entries` maps each path to (mode, bytes) or None.
    Returns ([(state, {path: bytes}), ..] from the matched state down to blob_before, detail).
    The list is empty unless every script has the recorded mode, all scripts carry the blobs of
    one and the same state, and every rebuilt file hashes to its recorded blob id."""
    if not edits or set(edits) != set(entries):
        return [], "SCRIPT_PAIR_INCOMPLETE"
    for rel, spec_ in sorted(edits.items()):
        if entries[rel] is None:
            return [], f"SCRIPT_MISSING {rel}"
        if spec_.get("mode") != "100755" or entries[rel][0] != spec_["mode"]:
            return [], (f"SCRIPT_MODE_NOT_RECORDED {rel} mode {entries[rel][0]} "
                        f"(recorded {spec_.get('mode')})")
    files = {rel: e[1] for rel, e in entries.items()}
    ids = {rel: git_blob_id(b) for rel, b in files.items()}
    at = next((i for i, (state, _) in enumerate(SCRIPT_STATES)
               if all(ids[rel] == s_.get(state) for rel, s_ in edits.items())), None)
    if at is None:
        return [], "SCRIPT_STATE_NOT_RECORDED " + ", ".join(
            f"{rel} blob {b[:12]}" for rel, b in sorted(ids.items()))
    states = [(SCRIPT_STATES[at][0], files)]
    for (state, patch), (older, _) in zip(SCRIPT_STATES[at:], SCRIPT_STATES[at + 1:]):
        prev = {rel: reverse_patch(b, edits[rel].get(patch) or "") for rel, b in files.items()}
        for rel, b in sorted(prev.items()):
            if b is None or git_blob_id(b) != edits[rel].get(older):
                return [], f"SCRIPT_PREIMAGE_MISMATCH {rel} {state} -> {older}"
        files = prev
        states.append((older, files))
    return states, f"recorded state {states[0][0]}"


def script_entries(root: Path, rev: str, paths) -> dict:
    """{path: (mode, bytes) | None} at `rev`. A symlink keeps its own mode; a submodule has no bytes
    and is None."""
    got = {}
    for rel in paths:
        e, b = tree_entry(root, rev, rel), show_bytes(root, rev, rel)
        got[rel] = (e[0], b) if e and b is not None else None
    return got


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


# CI-META-V3.2.2 S1-3 (W0C R1 Astra seat 1; R2 Astra seat 1 and Neon seat 4), scope-aware since the
# V3.2.2 Council R1 revision (S1, S3-01..03, S4-F1..F3): a name bound locally (`(code : UCode)`,
# `∀ code,`, `fun code =>`, `intro code`, `rename_i code`, `obtain ⟨code, _⟩`, `| .done code =>`,
# `let code :=`) is a local variable only at its binder token and inside its lexical scope, never
# a reference to a short-named Spec def such as `Classic.Refusal.code`. Scopes start after the
# binder's group, segment or initializer (a nonrecursive `let foo := foo x` still references the
# Spec `foo`, as does any earlier expression) and end at an unmatched closing bracket, a less
# indented line, or the next match arm. Calls inside a binder's type stay references. Qualified
# (`Refusal.code`, `r.code`) and leading-dot (`.code`) forms always count.
# Council R2 revision (R3; R2-F1..F6): a bare constructor tag (`| sample =>`) binds nothing; a
# helper's parameters (`let f (x : T) :=`, `have h (x : T) :`) are local only to the helper; a
# colon-less header instance (`[Decidable (p x)]`) binds nothing; tactic-only words bind only
# inside a `by` block; and keyword stops need word boundaries.
# Council R3 revision (R4; S1-R3-01..05, S2-R3-2..4, S3 C1..C8, S4 R3-B1..B5): every non-header
# scope (quantifier, `fun`, `intro` family, `next`/`case`, `let`/`have`/`obtain`/`rcases`/`set`,
# `if let`, named hypothesis, match arm, `for` loop) ends through one ownership-tracking scan,
# `_lb_end_term`, in term or tactic mode. Both modes close at an unmatched closing bracket, a
# less indented line, `where`, and a depth-0 `,`, arm `|`, `then` or `else` that no construct
# opened inside the scope owns. Term mode also closes at an unowned `;`, `<;>`, `from` and `:=`
# (a `fun`/quantifier inside a `have` type, a structure field or a declaration's statement). An
# initializer's end (where a `let`/`have` scope starts) uses the same scan, so a nested
# `let x := ..;` or a `by`/`do` block owns its separators. Term versus tactic mode follows the
# binder's position: a `let`/`have`, named hypothesis or arm is tactic only at a tactic (or
# `do`-statement) position, and a `=>` starts a tactic only when it ends a tactic arm, `next` or
# `case` (never a `fun`). Constructor tags (`| @c x`, every `case a | b` tag), colon-less
# instance binders in any binder list, and `let rec`/`for` binders follow Lean's scoping.
# Council R4 revision (R5; S2-R4-01..06, S3 C1..C5, S4 R4-B1..B6): every owner is bounded by its
# own syntax instead of staying set for the rest of the scan. A `by`/`do` block owns `;`/`<;>`
# only until a line left of its first token, and no `:=` or `from` (only `let`/`have`/`obtain`/
# `set`/`replace`, one `calc` step or a `do` statement `x := e` own a `:=`); a `with` belongs to
# a pending `match`/`cases`/`induction`/`rcases` head, and an unowned one ends a term scope;
# `use`/`obtain`/`rcases` ownership ends at `;`, `<;>` or a line break; a nested `let` keeps its
# `;` only on deeper lines; a `do`-block `if` cut by `;` owns no `else`; a binder in a
# `suffices`/`show` type ends at its `by`. `obtain`/`rcases`/`cases`/`induction`/`by_cases`/
# `generalize` bind only as tactics, a `;` that ends a term `let` is no tactic separator, and
# `fun next =>` is no `next`. A `let rec` name scopes from its body, a `for` binds every
# clause's pattern (typed binders and constructor heads as patterns), a pattern-type `let` owns
# its `:=`, and an applied constructor head may take a literal, list or structure argument. A
# name bound by only some `|` alternatives of an `rcases`/`obtain`/`rintro` pattern scopes over
# the `·` blocks of its goals, and a tactic `if h :` ends with its `else` branch.
# Possible locals (R5, S2-R4-06): where Lean may or may not give a name (a `refine fun x => ?_`
# binder in the later tactics, an alternative-only name without one-to-one bullets), the use
# counts for the discard check but earns no proof credit. Corpus instances: the anonymous-
# constructor form `refine ⟨fun x => ?_, ..⟩` at Thm/Safety/Startup.lean:965 (`skipped`),
# :1164 (`valid`), :2139 (`input`), Thm/Transport/Iceoryx2.lean:175 (`signed`) and
# Thm/Transport/ZeroCopy.lean:973, :989 (`ok`); each later use is now a possible local.
# Residual lexical limits (no type, goal or elaboration information). Early ends (the name then
# counts, conservative for the discard check): a construct the scan does not model that owns a
# separator; a parenthesized tactic sequence `(tac; tac)` is not tactic mode; `tac <;> intro x`
# and `all_goals intro x` do not carry `x` into later lines; a dependent arrow `(x : T) → ..` in
# a statement binds nothing; `intro` after an inline tactic `then` and `set` after `case .. =>`
# are not tactic positions. Late ends (a use may be hidden): goal flow without bullets, such as
# `constructor` ⏎ `intro x` ⏎ `trivial` ⏎ a use in the second goal, and a continuation line
# of a multi-line application that starts with a tactic word naming a local (`exact f` ⏎ `ext
# x` ⏎ `(x 0).isOk`). Untyped helper parameters are read from the spelling `let f x :=` (a `let`
# constructor head such as `some x` stays a pattern); a bare whole-slot name in a term arm is
# read as a tag; and a theorem that shares a Spec short name counts as that Spec name. As in
# Lean, a single-line nested `match`/`fun |` owns every later arm of its line.
_LB_IDENT = re.compile(r"[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*")
_LB_NAME = r"[A-Za-z_][\w'!?]*"
_LB_IDCH = re.compile(r"[\w'!?]")
_LB_KEYWORDS = frozenset((
    "fun", "λ", "with", "at", "in", "if", "then", "else", "match", "do", "by", "let", "have",
    "show", "from", "rec", "this", "using", "only", "generalizing", "mut", "where"))
# S3-03: `∀`, `∃`, `∃!`, `Π`, `Σ` and `λ` are never identifier characters, so an adjacent binder
# (`∀code : Nat,`) is still a binder; only the word `fun` needs a right boundary.
_LB_QUANT_RE = re.compile(r"∀|∃!?|Π|Σ|λ|(?<![\w'!?.])fun(?![\w'!?])")
# Binder-list operators that own one `,` of a scope they appear in.
_LB_QUANT_CH = "∀∃ΠΣ∑∏⋃⋂⨆⨅"
# S4-F2 / S4-F3: tactic-only words bind only in tactic-leading position (`tactic` in
# `local_binders`) and
# never as a dotted head (`next.ticket`); `rename_i` binds like `intro`.
_LB_INTRO_RE = re.compile(r"(?<![\w'!?.])(?:intros?|rintro|rename_i|funext|ext)(?![\w'!?.])")
_LB_NEXT_RE = re.compile(r"(?<![\w'!?.])next(?![\w'!?.])")
_LB_CASE_RE = re.compile(rf"(?<![\w'!?.])case'?[ \t]+(?:{_LB_NAME}(?:\.{_LB_NAME})*|_)(?![\w'!?.])")
_LB_SET_RE = re.compile(r"(?<![\w'!?.])set(?![\w'!?.])")
_LB_FOR_RE = re.compile(r"(?<![\w'!?.])for(?![\w'!?])")
_LB_DO_RE = re.compile(r"(?<![\w'!?.])do(?![\w'!?])")
_LB_PAT_RE = re.compile(
    r"(?<![\w'!?.])(?:obtain|let(?:\s+rec)?|have)(?![\w'!?])"
    r"|(?<![\w'!?.])rcases(?![\w'!?])[^\n]*?(?<![\w'!?.])with(?![\w'!?])")
# A named hypothesis `h :` of `if`, `match`, `cases`, `induction`, `by_cases`, `generalize`.
_LB_HYP_RE = re.compile(
    rf"(?<![\w'!?.])(?:if|match|cases|induction|by_cases|generalize)[ \t]+({_LB_NAME})[ \t]*:(?![=:])")
_LB_ARM_RE = re.compile(r"(?:^|(?<=\s))\|(?![|>])")
_LB_CTORS = frozenset(("some", "none", "ok", "error", "inl", "inr", "cons", "nil", "mk", "pure",
                       "true", "false", "zero", "succ", "unit", "intro"))
# R4 (S3 C3 tactic alternatives): a pattern never holds a depth-0 `;` or `:=`, so a `first | tac;`
# alternative is no match arm.
_LB_STOPS = {"quant": (",", "=>", "↦"), "intro": (";", "<;>", "=>", "\n"),
             "arm": ("=>", "\n", ";", ":="), "hyp": ("then", "with", ";", "<;>", "\n", " at ")}
# A tactic-leading position: line start (after a `·` bullet), or after `;`, `<;>`, `=>`, `by` or
# a goal combinator. `ext`/`set`/`next` are also ordinary variable names, so for them a `=>`
# (which also ends `fun x =>` and term match arms) does not count. R4 (S3 C5): the `|` of `<|` is
# no `first | tac` alternative.
_LB_TACTIC_PRE = re.compile(
    r"(?:^[ \t]*(?:[·.][ \t]*)?|(?:;|<;>|·|(?<![\w'!?.])(?:by|all_goals|any_goals|try|repeat|focus|"
    r"iterate(?:[ \t]+\d+)?)|(?<![|<])\|)[ \t]*)$")
_LB_TACTIC_PRE_ARROW = re.compile(r"=>[ \t]*$")
# R2-F5: a `by` block (tactic mode) or `do` block (statements), and a line ending that continues
# a term onto the next line. R4 (S3 C5, S4 R3-B5): also a line ending in a term-taking tactic or
# keyword, and (checked by owner in `local_binders`) a `fun`'s `=>` or a term `if`'s `then`/`else`.
_LB_BY_RE = re.compile(r"(?<![\w'!?.])(by|decreasing_by|do)(?![\w'!?])")
_LB_CONT_END = re.compile(r"(?::=?|<\||\|>|[(\[⟨{⦃,←→↔∧∨=+\-*/$]|&&|\|\||\+\+|::)[ \t]*$")
_LB_CONT_WORD = re.compile(
    r"(?<![\w'!?.])(exact|refine'?|apply|show|from|calc|return|fun|λ|then|else)[ \t]*$")
# R2-F4: words that open, own or close part of a scope (`_lb_end_term`).
_LB_TERM_WORD = re.compile(
    r"(?<![\w'!?.])(with|fun|λ|first|match|if|then|else|let|have|show|suffices|from|calc|by|do|"
    r"use|exists|existsi|generalize|obtain|rintro|rcases|where|cases'?|induction'?|haveI|letI|"
    r"set|replace|for)(?![\w'!?])")
# R4 (S3 C4): the arm or `fun` that a `=>` ends, and the construct that owns an arm `|`.
_LB_ARROW_OWNER = re.compile(r"(?<![\w'!?.])(fun|λ|next|case'?)(?![\w'!?])|(?:^|(?<=\s))(\|)(?![|>])")
_LB_ARM_OWNER = re.compile(r"(?<![\w'!?.])(?:(with)|(?:fun|λ)(?=[ \t\n]*\|))(?![\w'!?])")
_LB_WITH_HEAD = re.compile(
    r"(?<![\w'!?.])(match|cases'?|induction'?|rcases|obtain|injection|with)(?![\w'!?])")


def _lb_segment(body: str, i: int, stops: tuple, limit: int = 400) -> str:
    """body[i:] up to the first depth-0 stop token or unmatched closing bracket. R2-F6: a word
    stop (`then`, `with`) needs word boundaries, so `within`/`strengthen` never stop."""
    depth, j, end = 0, i, min(len(body), i + limit)
    while j < end:
        ch = body[j]
        if depth == 0:
            for s in stops:
                if body.startswith(s, j) and not (
                        s[0].isalpha() and ((j and _LB_IDCH.match(body[j - 1])) or
                                            _LB_IDCH.match(body[j + len(s):j + len(s) + 1]))):
                    return body[i:j]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            if depth == 0:
                break
            depth -= 1
        j += 1
    return body[i:j]


def _lb_has_colon(seg: str, a: int, b: int) -> bool:
    """A depth-0 type colon (not `:=`/`::`) in seg[a:b]."""
    depth = 0
    for k in range(a, b):
        ch = seg[k]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and seg[k + 1:k + 2] not in ("=", ":") and \
                (k == 0 or seg[k - 1] != ":"):
            return True
    return False


def _lb_names(seg: str, ctor_heads: bool = False, brackets_only: bool = False,
              tags: list | None = None, anon_inst: bool = False) -> list[tuple[str, int, int]]:
    """(name, offset, group_end) for each plain name in binder/pattern position of `seg`: in each
    group (depth 0 or a bracket), names before the group's own `:` (or a relation such as `∈`, `=`,
    or `:=`). Every bracket opened after that point is part of the type or expression and stays
    so (S4-F1/S3-01: `have c : compareClass (actual e) = []` binds only `c`). `group_end` is the
    offset of the group's closing bracket (len(seg) at depth 0). With `ctor_heads`, an applied
    head (`some x`, `inl h`, R4: `@some x`) is a constructor, not a binder, and (R2-F1) so is a
    bare name that fills a whole depth-0 pattern slot (`| sample =>`, `| zero | succ n =>`): it
    goes to `tags` (its own token only) instead. With `brackets_only` (a declaration header), only
    bracketed groups bind. A colon-less outer `[...]` instance group binds nothing (R2-F3 in a
    header; R4 S4 R3-B2 with `anon_inst`, in a quantifier, `fun` or helper binder list). Dotted and
    leading-dot names are never binders; `::` is one token (S3-03: `_ :: tail` binds `tail`)."""
    close_at: dict[int, int] = {}
    stack: list[int] = []
    for k, ch in enumerate(seg):
        if ch in OPEN:
            stack.append(k)
        elif ch in CLOSE and stack:
            close_at[stack.pop()] = k
    out: list[tuple[str, int, int]] = []
    typ = [brackets_only]
    head = [True]
    ends = [len(seg)]
    slot = True  # R2-F1: at the start of a depth-0 pattern slot
    i = 0
    while i < len(seg):
        ch = seg[i]
        if ch in OPEN:
            # A header's outer bracket opens a binder group; any other bracket inherits its
            # enclosing mode, so a bracket inside a type or expression never binds.
            bind = typ[-1] and (not brackets_only or len(typ) > 1)
            if (brackets_only or anon_inst) and len(typ) == 1 and ch == "[" and \
                    not _lb_has_colon(seg, i + 1, close_at.get(i, len(seg))):
                bind = True  # R2-F3: `[Decidable (p x)]` is an anonymous instance
            typ.append(bind)
            head.append(True)
            ends.append(close_at.get(i, len(seg)))
            slot = False
            i += 1
            continue
        if ch in CLOSE:
            if len(typ) > 1:
                typ.pop()
                head.pop()
                ends.pop()
            head[-1] = False
            i += 1
            continue
        if seg.startswith("::", i):
            head[-1] = True
            slot = False
            i += 2
            continue
        if seg.startswith(":=", i) or ch == ":" or ch in "∈∉<>≤≥≠=":
            typ[-1] = True
            slot = False
            i += 2 if seg.startswith(":=", i) else 1
            continue
        if ch in ",|":
            head[-1] = True
            slot = slot or len(typ) == 1
            i += 1
            continue
        if ch == "@" and ctor_heads and head[-1]:
            # R4 (S3 C4): `| @c x =>` names the constructor `c` explicitly: like a tag, it hides
            # only its own token.
            mc = _LB_IDENT.match(seg, i + 1)
            if mc and "." not in mc.group(0) and tags is not None:
                tags.append((mc.group(0), i + 1, ends[-1]))
            i = mc.end() if mc else i + 1
            head[-1] = mc is None
            slot = False
            continue
        m = _LB_IDENT.match(seg, i)
        if m and (i == 0 or not (seg[i - 1].isalnum() or seg[i - 1] in "_'!?.")):
            name = m.group(0)
            # R5 (S4 R4-B3): a literal, list, structure or implicit argument applies a head too.
            applied = re.match(r"[ \t]+(?:[A-Za-z_0-9\"'(\[{⦃⟨@]|\.[A-Za-z_])", seg[m.end():]) \
                is not None
            whole = slot and len(typ) == 1 and re.match(r"[ \t]*(?:[,|]|$)", seg[m.end():])
            if not typ[-1] and "." not in name and name != "_" and name not in _LB_KEYWORDS \
                    and not (ctor_heads and head[-1] and applied):
                if ctor_heads and whole and tags is not None:
                    tags.append((name, i, ends[-1]))
                else:
                    out.append((name, i, ends[-1]))
            head[-1] = False
            slot = False
            i = m.end()
            continue
        if not ch.isspace():
            head[-1] = False
            slot = False
        i += 1
    return out


def _lb_block_col(body: str, kw: int, strict: bool = False) -> int:
    """Minimum indentation of a following line still inside the block that starts at `kw`. A
    keyword that leads its line (after any `·` bullet) opens a block at its own column (siblings
    at that column stay inside; with `strict`, as for arms and `next`/`case`, only deeper lines);
    otherwise only lines deeper than the keyword's line continue it."""
    ls = body.rfind("\n", 0, kw) + 1
    if re.fullmatch(r"[ \t]*(?:[·.][ \t]*)?", body[ls:kw]):
        return kw - ls + (1 if strict else 0)
    return len(body[ls:kw]) - len(body[ls:kw].lstrip(" \t")) + 1


def _lb_end(body: str, start: int, col: int) -> int:
    """First offset >= start that closes a block: an unmatched closing bracket or a non-blank line
    indented less than `col` (at bracket depth 0)."""
    depth, j, n = 0, start, len(body)
    while j < n:
        ch = body[j]
        if ch == "\n":
            line = body[j + 1:].split("\n", 1)[0]
            if depth == 0 and line.strip() and len(line) - len(line.lstrip(" \t")) < col:
                return j
        elif ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            if depth == 0:
                return j
            depth -= 1
        j += 1
    return n


def _lb_line_indent(body: str, i: int) -> int:
    ls = body.rfind("\n", 0, i) + 1
    line = body[ls:i]
    return len(line) - len(line.lstrip(" \t"))


def _lb_block_extent(body: str, k: int) -> int:
    """R5 (S2-R4-03, S4 R4-B1): the column below which a `by`/`do` block whose keyword ends at `k`
    has ended: the column of its first token (on the same line, or of the next non-blank line)."""
    eol = body.find("\n", k)
    eol = len(body) if eol < 0 else eol
    rest = body[k:eol]
    if rest.strip():
        return k - body.rfind("\n", 0, k) - 1 + len(rest) - len(rest.lstrip(" \t"))
    nxt = re.search(r"\n([ \t]*)\S", body[eol:])
    return len(nxt.group(1)) if nxt else 0


def _lb_end_term(body: str, start: int, col: int, assign: bool = False, comma: bool = True,
                 semi: bool = True, term: bool = True, bar: bool = True, own_if: bool = False,
                 cont: bool = False, quant: bool = False, head: bool = False,
                 do_body: bool = False) -> int:
    """R2-F2/R2-F4/R4/R5: the end of a scope that starts at `start`: an unmatched closing bracket,
    a non-blank line indented less than `col` (with `cont`, the first line break continues
    regardless, R2-N2), `where`, or a depth-0 `,`, arm `|` (with `bar`), `then` or `else` that no
    construct opened inside the scope owns. In `term` mode also an unowned `;` or `<;>` (with
    `semi`), `:=` (with `assign`), `from`, `with`, and (with `quant`, a binder inside a
    `suffices`/`show` type) `by`.
    Owners, each bounded by its own syntax (R5): a nested `let`/`have`/`haveI`/`letI` owns one
    `:=` and, while no line at or left of its own line's indentation intervenes, one `;` (not
    `if let`/`show`); a tactic-positioned `obtain`/`set`/`replace` owns one `:=`; a `do` `let pat
    := e` (not `if let`) owns its `| alt` (also on the next line); `show`/`suffices` own one
    `from`; a `calc` owns one `:=` per step line; a `by`/`do` block owns the `;` and `<;>` inside
    its extent (until a line left of its first token), and a `do` block (with `do_body`, the
    scope's own) also the `:=` of a statement `x := e`; a quantifier owns one `,`;
    `use`/`exists`/`existsi`/`generalize` own the `,`s of their tactic and `obtain`/`rintro`/
    `rcases` the `|`s of their pattern (to `;`, `<;>`, a line break, or `obtain`'s `:=`); a
    pending `match`/`cases`/`induction`/`rcases` head (with `head`, the scope's own) owns the
    `,`s of its targets and its `with` (until `;`, `<;>`, or a line at or left of its own that
    does not start with `with`), after which a `match`/`cases`/`induction` owns the later `|`
    arms and the `,`s of their patterns; `for` owns the `,`s up to its `do`; `fun |`/`first`
    own the later `|` arms; a nested `if` (or, with `own_if`, the scope's own) owns one `then`
    and one `else`, except that a `;` ends a `do`-block `if`'s claim on an `else`."""
    depth, j, n = 0, start, len(body)
    assigns = froms = quants = calcown = doif = doifs = 0
    ifs = thens = 1 if own_if else 0
    calcln = -1
    semis: list[int] = []
    heads: list[tuple[str, int]] = [("arm", -1)] if head else []
    blocks: list[tuple[int, bool]] = [(-1, True)] if do_body else []
    arms = inpat = useline = barline = letbar = forln = False
    while j < n:
        ch = body[j]
        if ch == "\n":
            skip, cont = cont, False
            if depth == 0:
                line = body[j + 1:].split("\n", 1)[0]
                ind = len(line) - len(line.lstrip(" \t"))
                useline = barline = forln = False
                letbar = letbar and line.lstrip().startswith("|")  # `let pat := e` ⏎ `| alt`
                if line.strip():
                    semis = [s for s in semis if s < ind]
                    heads = [h for h in heads if h[1] < ind or line.lstrip().startswith("with")]
                    blocks = [b for b in blocks if b[0] <= ind]
                    calcown = 1 if calcln >= 0 and ind > calcln else 0
                    calcln = calcln if calcown else -1
                    if not skip and ind < col:
                        return j
        elif ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            if depth == 0:
                return j
            depth -= 1
        elif depth == 0:
            if body.startswith(":=", j):
                barline = False
                if assigns:
                    assigns -= 1
                elif calcown:
                    calcown -= 1
                elif any(isdo for _, isdo in blocks) and re.search(
                        r"(?:^|;|(?<![\w'!?.])do)[ \t]*[A-Za-z_][\w'!?.]*[ \t]*$",
                        body[body.rfind("\n", 0, j) + 1:j]):
                    pass  # a `do` statement `x := e`
                elif assign and term:
                    return j
                j += 2
                continue
            if body.startswith("<;>", j):
                if term and semi and not blocks:
                    return j
                useline = barline = forln = letbar = False
                heads = []
                j += 3
                continue
            mw = _LB_TERM_WORD.match(body, j) if (j == 0 or not _LB_IDCH.match(body[j - 1])
                                                  and body[j - 1] != ".") else None
            if mw:
                w = mw.group(1)
                if w == "where":
                    return j
                if w == "with":
                    if heads:
                        kind = heads.pop()[0]
                        arms = arms or kind == "arm"
                        barline = barline or kind == "pat"  # `rcases .. with a | b`
                    elif term and not blocks:
                        return j  # R5 (S3 C1): an unowned `with` ends a term scope
                elif w in ("match", "cases", "cases'", "induction", "induction'"):
                    heads.append(("arm", _lb_line_indent(body, j)))
                elif w == "rcases":
                    heads.append(("pat", _lb_line_indent(body, j)))
                elif w in ("fun", "λ") and body[mw.end():].lstrip().startswith("|") or \
                        w == "first":
                    arms = True
                elif w == "if":
                    ifs += 1
                    thens += 1
                    doif += 1 if any(isdo for _, isdo in blocks) else 0
                elif w == "then":
                    if not thens:
                        return j
                    thens -= 1
                    if doif:
                        doif, doifs = doif - 1, doifs + 1
                elif w == "else":
                    if not ifs:
                        return j
                    ifs -= 1
                    doifs = max(0, doifs - 1)
                elif w in ("let", "have", "haveI", "letI"):
                    assigns += 1
                    iflet = re.search(r"(?<![\w'!?.])if$", body[max(0, j - 200):j].rstrip())
                    letbar = w == "let" and not iflet
                    if not iflet:
                        semis.append(_lb_line_indent(body, j))
                elif w in ("obtain", "set", "replace"):
                    if _LB_TACTIC_PRE.search(body[body.rfind("\n", 0, j) + 1:j]):
                        assigns += 1  # a tactic `obtain`/`set`/`replace .. :=`
                    barline = barline or w == "obtain"
                elif w in ("show", "suffices"):
                    froms += 1
                elif w == "from":
                    if froms:
                        froms -= 1
                    elif term:
                        return j
                elif w == "calc":
                    calcown, calcln = 1, _lb_line_indent(body, j)
                elif w in ("by", "do"):
                    if quant and w == "by" and not froms and not blocks:
                        return j
                    blocks.append((_lb_block_extent(body, mw.end()), w == "do"))
                    forln = forln and w != "do"
                elif w in ("use", "exists", "existsi", "generalize"):
                    useline = True
                elif w == "rintro":
                    barline = True
                elif w == "for":
                    forln = True
                j = mw.end()
                continue
            if ch in _LB_QUANT_CH:
                quants += 1
            elif ch == "|" and not body.startswith(("||", "|>"), j) and \
                    (j == 0 or body[j - 1] not in "|<"):
                if arms:
                    inpat = True
                elif letbar:
                    letbar = False  # a `do` `let pat := e | alt` owns its `| alt`
                elif not barline and bar:
                    return j
            elif body.startswith("=>", j):
                inpat = False
            elif ch == ",":
                if inpat or heads or useline or forln:
                    pass
                elif quants:
                    quants -= 1
                elif comma:
                    return j
            elif ch == ";":
                letbar = useline = barline = forln = False
                heads = []
                ifs, doifs = ifs - doifs, 0
                if semis:
                    semis.pop()
                elif term and semi and not blocks:
                    return j
        j += 1
    return n


def _lb_helper(seg: str, kw: str):
    """R2-F2/R4 (S1-R3-04, S4 R3-B2, S4 C2): a `let`/`have` helper `[rec] f <params> [: T]` (a plain
    name, not a `let` constructor pattern, followed by a parameter: a bracket group, typed or not,
    or a bare name) -> the match of its name, else None."""
    hm = re.match(rf"[ \t]*(?:rec[ \t]+)?({_LB_NAME})(?=[ \t]*[(\[{{⦃]|[ \t]+[A-Za-z_])", seg)
    if not hm or hm.group(1) in _LB_KEYWORDS or "." in hm.group(1) or \
            (kw == "let" and hm.group(1) in _LB_CTORS):
        return None
    return hm


def _lb_pat_segment(body: str, i: int, limit: int = 400) -> str:
    """R5 (S4 R4-B2): `_lb_segment` with the `pat` stops, except that a `let`/`have` inside the
    pattern's type (`have x : let _ := 0; T := e`) owns one `:=` and one `;`."""
    depth, j, end = 0, i, min(len(body), i + limit)
    own_a = own_s = 0
    while j < end:
        ch = body[j]
        if depth == 0:
            mw = re.match(r"(?:let|have)(?![\w'!?])", body[j:j + 5]) \
                if j == i or not (_LB_IDCH.match(body[j - 1]) or body[j - 1] == ".") else None
            if mw:
                own_a, own_s, j = own_a + 1, own_s + 1, j + mw.end()
                continue
            if body.startswith(":=", j) and own_a:
                own_a, j = own_a - 1, j + 2
                continue
            if ch == ";" and own_s:
                own_s, j = own_s - 1, j + 1
                continue
            if body.startswith((":=", "←", ";", "\n"), j):
                return body[i:j]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            if depth == 0:
                break
            depth -= 1
        j += 1
    return body[i:j]


def _lb_goals(seg: str) -> list[set[str]] | None:
    """R5 (S2-R4-05): the goals of an `rcases`/`obtain`/`rintro` pattern with `|` alternatives,
    as the set of names each goal binds (alternatives add goals; a tuple or sequence multiplies
    them). None without alternatives or past 16 goals."""
    if "|" not in seg:
        return None
    pos = 0

    def alts(close: str | None) -> list[set[str]]:
        nonlocal pos
        out: list[set[str]] = []
        cur: list[set[str]] = [set()]
        while pos < len(seg):
            ch = seg[pos]
            if close is not None and ch == close:
                pos += 1
                break
            if ch in CLOSE:
                pos += 1
                break
            if ch == "|":
                out, cur, pos = out + cur, [set()], pos + 1
                continue
            if ch in OPEN:
                pos += 1
                sub = alts(OPEN[ch])
                cur = [a | b for a in cur for b in sub][:64]
                continue
            if ch == ":" and not seg.startswith(":=", pos) and close is not None:
                while pos < len(seg) and seg[pos] != close:  # a type ascription binds nothing
                    pos += 1
                continue
            m = _LB_IDENT.match(seg, pos)
            if m and (pos == 0 or not _LB_IDCH.match(seg[pos - 1])):
                if "." not in m.group(0) and m.group(0) not in _LB_KEYWORDS:
                    cur = [a | {m.group(0)} for a in cur]
                pos = m.end()
                continue
            pos += 1
        return out + cur
    goals = alts(None)
    return goals if 1 < len(goals) <= 16 else None


def local_binders(body: str, header_end: int, kind: str,
                  possible: dict | None = None) -> dict[str, list[tuple[int, int]]]:
    """Per bare name, the body offsets [lo, hi) where it denotes a local of one Thm/Examples
    command (S1-3): each binder token itself and its lexical scope. Binders are the bracketed
    binders of a theorem/lemma/def/abbrev/example header (scope: the rest of the command),
    `∀`/`∃`/`fun`/`λ` binders, tactic-positioned `intro`/`intros`/`rintro`/`rename_i`/`ext`/
    `funext`/`next ... =>`/`case tag ... =>` names inside a `by` block, `obtain`/`rcases .. with`/
    `let`/`have`/`set` patterns (scope after the initializer; a helper's parameters only inside
    the helper; a `let rec` name also inside its own body), `if let` patterns (the `then` branch),
    `for x in xs, y in ys do` loop binders (the loop body), named `h :` hypotheses and match-arm
    patterns (scope: that arm). A `#guard` has no header binders. R5 (S2-R4-05/06): with
    `possible`, a scope Lean may or may not give the name (a `refine fun x => ?_` binder in the
    later tactics; a name bound by only some alternatives of an `rcases`/`obtain`/`rintro`
    pattern, past goals the following bullets do not map) is recorded there instead: such a use
    still counts for the discard check but earns no proof credit."""
    out: dict[str, list[tuple[int, int]]] = collections.defaultdict(list)
    depth_at, d = [], 0
    for ch in body:
        depth_at.append(d)
        d += 1 if ch in OPEN else -1 if ch in CLOSE else 0
    depth_at.append(d)
    # R2-F5: tactic mode is the inside of a `by` block at that block's own bracket depth.
    blocks = []
    for mb in _LB_BY_RE.finditer(body):
        eol = body.find("\n", mb.end())
        eol = len(body) if eol < 0 else eol
        if body[mb.end():eol].strip():
            col = _lb_block_col(body, mb.start())
        else:
            nxt = re.search(r"\n([ \t]*)\S", body[eol:])
            col = len(nxt.group(1)) if nxt else 0
        blocks.append((mb.end(), _lb_end(body, mb.end(), col), depth_at[mb.end()],
                       mb.group(1) == "do"))
    owners = list(_LB_ARM_OWNER.finditer(body))
    heads = list(_LB_WITH_HEAD.finditer(body))
    memo: dict[int, bool] = {}
    tmemo: dict[tuple, bool] = {}

    def in_block(i: int, do: bool = False) -> bool:
        return any(a <= i < b and depth_at[i] == dd and (do or not isdo)
                   for a, b, dd, isdo in blocks)

    def indent_of(i: int) -> int:
        ls = body.rfind("\n", 0, i) + 1
        line = body[ls:]
        return len(line) - len(line.lstrip(" \t"))

    def arm_term(b: int) -> bool:
        """R4 (S1-R3-03, S3 C3): an arm `|` at `b` is a term arm unless its owner is a `with` of a
        tactic (`cases`/`induction`/`rcases`/..., or a tactic-positioned `match`). A line-leading
        arm belongs to the nearest owner whose construct does not start deeper than the arm (R5,
        S4 R4-B5: a wrapped `with` counts from its head's line)."""
        if b in memo:
            return memo[b]
        memo[b] = True
        ls = body.rfind("\n", 0, b) + 1
        lead = not body[ls:b].strip()
        res = True
        for mo in reversed(owners):
            o = mo.start()
            if o >= b or depth_at[o] != depth_at[b]:
                continue
            hd = next((h for h in reversed(heads) if h.start() < o and
                       depth_at[h.start()] == depth_at[o]), None) if mo.group(1) else None
            at = hd.start() if hd is not None and hd.group(1) != "with" else o
            if lead and indent_of(at) > b - ls:
                continue
            if mo.group(1):
                if hd is None or hd.group(1) == "with":
                    res = not in_block(o)
                elif hd.group(1) == "match":
                    res = not tactic(hd.start(), True, do=True)
                else:
                    res = False
            break
        memo[b] = res
        return res

    def arrow_tactic(k: int) -> bool:
        """R4 (S4 R3-B5): the `=>` at `k` starts a tactic only when it ends a tactic arm, `next`
        or `case` (never a `fun`/`λ` binder list; R5, S4 R4-B6: a `next`/`case` named in a
        `fun` binder list, `fun next =>`, is no tactic)."""
        ls = body.rfind("\n", 0, k) + 1
        last = None
        for mo in _LB_ARROW_OWNER.finditer(body, ls, k):
            last = mo
        if last is None or last.group(1) in ("fun", "λ"):
            return False
        if last.group(1) and re.search(r"(?<![\w'!?.])(?:fun|λ)(?![\w'!?])[^=]*$",
                                       body[ls:last.start()]):
            return False
        return True if last.group(1) else not arm_term(last.start(2))

    def cont_line(e: int) -> bool:
        """R2-F5/R4: the non-blank line ending at `e` leaves a term open for the next line."""
        s = body[body.rfind("\n", 0, e) + 1:e].rstrip()
        if _LB_CONT_END.search(s):
            return True
        if s.endswith("=>"):
            return not arrow_tactic(body.rfind("\n", 0, e) + 1 + len(s) - 2)
        mw = _LB_CONT_WORD.search(s)
        if not mw:
            return False
        if mw.group(1) in ("then", "else"):
            i = body[:e].rstrip().rfind(mw.group(1))
            mi = next((x for x in reversed(list(re.finditer(r"(?<![\w'!?.])if(?![\w'!?])",
                                                            body[:i]))) if depth_at[x.start()] ==
                       depth_at[i]), None)
            return mi is not None and not tactic(mi.start(), True, do=True)
        return True

    def term_semi(s: int) -> bool:
        """R5 (S2-R4-04, S3 C4): the `;` at `s` ends a term `let`/`have` (it follows one with no
        other `;` between them on its line), so it is no tactic separator."""
        ls = body.rfind("\n", 0, s) + 1
        mk = None
        for mx in re.finditer(r"(?<![\w'!?.])(?:let|have)(?![\w'!?])|;", body[ls:s]):
            if depth_at[ls + mx.start()] == depth_at[s]:
                mk = mx
        return mk is not None and mk.group(0) != ";" and \
            not tactic(ls + mk.start(), True, do=True)

    def tactic(i: int, arrow: bool, do: bool = False) -> bool:
        key = (i, arrow, do)
        if key not in tmemo:
            tmemo[key] = False
            tmemo[key] = tactic_(i, arrow, do)
        return tmemo[key]

    def tactic_(i: int, arrow: bool, do: bool) -> bool:
        if not in_block(i, do):
            return False
        ls = body.rfind("\n", 0, i) + 1
        if not body[ls:i].strip():  # a line start continues the term the line above leaves open
            e = ls - 1
            while e > 0 and not body[body.rfind("\n", 0, e) + 1:e].strip():
                e = body.rfind("\n", 0, e)
            if e > 0 and cont_line(e):
                return False
        pre = body[ls:i]
        mp = _LB_TACTIC_PRE.search(pre)
        if mp:
            ms = re.search(r";[ \t]*$", pre)
            return ms is None or not term_semi(ls + ms.start())
        ma = _LB_TACTIC_PRE_ARROW.search(pre) if arrow else None
        return ma is not None and arrow_tactic(ls + ma.start())

    def ss_type(i: int) -> bool:
        """R5 (S3 C2, S2-R4-03): the binder at `i` sits in a `suffices`/`show` type, whose `by`
        ends its scope."""
        ls = body.rfind("\n", 0, i) + 1
        mk = None
        for mx in re.finditer(r"(?<![\w'!?.])(?:suffices|show|from|by|do)(?![\w'!?])|:=|;",
                              body[ls:i]):
            if depth_at[ls + mx.start()] <= depth_at[i]:
                mk = mx
        return mk is not None and mk.group(0) in ("suffices", "show")

    def add(seg_at: int, names, scope_lo, hi: int, maybe: bool = False) -> None:
        for name, off, gend in names:
            a = seg_at + off
            out[name].append((a, a + len(name)))
            lo = scope_lo if scope_lo is not None else seg_at + gend
            if lo < hi:
                if not maybe:
                    out[name].append((lo, hi))
                elif possible is not None:
                    possible[name].append((lo, hi))

    def bullets(after: int, c: int) -> list[tuple[int, int]]:
        """The consecutive `·` goal blocks at column `c` that start at the first non-blank line
        after `after`."""
        res: list[tuple[int, int]] = []
        j = after
        while True:
            mb = re.compile(r"\n([ \t]*)(\S)").search(body, j)
            if not mb or len(mb.group(1)) != c or mb.group(2) not in "·.":
                return res
            s = mb.start(2)
            res.append((s, _lb_end(body, s + 1, c + 1)))
            j = res[-1][1]
            if j >= len(body) or body[j] != "\n":
                return res

    def add_alts(seg_at: int, seg: str, names, lo: int, hi: int, kw: int) -> None:
        """R5 (S2-R4-05): a pattern with `|` alternatives. A name every goal binds scopes as
        usual. One bound by only some goals scopes over the following `·` blocks of exactly
        those goals (when one block follows per goal, or one per goal but the last, which then
        runs on in the rest of the enclosing block), and otherwise only possibly."""
        goals = _lb_goals(seg)
        if goals is None:
            add(seg_at, names, lo, hi)
            return
        shared = [x for x in names if all(x[0] in g for g in goals)]
        add(seg_at, shared, lo, hi)
        ls = body.rfind("\n", 0, kw) + 1
        c = kw - ls if re.fullmatch(r"[ \t]*(?:[·.][ \t]*)?", body[ls:kw]) else indent_of(kw)
        bl = bullets(body.find("\n", lo) if body.find("\n", lo) >= 0 else len(body), c)
        if len(bl) == len(goals) - 1:
            bl.append((bl[-1][1] if bl else lo, hi))
        for x in names:
            if x in shared:
                continue
            add(seg_at, [x], len(body), len(body))
            if len(bl) == len(goals):
                for k, g in enumerate(goals):
                    if x[0] in g:
                        add(seg_at, [x], bl[k][0], min(bl[k][1], hi))
            else:
                add(seg_at, [x], lo, hi, maybe=True)
    if kind != "#guard":
        rest = body[header_end:]
        skip = 0
        if kind != "example":
            mh = re.match(r"^\s*[^\s({\[⦃:]+", rest)
            skip = mh.end() if mh else 0
        stmt = rest[skip:].split(":=", 1)[0]
        add(header_end + skip, _lb_names(_first_colon_split(stmt)[0], brackets_only=True), None,
            len(body))
    for m in _LB_QUANT_RE.finditer(body):
        word = m.group(0) in ("fun", "λ")
        if word and body[m.end():].lstrip().startswith("|"):
            continue  # R4 (S4 R3-B4): every `fun |` arm, the first too, is an arm (`_LB_ARM_RE`)
        seg = _lb_segment(body, m.end(), _LB_STOPS["quant"])
        e = m.end() + len(seg)
        e += 1 if body.startswith((",", "↦"), e) else 0  # the binder's own `,` (`=>` owns none)
        hi = _lb_end_term(body, e, _lb_block_col(body, m.start()), assign=True,
                          quant=not word or ss_type(m.start()))
        names = _lb_names(seg, anon_inst=True)
        add(m.end(), names, None, hi)
        if word:
            # R5 (S2-R4-06): `refine fun x => ?_` leaves `x` in the new goal, so the later tactics
            # of the `refine`'s block may see it: a possible local there.
            ls = body.rfind("\n", 0, m.start()) + 1
            mr = None
            for mx in re.finditer(r"(?<![\w'!?.])refine'?(?![\w'!?])", body[ls:m.start()]):
                mr = mx
            if mr and re.search(r"\?[A-Za-z_]", body[e:hi]) and tactic(ls + mr.start(), True):
                add(m.end(), names, hi, _lb_end(body, ls + mr.end(),
                                                _lb_block_col(body, ls + mr.start())), maybe=True)
    for m in _LB_INTRO_RE.finditer(body):
        if not tactic(m.start(), arrow=m.group(0) not in ("ext",)):
            continue
        seg = _lb_segment(body, m.end(), _LB_STOPS["intro"])
        lo = m.end() + len(seg)
        if re.search(r"[)\]⟩][ \t]*\.", seg):
            continue  # R4 (S4 R3-B5): a projection `(f x).p` is never a binder pattern
        hi = _lb_end_term(body, lo, _lb_block_col(body, m.start()), term=False)
        add_alts(m.end(), seg, _lb_names(seg), lo, hi, m.start())
    for rx in (_LB_NEXT_RE, _LB_CASE_RE):
        for m in rx.finditer(body):
            if not tactic(m.start(), arrow=False):
                continue
            seg = _lb_segment(body, m.end(), _LB_STOPS["arm"])
            lo = m.end() + len(seg)
            if body.startswith("=>", lo):
                # R4 (S3 C4): the first name of every `case a | b ..` alternative is a tag.
                names = [x for x in _lb_names(seg) if rx is _LB_NEXT_RE or
                         not re.search(r"\|[ \t]*@?$", seg[:x[1]])]
                add(m.end(), names, lo + 2, _lb_end_term(
                    body, lo + 2, _lb_block_col(body, m.start(), strict=True), term=False))
    for m in _LB_FOR_RE.finditer(body):
        # R4 (S1-R3-05, S2-R3-4): `for x in xs do body` binds x in the loop body only. R5
        # (S2-R4-02/06, S4 R4-B4): every `pat in xs` clause binds, a typed `(x : T)` binds only
        # `x`, a membership proof `h :` prefix binds `h`, a constructor head is no binder, and
        # the body is a term unless the loop is a `do` statement.
        md = next((x for x in _LB_DO_RE.finditer(body, m.end())
                   if depth_at[x.start()] == depth_at[m.start()]), None)
        if md is None or "\n" in body[m.end():md.start()]:
            continue
        clauses, k0 = [], m.end()
        for k in range(m.end(), md.start() + 1):
            if k == md.start() or body[k] == "," and depth_at[k] == depth_at[m.start()]:
                clauses.append((k0, body[k0:k]))
                k0 = k + 1
        names, ok = [], True
        for at, cl in clauses:
            mi = re.search(r"(?<![\w'!?.])in(?![\w'!?])", cl)
            while mi and depth_at[at + mi.start()] != depth_at[m.start()]:
                mi = re.compile(r"(?<![\w'!?.])in(?![\w'!?])").search(cl, mi.end())
            if mi is None:
                ok = False
                break
            pat = re.sub(rf"^([ \t]*{_LB_NAME}[ \t]*):(?![=:])", r"\1 ", cl[:mi.start()])
            names += [(x[0], at - m.end() + x[1], x[2]) for x in _lb_names(pat, ctor_heads=True)]
        if not ok:
            continue
        ftac = tactic(m.start(), True, do=True)
        add(m.end(), names, md.end(), _lb_end_term(
            body, md.end(), _lb_block_col(body, m.start(), strict=True), term=not ftac,
            assign=not ftac, do_body=True))
    pats = [m for m in _LB_PAT_RE.finditer(body)
            if not m.group(0).startswith(("obtain", "rcases")) or tactic(m.start(), True)] + [
        m for m in _LB_SET_RE.finditer(body) if tactic(m.start(), arrow=False)]
    for m in pats:
        seg = _lb_pat_segment(body, m.end())
        p = m.end() + len(seg)
        kw, rec = m.group(0).split()[0], m.group(0).split()[1:2] == ["rec"]
        if kw == "set" and not body.startswith(":=", p):
            continue  # R2-F5: `set x := e` only
        col = _lb_block_col(body, m.start())
        if kw == "let" and re.search(r"(?<![\w'!?.])if$", body[max(0, m.start() - 200):m.start()]
                                     .rstrip()):
            # R2-F2 (S2-R2-04): `if let pat := e then A else B` binds pat in A only.
            names = _lb_names(seg, ctor_heads=True)
            e = _lb_end_term(body, p, col, comma=False, semi=False)  # stops at its own `then`
            if re.match(r"then(?![\w'!?])", body[e:e + 5]):
                add(m.end(), names, e + 4, _lb_end_term(body, e + 4, col, assign=True))
            else:
                add(m.end(), names, len(body), len(body))  # the binder tokens only
            continue
        hm = _lb_helper(seg, kw) if kw in ("let", "have") else None
        names = _lb_names(seg, anon_inst=True) if hm else _lb_names(seg, ctor_heads=kw == "let")
        # The initializer (`:= e`, `← e`, or a `:`-typed proof block) is not in scope: it runs to an
        # unowned depth-0 `;`, `,` or the next line back at the keyword's block column. R2-F4/R4
        # (S1-R3-01): a `by`/`do` block in it owns its `;`s, as a nested `let ..;` owns its own.
        # R2-N2: a type or initializer left open at the end of the line continues on the next one.
        eol = body.find("\n", p)
        eol = len(body) if eol < 0 else eol
        lo = _lb_end_term(body, p, col + 1, bar=False,
                          cont=seg.rstrip().endswith(":") and not body[p:eol].strip() or
                          re.search(r"(?::=?|←)[ \t]*$", body[p:eol]) is not None)
        if lo < len(body) and body[lo] in CLOSE:
            add(m.end(), names, len(body), len(body))  # the binder tokens only
            continue
        lo += 1 if lo < len(body) and body[lo] == ";" else 0
        # R2-F2/R4 (S4 R3-B1): a `let`/`have` scopes as a tactic or `do` statement only at a
        # tactic or statement position; anywhere else (a branch, arm or initializer term) it ends
        # at its enclosing arm, branch or separator.
        tac = kw in ("obtain", "rcases", "set") or tactic(m.start(), True, do=True)
        hi = _lb_end_term(body, lo, col, term=not tac, assign=not tac,
                          quant=not tac and ss_type(m.start()))
        if hm:
            # R2-F2: `let f (x : T) := ..` / `have h (x : T) : P x := ..`: the parameters are local
            # to the helper's own type and body; only the helper's name scopes after it (R4: a
            # `let rec` name also inside its own body; R5, S2-R4-02 / S4 R4-B3: not its signature).
            fn = [x for x in names if x[1] == hm.start(1)]
            add(m.end(), fn, p if rec else lo, hi)
            add(m.end(), [x for x in names if x[1] != hm.start(1)], None, lo)
        elif rec:
            add(m.end(), names, p, hi)
        elif kw in ("obtain", "rcases"):
            add_alts(m.end(), seg, names, lo, hi, m.start())
        else:
            add(m.end(), names, lo, hi)
    for m in _LB_HYP_RE.finditer(body):
        kw = m.group(0).split()[0]
        if kw not in ("if", "match") and not tactic(m.start(), True):
            continue  # R5 (S4 R4-B6): `cases`/`induction`/`by_cases`/`generalize` are tactics
        seg = _lb_segment(body, m.end(), _LB_STOPS["hyp"])
        lo = m.end() + len(seg)
        names = [(m.group(1), m.start(1) - m.end(), 0)]
        mg = re.search(rf"=[ \t]*({_LB_NAME})[ \t]*$", seg)
        if kw == "generalize" and mg:
            names.append((mg.group(1), mg.start(1), 0))
        # R4 (S4 R3-B3, S1-R3-03): an `if h :`/`match h :` in a term ends at its own scope's end.
        term = kw in ("if", "match") and not tactic(m.start(), True, do=True)
        hi = _lb_end_term(
            body, lo, _lb_block_col(body, m.start()), term=term, assign=term, own_if=kw == "if",
            head=kw in ("match", "cases", "induction") and body.startswith("with", lo),
            quant=term and ss_type(m.start()))
        if kw == "if" and not term:
            # R5 (S3 C3): a tactic `if h : c then .. else ..` binds `h` in its branches only, so
            # it ends at the first later line at or left of the `if`'s line that is no `else`.
            ind = indent_of(m.start())
            for ml in re.compile(r"\n([ \t]*)(\S+)").finditer(body, m.end(), hi):
                if len(ml.group(1)) <= ind and not re.match(r"else(?![\w'!?])", ml.group(2)):
                    hi = ml.start()
                    break
        add(m.end(), names, lo, hi)
    for m in _LB_ARM_RE.finditer(body):
        seg = _lb_segment(body, m.end(), _LB_STOPS["arm"])
        lo = m.end() + len(seg)
        if body.startswith("=>", lo):
            tags: list = []
            names = _lb_names(seg, ctor_heads=True, tags=tags)
            add(m.end(), tags, len(body), len(body))  # R2-F1: a bare tag hides only itself
            term = arm_term(m.start())
            add(m.end(), names, lo + 2, _lb_end_term(
                body, lo + 2, _lb_block_col(body, m.start(), strict=True), term=term, assign=term))
    return out


def _lb_local_at(local: dict, name: str, pos: int) -> bool:
    return any(lo <= pos < hi for lo, hi in local.get(name, ()))


_MODS_ONLY_LINE = re.compile(
    r"[ \t]*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|partial|unsafe|nonrec|public|meta)"
    r"(?![\w'!?])[ \t]*)+")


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
            # T1_PUBLIC / T1_PRIVATE (CI-META-V3.2.2): `private` among the def's own modifiers,
            # on its keyword line, a merged prefix line of the same command, or (S3-04) a
            # modifier-only line directly above it (`private` alone on its own line, which the
            # column-0 command split leaves as a separate command), across blank or comment-only
            # lines (S2-R2-06).
            cv = code_view(text, cl).split("\n")
            above = k = d["start"] - 1
            while k > 0 and (not cv[k - 1].strip() or _MODS_ONLY_LINE.fullmatch(cv[k - 1])):
                k -= 1  # S2-R2-06: blank (or comment-only) lines between modifiers and the def
                if cv[k].strip():
                    above = k
            head = "\n".join(cv[above:d["decl_line"]])
            private = re.search(rf"(?<![\w'!?.])private\s+(?:{MODS}|(?:public|meta)\s+|"
                                r"@\[[^\]]*\]\s*)*(?:def|abbrev)(?![\w'!?])", head) is not None
            spec_defs[d["name"]] = dict(file=rel, line=d["decl_line"], ret=rtype,
                                        err_ctors=sorted(ctors), private=private,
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
            maybe: dict = collections.defaultdict(list)
            local = local_binders(body, km.end(), kind, possible=maybe)

            def refs_in(text: str, at: int = 0, credit: bool = False) -> set:
                out = set()
                for mt in IDENT_RE.finditer(text):
                    tok = mt.group(0)
                    parts = tok.split(".")
                    # S1-3: a bare (or projected, `code.val`) local is not a Spec reference at its
                    # binder token or inside that binder's scope; anywhere else it still counts.
                    # R5 (S2-R4-06): a possible local counts for the discard check but earns no
                    # proof credit.
                    lead = not (mt.start() and text[mt.start() - 1] == ".") and (
                        _lb_local_at(local, parts[0], at + mt.start()) or
                        credit and _lb_local_at(maybe, parts[0], at + mt.start()))
                    for k in range(1 if lead else 0, len(parts)):
                        for n in by_short.get(parts[k], ()):
                            if len(by_short[parts[k]]) == 1 or mirror(spec_defs[n]["file"], rel) \
                                    or (k and parts[k - 1] == n.rsplit(".", 2)[-2]):
                                out.add(n)
                return out
            refs = refs_in(body)
            if not refs:
                continue
            crefs = refs_in(body, credit=True) if maybe else refs
            stmt, _, proof = body.partition(":=")
            concl_refs = proof_refs = set()
            if kind in ("theorem", "lemma"):
                concl = _first_colon_split(stmt)[1]
                concl_refs = refs_in(concl, len(stmt) - len(concl), True)
                proof_refs = refs_in(proof, len(stmt) + 2, True)
            ctors = set(re.findall(r"\.([A-Za-z_]\w*)", body))
            discard = discard_in(body)
            if discard and any(spec_defs[n]["ret"] == "Except" for n in refs):
                key = hashlib.sha256(f"{rel}\x1f{_norm(body)}".encode("utf-8")).hexdigest()
                sites[key] = f"{rel}:{c['head'] + 1}"
            decided = bool(re.search(r"(?<![\w'.])decide(?![\w'!?])", proof))
            for n in refs:
                f = feats[n]
                if discard and spec_defs[n]["ret"] == "Except":
                    f["discard_refs"] += 1
                if n not in crefs:
                    continue  # R5 (S2-R4-06): only possible-local uses: no proof credit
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
    t1_private = sum(1 for n, t in tiers.items() if t == TIERS[0] and spec_defs[n]["private"])
    return {"schema": "ci-proof-quality/1", "spec_defs": len(spec_defs),
            "except_fns": sum(1 for d in spec_defs.values() if d["ret"] == "Except"),
            "tier_counts": {t: hist.get(t, 0) for t in TIERS}, "tiers": tiers,
            # Report-only split of T1_CRITICAL (the total and every ratchet are unchanged).
            "t1_split": {"public": hist.get(TIERS[0], 0) - t1_private, "private": t1_private},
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
          f"T4={tc['T4_WELL_PROVED']} T1_PUBLIC={cur['t1_split']['public']} "
          f"T1_PRIVATE={cur['t1_split']['private']} "
          f"TIER_REGRESSIONS={len(regressions)} NEW_T1={len(new_t1)} "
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
        step("check_layering.py", rc == 0 and "MODULES=180 " in line and "EDGES=488 " in line,
             line[:90])
        rc, out = run(py + [layering, "--source-scan"], root, env, log)
    finally:
        if pinned_layering:
            pinned_layering.unlink(missing_ok=True)
    line = next((x for x in out.splitlines() if x.startswith("SOURCE_SCAN_FILES=")), "")
    step("check_layering.py --source-scan", rc == 0 and line.startswith("SOURCE_SCAN_FILES=180 "),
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
# CI-META-V3.2.2 R4 (Council R3): occurrence-level scope probes. In each text `NAME@L` marks an
# occurrence that must be a local (inside its binder's scope) and `NAME@R` one that must count as
# a Spec reference; the marks are removed before scanning. Seat 3 `p1`/`p2`, Seats 1/2/4, and R4
# class and Seat 3 C8 sub-rule controls. `--self-test` runs each through `commands` ->
# `CMD_KIND_RE` -> `local_binders` -> `_lb_local_at`.
_R4_SCOPE_PROBES = (
    ('san-tag', 'S3 sanity',
     'theorem a (e : Bool) : True := by\n  cases e with\n  | false => trivial\n'
     '  | ceUnsigned =>\n    have h : (ceUnsigned@R 0).isOk = true := rfl\n    trivial\n'),
    ('san-helper-param', 'S3 sanity',
     'theorem a : True := by\n  let f (ceUnsigned : Nat) := ceUnsigned@L\n'
     '  have h : (ceUnsigned@R 0).isOk = true := rfl\n  trivial\n'),
    ('san-header', 'S3 sanity',
     'theorem a (ceUnsigned : Nat → Except UCode Nat) : True := by\n'
     '  have h : (ceUnsigned@L 0).isOk = (ceUnsigned@L 0).isOk := rfl\n  trivial\n'),
    ('san-D2', 'S3 sanity',
     'theorem a : True ∧ True := by\n'
     '  have h := (⟨fun ceUnsigned : Nat => ceUnsigned@L, (ceUnsigned@R 0).isOk⟩ : (Nat → '
     'Nat) × Bool)\n  exact ⟨trivial, trivial⟩\n'),
    ('san-H1-intro', 'S3 sanity',
     'theorem a : (∀ n : Nat, n = n) ∧ True := ⟨by intro ceUnsigned; rfl, by have g := '
     '(ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('q-suffices-from', 'S3 F4-class',
     'theorem a : True := by\n'
     '  suffices h : ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L from (fun _ => '
     'trivial) (ceUnsigned@R 0).isOk\n  intro _; rfl\n'),
    ('q-suffices-by', 'S3 F4-class',
     'theorem a : True := by\n'
     '  suffices h : ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L by have g := '
     '(ceUnsigned@R 0).isOk; trivial\n  intro _; rfl\n'),
    ('q-show-from', 'S3 F4-class',
     'theorem a : ∀ n : Nat, n = n :=\n'
     '  show ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L from fun _ => (fun _ => rfl) '
     '(ceUnsigned@R 0).isOk\n'),
    ('fun-have-type-assign', 'S3 F4-class',
     'theorem a : True := by\n'
     '  have h : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L := by have g := '
     '(ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('fun-have-type-assign-term', 'S3 F4-class',
     'theorem a : True :=\n'
     '  have h : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L := (fun _ => rfl) '
     '(ceUnsigned@R 0).isOk\n  trivial\n'),
    ('fun-have-type-assign-nl', 'S3 F4-class',
     'theorem a : True := by\n'
     '  have h : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L :=\n'
     '    (fun _ => rfl) (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('fun-seqfocus', 'S3 F4-class',
     'theorem a : Nat → True := by\n'
     '  refine fun ceUnsigned => ?_ <;> have g := (ceUnsigned@P 0).isOk <;> trivial\n'),
    ('fun-calc-step', 'S3 F4-class',
     'theorem a : (id : Nat → Nat) = id := by\n'
     '  calc (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L := rfl\n'
     '    _ = id := by have g := (ceUnsigned@R 0).isOk; rfl\n'),
    ('fun-structinst-newline', 'S3 F4-class',
     '#guard ({ fst := fun ceUnsigned => ceUnsigned@L\n'
     '          snd := (ceUnsigned@R 0).isOk } : (Nat → Nat) × Bool).snd\n'),
    ('fun-structinst-comma', 'S3 F4-class',
     '#guard ({ fst := fun ceUnsigned => ceUnsigned@L, snd := (ceUnsigned@R 0).isOk } : '
     '(Nat → Nat) × Bool).snd\n'),
    ('fun-where-struct', 'S3 F4-class',
     'example : (Nat → Nat) × Bool where\n  fst := fun ceUnsigned => ceUnsigned@L\n'
     '  snd := (ceUnsigned@R 0).isOk\n'),
    ('fun-at', 'S3 F4-class',
     'theorem a (h : True) : True := by\n'
     '  simp only [show ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L from fun _ => '
     'rfl] at h; have g := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('H1-have', 'S3 F4-H1-class',
     'theorem a : True ∧ True := ⟨by have ceUnsigned := 1; trivial, by have g := '
     '(ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-obtain', 'S3 F4-H1-class',
     'theorem a (h : ∃ n : Nat, n = n) : True ∧ True := ⟨by obtain ⟨ceUnsigned, _⟩ := h; '
     'trivial, by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-rcases', 'S3 F4-H1-class',
     'theorem a (h : ∃ n : Nat, n = n) : True ∧ True := ⟨by rcases h with ⟨ceUnsigned, '
     '_⟩; trivial, by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-cases-arm', 'S3 F4-H1-class',
     'theorem a (x : Option Nat) : True ∧ True := ⟨by cases x with | none => trivial | '
     'some ceUnsigned => trivial, by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-by_cases', 'S3 F4-H1-class',
     'theorem a : True ∧ True := ⟨by by_cases ceUnsigned : True <;> trivial, by have g := '
     '(ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-next', 'S3 F4-H1-class',
     'theorem a (x : Option Nat) : True ∧ True := ⟨by cases x <;> next ceUnsigned => '
     'trivial, by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('H1-iff-obtain', 'S3 F4-H1-class',
     'theorem a (p : Prop) : (∃ n : Nat, p) ↔ p :=\n'
     '  ⟨fun h => by obtain ⟨ceUnsigned, hp⟩ := h; exact hp, fun hp => by have g := '
     '(ceUnsigned@R 0).isOk; exact ⟨0, hp⟩⟩\n'),
    ('H1-iff-obtain-multiline', 'S3 F4-H1-class',
     'theorem a (p : Prop) : (∃ n : Nat, p) ↔ p :=\n'
     '  ⟨fun h => by obtain ⟨ceUnsigned, hp⟩ := h; exact hp,\n'
     '   fun hp => by have g := (ceUnsigned@R 0).isOk; exact ⟨0, hp⟩⟩\n'),
    ('H1-set', 'S3 F4-H1-class',
     'theorem a : True ∧ True := ⟨by set ceUnsigned := 1; trivial, by have g := '
     '(ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('arm-tuple-match', 'S3 F4-class',
     '#guard (match (some 1 : Option Nat) with | none => 0 | some ceUnsigned => '
     'ceUnsigned@L, (ceUnsigned@R 0).isOk).2\n'),
    ('arm-tuple-funalt', 'S3 F4-class',
     '#guard ((fun | none => 0 | some ceUnsigned => ceUnsigned@L, (ceUnsigned@R 0).isOk) '
     ': (Option Nat → Nat) × Bool).2\n'),
    ('arm-semi-have', 'S3 F4-class',
     'theorem a (x : Option Nat) : True := by\n'
     '  have h := match x with | none => 0 | some ceUnsigned => ceUnsigned@L; have g := '
     '(ceUnsigned@R 0).isOk\n  trivial\n'),
    ('arm-semi-let-term', 'S3 F4-class',
     '#guard let h := match (some 1 : Option Nat) with | none => 0 | some ceUnsigned => '
     'ceUnsigned@L; (ceUnsigned@R 0).isOk\n'),
    ('arm-then-else', 'S3 F4-class',
     '#guard if true then match (some 1 : Option Nat) with | none => true | some '
     'ceUnsigned => ceUnsigned@L == 1 else (ceUnsigned@R 0).isOk\n'),
    ('hyp-match-semi', 'S3 F4-class',
     'theorem a (x : Nat) : True := by\n'
     '  have y := match ceUnsigned : x with | 0 => 1 | _ => 2; have g := (ceUnsigned@R '
     '0).isOk\n  trivial\n'),
    ('hyp-if-tuple', 'S3 F4-class',
     '#guard (if ceUnsigned : 1 = 1 then 0 else 1, (ceUnsigned@R 0).isOk).2\n'),
    ('F5-exact-newline-ext', 'S3 F5-class',
     'theorem a (ext : Bool → Bool) : Bool := by\n  exact\n    ext (ceUnsigned@R 0).isOk\n'),
    ('F5-fun-arrow-newline-ext', 'S3 F5-class',
     'theorem a : True := by\n  have h : (Bool → Bool) → Bool := fun ext =>\n'
     '    ext (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('F5-then-newline-ext', 'S3 F5-class',
     'theorem a (ext : Bool → Bool) : True := by\n  have h : Bool := if true then\n'
     '      ext (ceUnsigned@R 0).isOk\n    else false\n  trivial\n'),
    ('F5-refine-newline-intro', 'S3 F5-class',
     'theorem a (intro : Bool → True) : True := by\n  refine\n'
     '    intro (ceUnsigned@R 0).isOk\n'),
    ('F5-semicolon-ext-local', 'S3 F5-class',
     'theorem a (ext : Bool → Bool) : True := by\n'
     '  have h := true; exact (fun _ => trivial) <| ext (ceUnsigned@R 0).isOk\n'),
    ('tag-at-ctor', 'S3 F1-class',
     'theorem a (e : Option Nat) : True := by\n  cases e with\n  | none => trivial\n'
     '  | @ceUnsigned x =>\n    have h : (ceUnsigned@R 0).isOk = true := rfl\n    trivial\n'),
    ('tag-case-multi', 'S3 F1-class',
     'theorem a (e : Bool) : True := by\n  cases e\n  case false | ceUnsigned =>\n'
     '    have h : (ceUnsigned@R 0).isOk = true := rfl\n    trivial\n'),
    ('tag-case-single', 'S3 F1-class',
     'theorem a (e : Bool) : True := by\n  cases e\n  case ceUnsigned =>\n'
     '    have h : (ceUnsigned@R 0).isOk = true := rfl\n    trivial\n'
     '  case false => trivial\n'),
    ('tag-induction-ih', 'S3 F1-class',
     'theorem a (n : Nat) : True := by\n  induction n with\n  | zero => trivial\n'
     '  | ceUnsigned k ih => have h : (ceUnsigned@R 0).isOk = true := rfl; trivial\n'),
    ('tag-alt-pair', 'S3 F1-class',
     'theorem a (e : Bool) : True := by\n  cases e with\n'
     '  | ceUnsigned | false => have h : (ceUnsigned@R 0).isOk = true := rfl; trivial\n'),
    ('tag-paren', 'S3 F1-class',
     'theorem a (e : Bool) : True := by\n  match e with\n'
     '  | (ceUnsigned) => have h : (ceUnsigned@L 0) = (ceUnsigned@L 0) := rfl; trivial\n'),
    ('do-if-let-else', 'S3 F2-class',
     'def a : Id Bool := do\n'
     '  if true then let ceUnsigned := true; pure ceUnsigned@L else pure (ceUnsigned@R '
     '0).isOk\n'),
    ('where-indented', 'S3 F2-class',
     'theorem a : True := by\n  have ceUnsigned := 1\n  trivial\n'
     '  where aux : Bool := (ceUnsigned@R 0).isOk\n'),
    ('where-col0', 'S3 F2-class',
     'theorem a : True := by\n  have ceUnsigned := 1\n  trivial\nwhere\n'
     '  aux : Bool := (ceUnsigned@R 0).isOk\n'),
    ('first-intro-alt', 'S3 F4-class',
     'theorem a : Nat → True := by\n'
     '  first | intro ceUnsigned; exact trivial | exact fun _ => (fun _ => trivial) '
     '(ceUnsigned@R 0).isOk\n'),
    ('arm-intro-sameline', 'S3 F4-class',
     'theorem a (h : True ∨ True) : Nat → True := by\n'
     '  cases h with | inl a => intro ceUnsigned; trivial | inr b => exact fun _ => (fun '
     '_ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('iflet-elseif', 'S3 F2-class',
     '#guard if let some a := (none : Option Nat) then a == 0 else if let some ceUnsigned '
     ':= (some 1 : Option Nat) then ceUnsigned@L == 1 else (ceUnsigned@R 0).isOk\n'),
    ('iflet-multiline', 'S3 F2-class',
     '#guard\n  if let some ceUnsigned := (some 1 : Option Nat) then\n    ceUnsigned@L == 1\n'
     '  else\n    (ceUnsigned@R 0).isOk\n'),
    ('iflet-nested-if-then', 'S3 F2-class',
     '#guard if let some ceUnsigned := (some 1 : Option Nat) then if ceUnsigned@L == 1 '
     'then true else ceUnsigned@L == 2 else (ceUnsigned@R 0).isOk\n'),
    ('iflet-cond-uses-spec', 'S3 F2-class',
     '#guard if let some ceUnsigned := (ceUnsigned@R 0).toOption then ceUnsigned@L == 0 '
     'else false\n'),
    ('let-own-init', 'S3 F2-class',
     '#guard let ceUnsigned := (ceUnsigned@R 0).isOk; ceUnsigned@L\n'),
    ('letrec-own-init', 'S3 F2-class',
     '#guard let rec ceUnsigned : Nat → Nat := fun n => n; ceUnsigned@L 0 == 0\n'),
    ('U-fun-pipeleft', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) => id <| ceUnsigned@L) 0 == 0\n'),
    ('U-arm-pipeleft', 'S3 under-hide',
     '#guard (match (some 1 : Option Nat) with | some ceUnsigned => id <| ceUnsigned@L | '
     'none => 0) == 1\n'),
    ('U-quant-conj', 'S3 under-hide',
     'theorem a : ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L ∧ ceUnsigned@L = '
     'ceUnsigned@L := fun _ => ⟨rfl, rfl⟩\n'),
    ('U-fun-ite', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) => if ceUnsigned@L == 0 then ceUnsigned@L else '
     'ceUnsigned@L) 0 == 0\n'),
    ('U-intro-bullets', 'S3 under-hide',
     'theorem a : ∀ n : Nat, n = n ∧ n = n := by\n  intro ceUnsigned\n  constructor\n'
     '  · exact (rfl : ceUnsigned@L = ceUnsigned@L)\n'
     '  · exact (rfl : ceUnsigned@L = ceUnsigned@L)\n'),
    ('U-obtain-next', 'S3 under-hide',
     'theorem a (h : ∃ n : Nat, n = n) : ∃ n : Nat, n = n := by\n'
     '  obtain ⟨ceUnsigned, hx⟩ := h\n  exact ⟨ceUnsigned@L, hx⟩\n'),
    ('U-fun-by-multiline', 'S3 under-hide',
     'theorem a : ∀ n : Nat, n = n := fun ceUnsigned => by\n'
     '  have h : ceUnsigned@L = ceUnsigned@L := rfl\n  exact h\n'),
    ('U-fun-match', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) => match ceUnsigned@L with | 0 => ceUnsigned@L | _ '
     '=> ceUnsigned@L) 0 == 0\n'),
    ('U-refine-fun-nextline', 'S3 S3 residual (R5 S2-R4-06: possible local)',
     'theorem a : ∀ n : Nat, n = n := by\n  refine fun ceUnsigned => ?_\n'
     '  exact (rfl : ceUnsigned@P = ceUnsigned@P)\n'),
    ('U-fun-let-lines', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) =>\n  let a := 1\n  let b := 2\n'
     '  a + b + ceUnsigned@L) 0 == 3\n'),
    ('U-guard-lets-ite', 'S3 under-hide',
     '#guard\n  let ceUnsigned := 1\n  let k := if ceUnsigned@L == 1 then 2 else 3\n'
     '  k == 2 && ceUnsigned@L == 1\n'),
    ('U-fun-or', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Bool) => false || ceUnsigned@L) true\n'),
    ('U-fun-pipe-right', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) => 1 |> (· + ceUnsigned@L)) 0 == 1\n'),
    ('U-quant-stmt-multiline', 'S3 under-hide',
     'theorem a :\n    ∀ ceUnsigned : Nat,\n    ceUnsigned@L = ceUnsigned@L := fun _ => rfl\n'),
    ('U-rintro-alt', 'S3 under-hide',
     'theorem a : (∃ n : Nat, n = n) ∨ True → True := by\n  rintro (⟨ceUnsigned, h⟩ | h2)\n'
     '  · have : ceUnsigned@L = ceUnsigned@L := h\n    trivial\n  · trivial\n'),
    ('U-exists-forall', 'S3 under-hide',
     'theorem a : ∃ ceUnsigned : Nat, ceUnsigned@L = 0 ∧ ∀ y : Nat, y = y ∧ ceUnsigned@L '
     '= 0 := ⟨0, rfl, fun _ => ⟨rfl, rfl⟩⟩\n'),
    ('U-arm-tactic-semi', 'S3 under-hide',
     'theorem a (x : Option Nat) : True := by\n  cases x with\n  | none => trivial\n'
     '  | some ceUnsigned => have h : ceUnsigned@L = ceUnsigned@L := rfl; have k := '
     'ceUnsigned@L; trivial\n'),
    ('U-fun-anon-ctor', 'S3 under-hide',
     '#guard ((⟨fun (ceUnsigned : Nat) => ceUnsigned@L + ceUnsigned@L, 1⟩ : (Nat → Nat) × '
     'Nat).1 1) == 2\n'),
    ('U-have-term-nl', 'S3 under-hide',
     'theorem a : True :=\n  have ceUnsigned : True := trivial\n  ceUnsigned@L\n'),
    ('U-tactic-let', 'S3 under-hide',
     'theorem a : True := by\n  let ceUnsigned := 1\n  have : ceUnsigned@L = 1 := rfl\n'
     '  trivial\n'),
    ('U-do-bind', 'S3 under-hide',
     'def a : Id Nat := do\n  let ceUnsigned ← pure 1\n  let k := ceUnsigned@L + 1\n'
     '  pure (k + ceUnsigned@L)\n'),
    ('U-fun-calc', 'S3 under-hide',
     'theorem a : ∀ n : Nat, n = n := fun ceUnsigned =>\n'
     '  calc ceUnsigned@L = ceUnsigned@L := rfl\n    _ = ceUnsigned@L := rfl\n'),
    ('U-fun-structinst', 'S3 under-hide',
     '#guard (fun (ceUnsigned : Nat) => ({ fst := ceUnsigned@L, snd := ceUnsigned@L } : '
     'Nat × Nat)) 1 == (1, 1)\n'),
    ('U-fun-show-from', 'S3 under-hide',
     'theorem a : ∀ n : Nat, n = n := fun ceUnsigned => show ceUnsigned@L = ceUnsigned@L '
     'from rfl\n'),
    ('O-obtain-init', 'S3 over-hide',
     'theorem a : True := by\n'
     '  obtain ⟨ceUnsigned, h⟩ : ∃ b : Bool, b = b := ⟨(ceUnsigned@R 0).isOk, rfl⟩\n'
     '  trivial\n'),
    ('O-have-init', 'S3 over-hide',
     'theorem a : True := by\n  have ceUnsigned : Bool := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('O-set-init', 'S3 over-hide',
     'theorem a : True := by\n  set ceUnsigned := (ceUnsigned@R 0).isOk with h\n  trivial\n'),
    ('O-rcases-init', 'S3 over-hide',
     'theorem a : True := by\n'
     '  rcases (⟨(ceUnsigned@R 0).isOk, rfl⟩ : ∃ b : Bool, b = b) with ⟨ceUnsigned, h⟩\n'
     '  trivial\n'),
    ('O-match-discr', 'S3 over-hide',
     '#guard (match ceUnsigned@R 0 with | .ok ceUnsigned => ceUnsigned@L == 0 | .error _ '
     '=> false)\n'),
    ('O-intro-inner-by', 'S3 over-hide',
     'theorem a : True := by\n  have h : ∀ n : Nat, n = n := by intro ceUnsigned; rfl\n'
     '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-intro-inner-by-nl', 'S3 over-hide',
     'theorem a : True := by\n  have h : ∀ n : Nat, n = n := by\n    intro ceUnsigned\n'
     '    rfl\n  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-bullet-intro', 'S3 over-hide',
     'theorem a : (∀ n : Nat, n = n) ∧ True := by\n  constructor\n  · intro ceUnsigned; rfl\n'
     '  · exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-first-multiline', 'S3 over-hide',
     'theorem a : Nat → True := by\n  first\n  | intro ceUnsigned; exact trivial\n'
     '  | exact fun _ => (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-anon-multiline-aligned', 'S3 over-hide',
     'theorem a (p : Prop) : (∃ n : Nat, p) ↔ p :=\n  ⟨fun h => by\n'
     '      obtain ⟨ceUnsigned, hp⟩ := h\n      exact hp,\n    fun hp => by\n'
     '      have g := (ceUnsigned@R 0).isOk\n      exact ⟨0, hp⟩⟩\n'),
    ('O-stmt-let', 'S3 over-hide',
     'theorem a : let ceUnsigned := 1; ceUnsigned@L = 1 := by\n  intro _\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('O-header-pi-name', 'S3 over-hide',
     'theorem a (f : (ceUnsigned : Nat) → Nat) : True := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('O-header-inst-named', 'S3 over-hide',
     'theorem a [inst : Decidable ((ceUnsigned@R 0).isOk = true)] : True := trivial\n'),
    ('O-exists-conj-brackets', 'S3 over-hide',
     'theorem a : (∃ ceUnsigned : Nat, ceUnsigned@L = 0) ∧ (ceUnsigned@R 0).isOk = '
     '(ceUnsigned@R 0).isOk := ⟨⟨0, rfl⟩, rfl⟩\n'),
    ('O-case-then-sibling', 'S3 over-hide',
     'theorem a (x : Option Nat) : True := by\n  cases x\n  case some ceUnsigned => trivial\n'
     '  case none => exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-arm-multiline-sibling', 'S3 over-hide',
     'theorem a (x : Option Nat) : True := by\n  cases x with\n'
     '  | some ceUnsigned => trivial\n'
     '  | none => exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-arm-then-next-tactic', 'S3 over-hide',
     'theorem a (x : Option Nat) : True := by\n  have t : True := by\n    cases x with\n'
     '    | none => trivial\n    | some ceUnsigned => trivial\n'
     '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-fun-next-tactic', 'S3 over-hide',
     'theorem a : True := by\n  have f : Nat → Nat := fun ceUnsigned => ceUnsigned@L\n'
     '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-by_cases-scope-end', 'S3 over-hide',
     'theorem a : True := by\n  have t : True := by\n    by_cases ceUnsigned : True\n'
     '    · trivial\n    · trivial\n  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('O-with-at-step-tag', 'S3 F1-class',
     'theorem a (e : Option Nat) : True := by\n  induction e with\n  | none => trivial\n'
     '  | @some ceUnsigned => have h := (ceUnsigned@L, 0); trivial\n'),
    ('S4-B1-A1-match-by', 'S4-R3-B1',
     'theorem ciA1 : True := by\n'
     '  have h : Bool := match false with | true => let ceUnsigned := true; ceUnsigned@L '
     '| false => (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B1-A2-if-by', 'S4-R3-B1',
     'theorem ciA2 : True := by\n'
     '  have h : Bool := if false then let ceUnsigned := true; ceUnsigned@L else '
     '(ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B1-A5-let-semi-by', 'S4-R3-B1',
     'theorem ciA5 : True := by\n'
     '  have h : Bool := let ceUnsigned := true; ceUnsigned@L; have g := (ceUnsigned@R '
     '0).isOk\n  trivial\n'),
    ('S4-B1-H1-do-match', 'S4-R3-B1',
     'def ciH1 : Id Bool := do\n'
     '  match false with | true => let ceUnsigned := true; pure ceUnsigned@L | false => '
     'pure (ceUnsigned@R 0).isOk\n'),
    ('S4-B1-exact-match', 'S4-R3-B1',
     'theorem ciB1x : True := by\n'
     '  exact match false with | true => let ceUnsigned := true; trivial | false => (fun '
     '_ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('S4-B2-B10-forall-inst', 'S4-R3-B2',
     'theorem ciB10 : ∀ [Decidable (ceUnsigned@R 0 = .ok 0)], (ceUnsigned@R 0).isOk = '
     'true := fun _ => rfl\n'),
    ('S4-B2-B4-have-inst-first', 'S4-R3-B2',
     'theorem ciB4 : True := by\n'
     '  have helper [Decidable (ceUnsigned@R 0 = .ok 0)] : True := trivial\n'
     '  have h := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B2-fun-inst', 'S4-R3-B2',
     '#guard (fun [Decidable (ceUnsigned@R 0 = .ok 0)] => (ceUnsigned@R 0).isOk) '
     'inferInstance\n'),
    ('S4-B2-have-param-then-inst', 'S4-R3-B2',
     'theorem ciB2p : True := by\n'
     '  have helper (x : Nat) [Decidable (ceUnsigned@R 0 = .ok 0)] : (ceUnsigned@R '
     '0).isOk = true := rfl\n  trivial\n'),
    ('S4-B2-let-untyped-first', 'S4-R3-B2',
     'theorem ciB2u : True := by\n  let f (x) (ceUnsigned : Nat) := ceUnsigned@L + x\n'
     '  have h := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B2-named-inst-forall', 'S4-R3-B2-ctl',
     'theorem ciB2n : ∀ [inst : Decidable True], inst@L = inst@L := fun _ => rfl\n'),
    ('S4-B3-C1-show-semi', 'S4-R3-B3',
     'theorem ciC1 : True := by\n'
     '  have h := fun ceUnsigned : Nat => show Nat from ceUnsigned@L; have g := '
     '(ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B3-newline-let-semi', 'S4-R3-B3',
     'theorem ciC1b : True := by\n  have h := fun ceUnsigned : Nat =>\n'
     '    let k := ceUnsigned@L\n    k; have g := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B3-G13-if-hyp-semi', 'S4-R3-B3',
     '#guard let a := if ceUnsigned : (0 = 0) then true else false; (ceUnsigned@R 0).isOk\n'),
    ('S4-B3-if-hyp-in-arm', 'S4-R3-B3',
     '#guard (match false with | true => if ceUnsigned : (0 = 0) then true else false | '
     'false => (ceUnsigned@R 0).isOk)\n'),
    ('S4-B3-match-hyp-semi', 'S4-R3-B3',
     '#guard let a := match ceUnsigned : true with | true => true | false => false; '
     '(ceUnsigned@R 0).isOk\n'),
    ('S4-B3-if-hyp-branches-ctl', 'S4-R3-B3-ctl',
     '#guard if ceUnsigned : (0 = 0) then ceUnsigned@L = ceUnsigned@L else ceUnsigned@L = '
     'ceUnsigned@L\n'),
    ('S4-B4-D3-fun-bar-tag', 'S4-R3-B4',
     'theorem ciD3 : True := by\n'
     '  have f : Bool → Bool := fun | ceUnsigned => (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4-B4-fun-bar-ctor-head', 'S4-R3-B4',
     '#guard (fun | ceUnsigned a => (ceUnsigned@R 0).isOk | _ => true) 0\n'),
    ('S4-B4-fun-bar-arm2', 'S4-R3-B4',
     '#guard (fun | 0 => true | ceUnsigned => (ceUnsigned@R 0).isOk) 0\n'),
    ('S4-B4-fun-bar-payload-ctl', 'S4-R3-B4-ctl',
     '#guard (fun | some ceUnsigned => ceUnsigned@L | none => 0) none\n'),
    ('S4-B5-E7-intro', 'S4-R3-B5',
     'theorem ciE7 (intro : Bool → Bool) : Nat → Bool := by\n'
     '  exact fun _ => intro (ceUnsigned@R 0).isOk\n'),
    ('S4-B5-E7-rintro', 'S4-R3-B5',
     'theorem ciE7r (rintro : Bool → Bool) : Nat → Bool := by\n'
     '  exact fun _ => rintro (ceUnsigned@R 0).isOk\n'),
    ('S4-B5-E7-rename_i', 'S4-R3-B5',
     'theorem ciE7n (rename_i : Bool → Bool) : Nat → Bool := by\n'
     '  exact fun _ => rename_i (ceUnsigned@R 0).isOk\n'),
    ('S4-B5-exact-newline-intro', 'S4-R3-B5',
     'theorem ciE7m (intro : Bool → Bool) : Bool := by\n  exact\n'
     '    intro (ceUnsigned@R 0).isOk\n'),
    ('S4-B5-tactic-arm-intro-ctl', 'S4-R3-B5-ctl',
     'theorem ciE7c (h : True ∨ True) : Nat → True := by\n  cases h with\n'
     '  | inl a => intro ceUnsigned; have : ceUnsigned@L = ceUnsigned@L := rfl; trivial\n'
     '  | inr b => intro _; trivial\n'),
    ('S4-C2-let-bare-untyped', 'S4-C2-doc',
     'theorem ciC2 : True := by\n  let f (x : Nat) ceUnsigned := ceUnsigned@L\n  trivial\n'),
    ('S4-C4-cases-oneline-intro', 'S4-C4',
     'theorem ciC4 (h : True ∨ True) : Nat → True := by\n'
     '  cases h with | inl a => intro ceUnsigned; trivial | inr b => exact fun _ => (fun '
     '_ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('S4-C4-cases-oneline-let', 'S4-C4',
     'theorem ciC4b (h : True ∨ True) : True := by\n'
     '  cases h with | inl a => let ceUnsigned := 1; trivial | inr b => exact (fun _ => '
     'trivial) (ceUnsigned@R 0).isOk\n'),
    ('S1-arm', 'S1-R3-03',
     '#guard let x := match some 1 with | none => 0 | some ceUnsigned => ceUnsigned@L; '
     '(ceUnsigned@R 0).isOk\n'),
    ('S1-armComma', 'S1-R3-03',
     '#guard (match some 1 with | none => 0 | some ceUnsigned => ceUnsigned@L, '
     '(ceUnsigned@R 0).isOk).2\n'),
    ('S1-funArm', 'S1-R3-03',
     '#guard let f : Option Nat → Nat := fun | none => 0 | some ceUnsigned => '
     'ceUnsigned@L; (ceUnsigned@R 0).isOk\n'),
    ('S1-letBy', 'S1-R3-02',
     'theorem auditletBy : True := by\n'
     '  have b := if false then let ceUnsigned := true; ceUnsigned@L else (ceUnsigned@R '
     '0).isOk\n  trivial\n'),
    ('S1-letMatchBy', 'S1-R3-02',
     'theorem auditletMatchBy : True := by\n'
     '  have b := match false with | true => let ceUnsigned := true; ceUnsigned@L | false '
     '=> (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S1-haveInit', 'S1-R3-01',
     'theorem audithaveInit : True := by\n'
     '  have ceUnsigned := let x := 0; (ceUnsigned@R x).isOk\n  trivial\n'),
    ('S1-namedIf', 'S1-R3-03',
     '#guard let x := if ceUnsigned : True then true else false; (ceUnsigned@R 0).isOk\n'),
    ('S1-namedHave', 'S1-R3-04',
     'theorem auditnamedHave : True := by\n  have ok (ceUnsigned : Nat) : True := trivial\n'
     '  have b := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S1-haveFun', 'S1-R3-04',
     'theorem audithaveFun : True := by\n'
     '  have h : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L := by\n'
     '    have b := (ceUnsigned@R 0).isOk\n    rfl\n  trivial\n'),
    ('S1-bySemiNL', 'S1-R3-01',
     'theorem auditbySemiNL : True := by\n  have ceUnsigned : True :=\n'
     '    by skip; have g := (ceUnsigned@R 0).isOk; trivial\n  trivial\n'),
    ('S1-simpleLetInit', 'S1-R3-01',
     '#guard let ceUnsigned := let x : Int := 0; (ceUnsigned@R x).isOk; true\n'),
    ('S1-simpleLambda', 'S1-R3-04',
     '#guard let f := fun ceUnsigned : Nat => if let some x := some ceUnsigned@L then x '
     'else 0; (ceUnsigned@R 0).isOk\n'),
    ('S1-forLoop', 'S1-R3-05',
     'theorem auditforLoop : True := by\n  let b : Nat := Id.run do\n    let mut acc := 0\n'
     '    for ciProbeforLoop in [1, 2] do\n      acc := acc + ciProbeforLoop@L\n'
     '    return acc\n  trivial\n'),
    ('S1-letRec', 'S1-R3-05',
     'theorem auditletRec : True := by\n  let rec ciProbeletRec (n : Nat) : Nat :=\n'
     '    match n with\n    | 0 => 0\n    | k+1 => ciProbeletRec@L k\n  trivial\n'),
    ('S1-matchLocalNested', 'S1-R3-03',
     'theorem auditmatchLocalNested : True := by\n  have b := match some 0 with\n'
     '    | none => 0\n    | some ciProbematchLocalNested =>\n      match true with\n'
     '      | true => ciProbematchLocalNested@L\n      | false => 0\n  trivial\n'),
    ('S1-matchLocalNestedFun', 'S1-R3-03',
     'theorem auditmatchLocalNestedFun : True := by\n  let b : Option Nat → Nat := fun\n'
     '    | none => 0\n    | some ciProbematchLocalNestedFun =>\n      match true with\n'
     '      | true => ciProbematchLocalNestedFun@L\n      | false => 0\n  trivial\n'),
    ('S1-letNestedLocal', 'S1-R3-01',
     'theorem auditletNestedLocal : True := by\n'
     '  let f (ciProbeletNestedLocal : Nat) := let x := 1; ciProbeletNestedLocal@L + x\n'
     '  trivial\n'),
    ('S1-matchNested-oneline-ctl', 'S1-R3-03',
     '#guard (match some 0 with | none => 0 | some ceUnsigned => match true with | true '
     '=> ceUnsigned@L | false => 0)\n'),
    ('S1-forLoop-after', 'S1-R3-05',
     'def auditforAfter : Id Nat := do\n  let mut acc := 0\n  for ceUnsigned in [1, 2] do\n'
     '    acc := acc + ceUnsigned@L\n  return acc + ((ceUnsigned@R 0).isOk.toNat)\n'),
    ('S1-forLoop-input', 'S1-R3-05',
     'def auditforInput : Id Nat := do\n  let mut acc := 0\n'
     '  for ceUnsigned in [(ceUnsigned@R 0).isOk.toNat] do\n    acc := acc + ceUnsigned@L\n'
     '  return acc\n'),
    ('S1-letRec-after', 'S1-R3-05',
     'theorem auditletRecAfter : True := by\n'
     '  let rec go (ceUnsigned : Nat) : Nat := ceUnsigned@L\n'
     '  have h := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S1-letRec-name-ctl', 'S1-R3-05',
     '#guard let rec ceUnsigned : Nat → Nat := fun n => if n = 0 then 0 else ceUnsigned@L '
     '(n - 1); ceUnsigned@L 3 == 0\n'),
    ('S1-nonrec-init-ctl', 'S1-R3-05',
     '#guard let ceUnsigned := (ceUnsigned@R 0).isOk; ceUnsigned@L\n'),
    ('S2-forall-let-assign', 'S2-R3-2',
     'theorem s2q : ∀ ceUnsigned : Nat, let y := 0; ceUnsigned@L = ceUnsigned@L + y := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  intro _; rfl\n'),
    ('S2-forall-have-assign', 'S2-R3-2',
     'theorem s2qh : ∀ ceUnsigned : Nat, have y := 0; ceUnsigned@L = ceUnsigned@L + y := '
     'by\n  intro _; rfl\n'),
    ('S2-letrec-self', 'S2-R3-3',
     '#guard let rec ceUnsigned (n : Nat) : Nat := if n = 0 then 0 else ceUnsigned@L (n - '
     '1); ceUnsigned@L 2 == 0\n'),
    ('S2-for-binder', 'S2-R3-4',
     'def s2for (xs : List Nat) : Id Nat := do\n  let mut s := 0\n  for ceUnsigned in xs do\n'
     '    s := s + ceUnsigned@L\n  pure s\n'),
    ('S2-let-some-pattern', 'S2-R3-caveat',
     '#guard let some ceUnsigned := (some 1 : Option Nat) | false; ceUnsigned@L == 1\n'),
    ('S2-let-ctor-head-not-bound', 'S2-R3-caveat',
     'def s2some : Option Nat := do\n  let some (a : Nat) := (some 1 : Option Nat) | none\n'
     '  pure a@L\n'),
    ('X1-use-owns-comma', 'S3-C8-X1',
     'theorem a (h : ∃ n : Nat, n = n) : ∃ x y : Nat, x = y := by\n'
     '  obtain ⟨ceUnsigned, _⟩ := h; exists ceUnsigned@L, ceUnsigned@L\n'),
    ('X1-use-owns-comma-term', 'S3-C8-X1',
     '#guard (fun (ceUnsigned : Nat) => (by exists ceUnsigned@L, ceUnsigned@L : ∃ x y : '
     'Nat, x = y)) 0\n'),
    ('X2-match-heads-own-comma', 'S3-C8-X2',
     '#guard (fun (ceUnsigned : Nat) => match ceUnsigned@L, ceUnsigned@L with | _, _ => '
     'ceUnsigned@L) 0 == 0\n'),
    ('X3-let-ctor-pattern', 'S3-C8-X3',
     'def a : Option Nat := do\n'
     '  let some (ceUnsigned : Nat) := (some 1 : Option Nat) | none\n  pure ceUnsigned@L\n'),
    ('X6-init-open-eol', 'S3-C8-X6',
     'theorem a : True := by\n  have ceUnsigned : Bool :=\n  (ceUnsigned@R 0).isOk\n'
     '  trivial\n'),
    ('X8-nested-if-owns', 'S3-C8-X8',
     '#guard (fun (ceUnsigned : Nat) => if ceUnsigned@L == 0 then ceUnsigned@L else '
     'ceUnsigned@L) 0 == 0\n'),
    ('X8-nested-if-owns-let', 'S3-C8-X8',
     '#guard let ceUnsigned := 1; if ceUnsigned@L == 1 then ceUnsigned@L == 1 else '
     'ceUnsigned@L == 2\n'),
    ('T-intro-obtain-bar', 'R4-ctl',
     'theorem a (h : True ∨ True) : Nat → True := by\n  intro ceUnsigned\n'
     '  obtain h1 | h2 := h\n  · exact (fun _ => trivial) ceUnsigned@L\n'
     '  · exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-intro-rintro-bar', 'R4-ctl',
     'theorem a : Nat → True ∨ True → True := by\n  intro ceUnsigned\n'
     '  rintro h1 | h2 <;> exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-intro-cases-with', 'R4-ctl',
     'theorem a (h : True ∨ True) : Nat → True := by\n  intro ceUnsigned\n  cases h with\n'
     '  | inl a => exact (fun _ => trivial) ceUnsigned@L\n'
     '  | inr b => exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-intro-cases-oneline', 'R4-ctl',
     'theorem a (h : True ∨ True) : Nat → True := by\n'
     '  intro ceUnsigned; cases h with | inl a => exact (fun _ => trivial) ceUnsigned@L | '
     'inr b => exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-have-semi-tactic', 'R4-ctl',
     'theorem a : True := by\n'
     '  have ceUnsigned : Nat := 1; have k := ceUnsigned@L; trivial\n'),
    ('T-arm-comma-bracket', 'R4-ctl',
     'theorem a (x : Option Nat) : True := by\n  cases x with\n  | none => trivial\n'
     '  | some ceUnsigned => exact (fun _ => trivial) (⟨ceUnsigned@L, ceUnsigned@L⟩ : Nat '
     '× Nat)\n'),
    ('T-generalize-commas', 'R4-ctl',
     'theorem a (f : Nat → Nat) : Nat → True := by\n  intro ceUnsigned\n'
     '  generalize h1 : f 0 = x, h2 : f 1 = y\n  exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-tactic-if-hyp', 'R4-ctl',
     'theorem a (p : Prop) [Decidable p] : True := by\n  if ceUnsigned : p then\n'
     '    exact (fun _ => trivial) ceUnsigned@L\n  else\n'
     '    exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-term-if-hyp-exact', 'R4',
     'theorem a (p : Prop) [Decidable p] : True ∧ True := by\n'
     '  exact ⟨if ceUnsigned : p then (fun _ => trivial) ceUnsigned@L else trivial, (fun '
     '_ => trivial) (ceUnsigned@R 0).isOk⟩\n'),
    ('T-match-hyp-tactic', 'R4-ctl',
     'theorem a (x : Nat) : True := by\n  match ceUnsigned : x with\n'
     '  | 0 => exact (fun _ => trivial) ceUnsigned@L\n'
     '  | _ => exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-rcases-seqfocus', 'R4-ctl',
     'theorem a (h : ∃ n : Nat, n = n) : True := by\n  rcases h with ⟨ceUnsigned, _⟩ <;>\n'
     '    exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-nested-arm-payload', 'R4-ctl',
     'theorem a (x : Option Nat) (b : Bool) : True := by\n  cases x with\n'
     '  | none => trivial\n  | some ceUnsigned =>\n    cases b with\n'
     '    | true => exact (fun _ => trivial) ceUnsigned@L\n'
     '    | false => exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-nested-arm-sibling', 'R4',
     'theorem a (x : Option Nat) (b : Bool) : True := by\n  cases x with\n'
     '  | some ceUnsigned =>\n    cases b with\n    | true => trivial\n'
     '    | false => trivial\n  | none => exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('C-fun-calc-owns', 'R4-ctl',
     'theorem a : ∀ n : Nat, n = n := fun ceUnsigned =>\n'
     '  calc ceUnsigned@L = ceUnsigned@L := rfl\n    _ = ceUnsigned@L := rfl\n'),
    ('C-fun-let-owns-assign', 'R4-ctl',
     '#guard (fun (ceUnsigned : Nat) => let k := ceUnsigned@L; k + ceUnsigned@L) 0 == 0\n'),
    ('C-fun-have-type-own', 'R4-ctl',
     'theorem a : True := by\n'
     '  have h : ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L := fun _ => rfl\n'
     '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('C-exists-assign', 'R4',
     'theorem a : True := by\n'
     '  have h : ∃ ceUnsigned : Nat, ceUnsigned@L = 0 := ⟨0, (fun _ => rfl) (ceUnsigned@R '
     '0).isOk⟩\n  trivial\n'),
    ('C-show-from-fun', 'R4',
     'theorem a : True :=\n'
     '  show (fun ceUnsigned : Nat => ceUnsigned@L) = id from (fun _ => rfl) '
     '(ceUnsigned@R 0).isOk |> fun _ => trivial\n'),
    ('C-sum-owns-comma', 'R4-ctl',
     '#guard (fun (ceUnsigned : Nat) => (∑ i in [1, 2], i + ceUnsigned@L : Nat)) 0 == 3\n'),
    ('C-fun-anon-pattern', 'R4-ctl',
     '#guard (fun (⟨ceUnsigned, _⟩ : Nat × Nat) => ceUnsigned@L) (0, 0) == 0\n'),
    ('C-arm-then-else-own', 'R4-ctl',
     '#guard (match (some 1 : Option Nat) with | some ceUnsigned => if ceUnsigned@L == 1 '
     'then ceUnsigned@L else ceUnsigned@L | none => 0) == 1\n'),
    ('C-pipeleft-arm', 'S3-C6',
     '#guard (match (some 1 : Option Nat) with | some ceUnsigned => id <| ceUnsigned@L + '
     'ceUnsigned@L | none => 0) == 2\n'),
    ('C-let-semi-chain', 'R4-ctl',
     '#guard let ceUnsigned := 1; let k := ceUnsigned@L; have j := k; ceUnsigned@L + j == '
     '2\n'),
    ('C-let-else-multiline', 'R4-ctl',
     'def a : Option Nat := do\n  let ceUnsigned := 1\n'
     '  let some x := (some 2 : Option Nat)\n    | none\n  pure (x + ceUnsigned@L)\n'),
    ('C-do-for-hyp', 'R4-ctl',
     'def a (xs : List Nat) : Id Nat := do\n  let mut s := 0\n  for h : ceUnsigned in xs do\n'
     '    s := s + ceUnsigned@L\n  pure s\n'),
    ('C-where-header-param', 'R4-ctl',
     'def a (ceUnsigned : Nat) : Nat := go 0\nwhere go (i : Nat) : Nat := i + ceUnsigned@L\n'),
    ('C-where-tactic-local', 'R4',
     'theorem a : True := by\n  obtain ⟨ceUnsigned, _⟩ : ∃ n : Nat, n = n := ⟨0, rfl⟩\n'
     '  trivial\nwhere aux : Bool := (ceUnsigned@R 0).isOk\n'),
    ('C-quant-from-owned', 'R4-ctl',
     'theorem a : True := by\n'
     '  have h := show ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L from fun _ => rfl\n'
     '  trivial\n'),
    ('C-tag-at-bare', 'R4',
     'theorem a (e : Unit) : True := by\n  cases e with\n'
     '  | @ceUnsigned => exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('C-case-multi-binder', 'R4-ctl',
     'theorem a (e : Option Nat) : True := by\n  cases e\n'
     '  case none | some ceUnsigned => exact (fun _ => trivial) ceUnsigned@L\n'),
    ('C-helper-untyped-bare', 'S4-C2',
     'theorem a : True := by\n  let f ceUnsigned := ceUnsigned@L + 1\n'
     '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('C-letrec-helper-body', 'S1-R3-05',
     'theorem a : True := by\n'
     '  let rec ceUnsigned (n : Nat) : Nat := if n = 0 then 0 else ceUnsigned@L (n - 1)\n'
     '  exact (fun _ => trivial) (ceUnsigned@L 0)\n'),
    ('C-intro-projection', 'S4-R3-B5',
     'theorem a (intro : Bool → True) : True := by\n  intro (ceUnsigned@R 0).isOk\n'),
    ('C-arrow-fun-in-arm', 'S4-R3-B5',
     'theorem a (h : True ∨ True) (intro : Bool → True) : True := by\n  cases h with\n'
     '  | inl _ => exact (fun _ => intro (ceUnsigned@R 0).isOk) 0\n  | inr _ => trivial\n'),
    ('C-pipeleft-tactic-pos', 'S3-C5',
     'theorem a (ext : Bool → True) : True := by\n  exact id <| ext (ceUnsigned@R 0).isOk\n'),
    ('T-arm-tactic-semi-simp', 'R4-ctl',
     'theorem a (x : Option Nat) : True := by\n  cases x with\n  | none => trivial\n'
     '  | some ceUnsigned => simp only []; exact (fun _ => trivial) ceUnsigned@L\n'),
    ('T-arm-owner-indent', 'R4-ctl',
     'theorem a (x : Option Nat) (y : Option Nat) : True := by\n  cases x with\n  | none =>\n'
     '    have q : Nat := match y with\n      | some j => j\n      | none => 0\n    trivial\n'
     '  | some ceUnsigned => simp only []; exact (fun _ => trivial) ceUnsigned@L\n'),
    ('C-let-ctor-head-pattern', 'S2-R3-caveat',
     'def a : Option Nat := do\n  let (some x, y) := ((some 1 : Option Nat), 2) | none\n'
     '  pure (Option.getD (some@R x) y)\n'),
    ('C-arrow-fun-rintro', 'S4-R3-B5',
     'theorem a (rintro : Nat → True) : Nat → True := by\n'
     '  exact fun _ => rintro ceUnsigned@R\n'),
    ('C-arrow-fun-let', 'S4-R3-B5',
     'theorem a : True := by\n'
     '  have h := fun _ : Nat => let ceUnsigned := 1; ceUnsigned@L; have g := '
     '(ceUnsigned@R 0).isOk\n  trivial\n'),
    ('C-cont-exact-intro', 'S3-C5',
     'theorem a (intro : Nat → True) : True := by\n  exact\n    intro ceUnsigned@R\n'),
    ('C-cont-then-ext', 'S3-C5',
     'theorem a (ext : Nat → True) : True := by\n  have h : True := if true then\n'
     '      ext ceUnsigned@R\n    else trivial\n  trivial\n'),
    ('C-cont-fun-arrow-ext', 'S3-C5',
     'theorem a : True := by\n  have h : (Nat → True) → True := fun ext =>\n'
     '    ext ceUnsigned@R\n  trivial\n'),
    ('C-pipeleft-ext-bare', 'S3-C5',
     'theorem a (ext : Nat → True) : True := by\n  exact id <| ext ceUnsigned@R\n'),
    ('C-iflet-then-assign', 'R4-ctl',
     'theorem a (x : Option Nat) : (if let some ceUnsigned := x then ceUnsigned@L = '
     'ceUnsigned@L else True) := by\n  have g := (ceUnsigned@R 0).isOk\n  split <;> trivial\n'),
    ('R3-F5-block-guard-ext', 'R3 R2-F5',
     '#guard\n  let ext := fun (_ : Nat) => true\n  ext ceUnsigned@R\n'),
    ('R3-F5-set-no-assign', 'R3 R2-F5',
     'theorem a (set : Nat → True) : True := by\n  skip; set ceUnsigned@R\n'),
    ('R3-F6-within-word', 'R3 R2-F6',
     'theorem a (within : Bool → Prop) [DecidablePred within] : True := by\n'
     '  have h := if ceUnsigned : within (ceUnsigned@R 0).isOk then true else false\n'
     '  trivial\n'),
    ('R3-N2-same-col-type', 'R3 R2-N2',
     'theorem a : True := by\n  have ceUnsigned :\n  (ceUnsigned@R 0).isOk = true := rfl\n'
     '  trivial\n'),
)
# R4 class matrix: every binder kind (a term `X` or an inline tactic sequence `X`) in every
# sibling-separator context. `X` binds `ceUnsigned` and uses it inside its own scope (`@L`); the
# sibling's `(ceUnsigned 0).isOk` must count (`@R`). Lean parses a single-line nested `match` as
# owning every later arm of its line, so the `match h :` term inside an arm keeps `h` there.
_R4_MATRIX_TERM = {
    'fun': 'fun ceUnsigned : Nat => ceUnsigned@L == 0',
    'lam': 'λ ceUnsigned : Nat => ceUnsigned@L == 0',
    'let': 'let ceUnsigned := 1; ceUnsigned@L == 1',
    'have': 'have ceUnsigned := 1; ceUnsigned@L == 1',
    'letrec': 'let rec ceUnsigned : Nat → Nat := fun n => n; ceUnsigned@L 0 == 0',
    'iflet': 'if let some ceUnsigned := some 1 then ceUnsigned@L == 1 else false',
    'ifhyp': 'if ceUnsigned : 1 = 1 then decide (ceUnsigned@L = ceUnsigned@L) else true',
    'matchhyp': 'match ceUnsigned : 1 with | _ => decide (ceUnsigned@L = ceUnsigned@L)',
    'arm': 'match some 1 with | some ceUnsigned => ceUnsigned@L == 1 | none => false',
    'funbar': 'fun | some ceUnsigned => ceUnsigned@L == 1 | none => false',
    'forall': '∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L',
    'exists': '∃ ceUnsigned : Nat, ceUnsigned@L = 0',
}
_R4_MATRIX_TERM_CTX = {
    'semi-guard': '#guard let a := {X}; (ceUnsigned@R 0).isOk\n',
    'semi-tactic': ('theorem a : True := by\n  have h := {X}; have g := (ceUnsigned@R 0).isOk\n'
        '  trivial\n'),
    'comma': '#guard (({X}), (ceUnsigned@R 0).isOk).2\n',
    'comma-bare': '#guard ({X}, (ceUnsigned@R 0).isOk).2\n',
    'arm': '#guard (match false with | true => {X} | false => (ceUnsigned@R 0).isOk)\n',
    'else': '#guard (if false then {X} else (ceUnsigned@R 0).isOk)\n',
    'assign': ('theorem a : True := by\n'
        '  have h : ({X}) = ({X}) ∨ True := by have g := (ceUnsigned@R 0).isOk; exact '
        'Or.inr trivial\n  trivial\n'),
    'assign-bare': ('theorem a : True := by\n'
        '  have h : True ∨ {X} := by have g := (ceUnsigned@R 0).isOk; exact Or.inl '
        'trivial\n  trivial\n'),
    'from': ('theorem a : True :=\n'
        '  show True ∨ {X} from (fun _ => Or.inl trivial) (ceUnsigned@R 0).isOk |> fun _ '
        '=> trivial\n'),
    'seqfocus': ('theorem a : True := by\n'
        '  refine (fun _ => trivial) {X} <;> have g := (ceUnsigned@R 0).isOk <;> trivial\n'),
    'field-nl': '#guard ({{ fst := {X}\n          snd := (ceUnsigned@R 0).isOk }} : _ × Bool).snd\n',
    'dedent': ('theorem a : True := by\n  have h :=\n    {X}\n'
        '  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
}
_R4_MATRIX_TAC = {
    'intro': 'intro ceUnsigned; exact (fun _ => trivial) ceUnsigned@L',
    'intros': 'intros ceUnsigned; exact (fun _ => trivial) ceUnsigned@L',
    'rintro': 'rintro ceUnsigned; exact (fun _ => trivial) ceUnsigned@L',
    'rename_i': 'rename_i ceUnsigned; exact (fun _ => trivial) ceUnsigned@L',
    'funext': 'funext ceUnsigned; exact (fun _ => trivial) ceUnsigned@L',
    'obtain': 'obtain ⟨ceUnsigned, _⟩ := hx; exact (fun _ => trivial) ceUnsigned@L',
    'rcases': 'rcases hx with ⟨ceUnsigned, _⟩; exact (fun _ => trivial) ceUnsigned@L',
    'have': 'have ceUnsigned := 1; exact (fun _ => trivial) ceUnsigned@L',
    'let': 'let ceUnsigned := 1; exact (fun _ => trivial) ceUnsigned@L',
    'set': 'set ceUnsigned := 1 with hs; exact (fun _ => trivial) ceUnsigned@L',
    'by_cases': 'by_cases ceUnsigned : True <;> exact (fun _ => trivial) ceUnsigned@L',
    'cases-arm': ('cases x with | none => trivial | some ceUnsigned => exact (fun _ => trivial) '
        'ceUnsigned@L'),
    'match-arm': ('match x with | none => trivial | some ceUnsigned => exact (fun _ => trivial) '
        'ceUnsigned@L'),
    'next': 'cases x <;> next ceUnsigned => exact (fun _ => trivial) ceUnsigned@L',
    'case': 'cases x; case some ceUnsigned => exact (fun _ => trivial) ceUnsigned@L',
    'ifhyp': 'if ceUnsigned : True then exact (fun _ => trivial) ceUnsigned@L else trivial',
    'generalize': 'generalize ceUnsigned : (1 : Nat) = k; exact (fun _ => trivial) ceUnsigned@L',
}
_R4_MATRIX_TAC_CTX = {
    'comma': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) : True ∧ True := ⟨by {X}, by '
        'have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    'comma-nl': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) : True ∧ True :=\n  ⟨by {X},\n'
        '   by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    'else': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) (b : Bool) : True :=\n'
        '  if b then by {X} else (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    'arm': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) (b : Bool) : True :=\n'
        '  match b with | true => by {X} | false => (fun _ => trivial) (ceUnsigned@R '
        '0).isOk\n'),
    'dedent': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) : True := by\n'
        '  have t : True := by\n    {X}\n  exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    'where': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) : True := by\n  {X}\n'
        'where aux : Bool := (ceUnsigned@R 0).isOk\n'),
    'first': ('theorem a (x : Option Nat) (hx : ∃ n : Nat, n = n) : True := by\n'
        '  first | {X} | exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
}


def _r4_scope_probes() -> list[tuple[str, str, str]]:
    out = list(_R4_SCOPE_PROBES)
    for k, x in _R4_MATRIX_TERM.items():
        for c, t in _R4_MATRIX_TERM_CTX.items():
            t = t.replace("{X}", x).replace("{{", "{").replace("}}", "}")
            if (k, c) == ("matchhyp", "arm"):
                t = t.replace("ceUnsigned@R 0", "ceUnsigned@L 0")
            out.append((f"M-term-{k}-{c}", "R4 class matrix", t))
    for k, x in _R4_MATRIX_TAC.items():
        for c, t in _R4_MATRIX_TAC_CTX.items():
            out.append((f"M-tac-{k}-{c}", "R4 class matrix", t.replace("{X}", x)))
    return out


# CI-META-V3.2.2 R5 (Council R4: S2-R4-01..06, S3 C1..C5, S4 R4-B1..B6): every reviewer probe
# and its control, verbatim (Seat 2 from its verdict; Seat 4 and Seat 3 from their reviews). A
# `NAME@P` mark is a possible local (S2-R4-06): it counts for the discard check (no `@L`) but
# earns no proof credit (no `@R`).
_R5_SCOPE_PROBES = (
    ('S2R4-for', 'S2-R4',
     'def ciForTyped : Id Nat := do\n  let mut s := 0\n'
     '  for (x : Fin ((ceUnsigned@R 0).isOk.toNat + 1)) in [0] do\n    s := s + x.val\n'
     '  return s\n'),
    ('S2R4-for-ctl', 'S2-R4 control',
     'def ciForTyped : Id Nat := do\n  let mut s := 0\n'
     '  for hx : (x : Fin ((ceUnsigned@R 0).isOk.toNat + 1)) in [0] do\n    s := s + x.val\n'
     '  return s\n'),
    ('S2R4-rec', 'S2-R4',
     'def ciRecTyped : Nat :=\n'
     '  let rec ceUnsigned (n : Nat) (x : Fin ((ceUnsigned@R 0).isOk.toNat + 1)) : Nat :=\n'
     '    match n with\n    | 0 => x.val\n    | k+1 => ceUnsigned@L k x\n  ceUnsigned@L 1 0\n'),
    ('S2R4-rec-ctl', 'S2-R4 control',
     'def ciRecTyped : Nat :=\n'
     '  let rec ciLocal (n : Nat) (x : Fin ((ceUnsigned@R 0).isOk.toNat + 1)) : Nat :=\n'
     '    match n with\n    | 0 => x.val\n    | k+1 => ciLocal@L k x\n  ciLocal@L 1 0\n'),
    ('S2R4-first', 'S2-R4',
     '#guard (match (none : Option Nat) with | some ceUnsigned => if let some k := some'
     ' ceUnsigned@L then k == 0 else false | none => (ceUnsigned@R 0).isOk)\n'),
    ('S2R4-first-ctl', 'S2-R4 control',
     '#guard (match (none : Option Nat) with | some ciLocal => if let some k := some'
     ' ciLocal@L then k == 0 else false | none => (ceUnsigned@R 0).isOk)\n'),
    ('S2R4-rcases', 'S2-R4',
     'theorem ciBranches (h : (∃ n : Nat, n = n) ∨ True) : True := by\n'
     '  rcases h with ⟨ceUnsigned, heq⟩ | ht\n  · have : ceUnsigned@L = ceUnsigned@L := heq\n'
     '    trivial\n  · have g := (ceUnsigned@R 0).isOk\n    exact ht\n'),
    ('S2R4-rcases-ctl', 'S2-R4 control',
     'theorem ciBranches (h : (∃ n : Nat, n = n) ∨ True) : True := by\n'
     '  rcases h with ⟨ciLocal, heq⟩ | ht\n  · have : ciLocal@L = ciLocal@L := heq\n'
     '    trivial\n  · have g := (ceUnsigned@R 0).isOk\n    exact ht\n'),
    ('S2R4-suffices', 'S2-R4',
     'theorem ciSuffices : (id : Nat → Nat) = id := by\n'
     '  suffices h : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned@L by\n'
     '    have g := (ceUnsigned@R 0).isOk\n    exact h\n  rfl\n'),
    ('S2R4-suffices-ctl', 'S2-R4 control',
     'theorem ciSuffices : (id : Nat → Nat) = id := by\n'
     '  suffices h : (id : Nat → Nat) = fun ciLocal => ciLocal@L by\n'
     '    have g := (ceUnsigned@R 0).isOk\n    exact h\n  rfl\n'),
    ('S2R4-comment', 'S2-R4',
     '#guard let f := fun ceUnsigned : Nat => if /- note -/ let some x := some ceUnsigned@L'
     ' then x else 0; (ceUnsigned@R 0).isOk\n'),
    ('S2R4-comment-ctl', 'S2-R4 control',
     '#guard let f := fun ciLocal : Nat => if /- note -/ let some x := some ciLocal@L then'
     ' x else 0; (ceUnsigned@R 0).isOk\n'),
    ('S2R4-byfield', 'S2-R4',
     '#guard ({ fst := fun ceUnsigned => by\n            exact ceUnsigned@L\n'
     '          snd := (ceUnsigned@R 0).isOk } : (Nat → Nat) × Bool).snd\n'),
    ('S2R4-byfield-ctl', 'S2-R4 control',
     '#guard ({ fst := fun ciLocal => by\n            exact ciLocal@L\n'
     '          snd := (ceUnsigned@R 0).isOk } : (Nat → Nat) × Bool).snd\n'),
    ('S2R4-byassign', 'S2-R4',
     'theorem ciByAssign : True := by\n'
     '  have h : (id : Nat → Nat) = fun ceUnsigned => by exact ceUnsigned@L := by\n'
     '    have g := (ceUnsigned@R 0).isOk\n    rfl\n  trivial\n'),
    ('S2R4-byassign-ctl', 'S2-R4 control',
     'theorem ciByAssign : True := by\n'
     '  have h : (id : Nat → Nat) = fun ciLocal => by exact ciLocal@L := by\n'
     '    have g := (ceUnsigned@R 0).isOk\n    rfl\n  trivial\n'),
    ('S2R4-bar_obtain', 'S2-R4',
     'theorem ciBarline (h : True ∨ True) : True := by\n'
     '  cases h with | inl ceUnsigned => obtain h2 := ceUnsigned@L; trivial | inr b => have'
     ' g := (ceUnsigned@R 0).isOk; trivial\n'),
    ('S2R4-bar_obtain-ctl', 'S2-R4 control',
     'theorem ciBarline (h : True ∨ True) : True := by\n'
     '  cases h with | inl ciLocal => obtain h2 := ciLocal@L; trivial | inr b => have g :='
     ' (ceUnsigned@R 0).isOk; trivial\n'),
    ('S2R4-bar_rcases', 'S2-R4',
     'theorem ciRcasesArm (h : True ∨ True) : True := by\n'
     '  cases h with | inl ceUnsigned => rcases ceUnsigned@L with h2; trivial | inr b =>'
     ' have g := (ceUnsigned@R 0).isOk; trivial\n'),
    ('S2R4-bar_rcases-ctl', 'S2-R4 control',
     'theorem ciRcasesArm (h : True ∨ True) : True := by\n'
     '  cases h with | inl ciLocal => rcases ciLocal@L with h2; trivial | inr b => have g'
     ' := (ceUnsigned@R 0).isOk; trivial\n'),
    ('S2R4-nested_let', 'S2-R4',
     'theorem ciNestedTerm : True := by\n'
     '  have h := let a := 0; let ceUnsigned := a; ceUnsigned@L; have g := (ceUnsigned@R'
     ' 0).isOk\n  trivial\n'),
    ('S2R4-nested_let-ctl', 'S2-R4 control',
     'theorem ciNestedTerm : True := by\n'
     '  have h := let a := 0; (let ceUnsigned := a; ceUnsigned@L); have g := (ceUnsigned@R'
     ' 0).isOk\n  trivial\n'),
    ('S2R4-arrow', 'S2-R4',
     'theorem ciShadow : True := by\n'
     '  have f := fun next : Nat => let ceUnsigned := true; ceUnsigned@L; have g :='
     ' (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S2R4-arrow-ctl', 'S2-R4 control',
     'theorem ciShadow : True := by\n'
     '  have f := fun x : Nat => let ceUnsigned := true; ceUnsigned@L; have g :='
     ' (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S2R4-arrow2', 'S2-R4',
     'theorem ciArrow (intro : Bool → True) : Nat → True := by\n'
     '  exact fun next => intro (Except.isOk (ceUnsigned@R 0))\n'),
    ('S2R4-arrow2-ctl', 'S2-R4 control',
     'theorem ciArrow (intro : Bool → True) : Nat → True := by\n'
     '  exact fun x => intro (Except.isOk (ceUnsigned@R 0))\n'),
    ('S2R4-stmt', 'S2-R4',
     'theorem ciStmt : (id : Nat → Nat) = fun ceUnsigned => by exact ceUnsigned@L := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S2R4-stmt-ctl', 'S2-R4 control',
     'theorem ciStmt : (id : Nat → Nat) = (fun ceUnsigned => by exact ceUnsigned@L) := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S2R4-stmtDo', 'S2-R4',
     'theorem ciStmtDo : (pure : Nat → Id Nat) = fun ceUnsigned => do pure ceUnsigned@L :='
     ' by\n  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S2R4-stmtDo-ctl', 'S2-R4 control',
     'theorem ciStmtDo : (pure : Nat → Id Nat) = (fun ceUnsigned => do pure ceUnsigned@L)'
     ' := by\n  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S2R4-first-paren', 'S2-R4 control',
     '#guard (match (none : Option Nat) with | some ceUnsigned => (if let some k := some'
     ' ceUnsigned@L then k == 0 else false) | none => (ceUnsigned@R 0).isOk)\n'),
    ('S4R4-REG1-by-stmt', 'S4 R4-B1',
     'theorem a : (fun (_ : Nat) => trivial) = fun ceUnsigned@L => by trivial := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S4R4-REG2-do-stmt', 'S4 R4-B1',
     'theorem a : (pure : Nat → Id Nat) = fun ceUnsigned@L => do pure ceUnsigned@L := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S4R4-REG3-calc-stmt', 'S4 R4-B1',
     'theorem a : (fun (_ : Nat) => (rfl : 0 = 0)) = fun ceUnsigned@L : Nat => calc 0 = 0'
     ' := rfl := by\n  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S4R4-B3-by-have-type', 'S4 R4-B1',
     'theorem a : True := by\n'
     '  have h : (fun (_ : Nat) => trivial) = fun ceUnsigned@L => by trivial := by have g'
     ' := (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('S4R4-B3b-do-have-type', 'S4 R4-B1',
     'theorem a : True := by\n'
     '  have h : (pure : Nat → Id Nat) = fun ceUnsigned@L => do pure ceUnsigned@L := by'
     ' have g := (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('S4R4-B3c-by-show-from', 'S4 R4-B1',
     'theorem a : (fun (_ : Nat) => trivial) = fun ceUnsigned@L => by trivial :=\n'
     '  show (fun (_ : Nat) => trivial) = fun ceUnsigned@L => by trivial from (fun _ =>'
     ' rfl) (ceUnsigned@R 0).isOk\n'),
    ('S4R4-A4-calc-have-type', 'S4 R4-B1',
     'theorem a : True := by\n'
     '  have h : (fun (_ : Nat) => (rfl : 0 = 0)) = fun ceUnsigned@L : Nat => calc 0 = 0 :='
     ' rfl := by have g := (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('S4R4-A4-calc-multiline-ctl', 'S4 R4-B1 control',
     'theorem a : True := by\n'
     '  have h : ∀ ceUnsigned@L : Nat, ceUnsigned@L = ceUnsigned@L := fun ceUnsigned@L =>\n'
     '    calc ceUnsigned@L = ceUnsigned@L := rfl\n      _ = ceUnsigned@L := rfl\n  trivial\n'),
    ('S4R4-B4a-exists-semi', 'S4 R4-B1',
     'theorem a : (∃ n : Nat, n = 0 ∧ n = 0) ∧ True :=\n'
     '  ⟨by have ceUnsigned@L := 1; exists 0; exact ⟨rfl, rfl⟩, by have g := (ceUnsigned@R'
     ' 0).isOk; trivial⟩\n'),
    ('S4R4-B4a-use-ctl', 'S4 R4-B1 control',
     'theorem a : ∃ n m : Nat, n = m := by\n'
     '  have ceUnsigned@L := 1; use ceUnsigned@L, ceUnsigned@L\n'),
    ('S4R4-B4b-rcases-alt-comma', 'S4 R4-B1',
     'theorem a (h : True ∨ True) : True ∧ True :=\n'
     '  ⟨by have ceUnsigned@L := 1; rcases h with a | b <;> trivial, by have g :='
     ' (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('S4R4-B4c-obtain-first', 'S4 R4-B1',
     'theorem a (h : ∃ n : Nat, n = n) : Nat → True := by\n'
     '  first | intro ceUnsigned@L; obtain ⟨y, _⟩ := h; contradiction | exact fun _ => (fun'
     ' _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('S4R4-B4d-set-with-first', 'S4 R4-B1',
     'theorem a : Nat → True := by\n'
     '  first | intro ceUnsigned@L; set y := 1 with hy; contradiction | exact fun _ => (fun'
     ' _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('S4R4-B4e-set-with-cases', 'S4 R4-B1',
     'theorem a (x : Option Nat) : True := by\n'
     '  cases x with | some ceUnsigned@L => set y := 1 with hy; trivial | none => exact'
     ' (fun _ => trivial) (ceUnsigned@R 0).isOk\n'),
    ('S4R4-B6-do-if-else', 'S4 R4-B1',
     'def a : Bool → Id Bool :=\n'
     '  if false then fun ceUnsigned@L => do if true then pure (); pure ceUnsigned@L else'
     ' fun _ => pure (ceUnsigned@R 0).isOk\n'),
    ('S4R4-B6-do-if-else-ctl', 'S4 R4-B1 control',
     'def a (ceUnsigned : Nat) : Id Nat := do\n'
     '  if ceUnsigned@L = 0 then pure 1 else pure ceUnsigned@L\n'),
    ('S4R4-B1-nl-let-init', 'S4 R4-B2',
     'theorem a : True := by\n  have ceUnsigned@L : Bool :=\n    let x :=\n'
     '      0; (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4R4-B1b-nl-let-guard', 'S4 R4-B2',
     '#guard\n  let ceUnsigned@L :=\n    let x :=\n      0; (ceUnsigned@R 0).isOk\n'
     '  ceUnsigned@L\n'),
    ('S4R4-B2-let-in-type', 'S4 R4-B2',
     'theorem a : True := by\n'
     '  have ceUnsigned@L : let _ := 0; Bool := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4R4-B2-let-in-type-ctl', 'S4 R4-B2 control',
     'theorem a : True := by\n  have ceUnsigned@L : let _ := 0; Bool := true\n'
     '  have g := ceUnsigned@L\n  trivial\n'),
    ('S4R4-B5-ctor-literal', 'S4 R4-B3',
     'theorem a (e : Nat) : True := by\n  cases e with\n'
     '  | ceUnsigned 0 => have h := (ceUnsigned@R 0).isOk; trivial\n  | _ => trivial\n'),
    ('S4R4-B5-ctor-list', 'S4 R4-B3',
     'theorem a (e : Nat) : True := by\n  cases e with\n'
     '  | ceUnsigned [] => have h := (ceUnsigned@R 0).isOk; trivial\n  | _ => trivial\n'),
    ('S4R4-B5b-ctor-struct', 'S4 R4-B3',
     'theorem a (e : Nat) : True := by\n  cases e with\n'
     '  | ceUnsigned { a := x } => have h := (ceUnsigned@R 0).isOk; trivial\n'
     '  | _ => trivial\n'),
    ('S4R4-B5-ctor-string', 'S4 R4-B3',
     'theorem a (e : Nat) : True := by\n  cases e with\n'
     '  | ceUnsigned "s" => have h := (ceUnsigned@R 0).isOk; trivial\n  | _ => trivial\n'),
    ('S4R4-B5-var-ctl', 'S4 R4-B3 control',
     '#guard (match some 1 with | some ceUnsigned@L => ceUnsigned@L == 1 | none =>'
     ' (ceUnsigned@R 0).isOk)\n'),
    ('S4R4-B10a-letrec-sig', 'S4 R4-B3',
     'theorem a : True := by\n'
     '  let rec ceUnsigned@L (n : Nat) : (ceUnsigned@R 0).isOk = true → Nat := fun _ =>\n'
     '    match n with | 0 => 0 | k + 1 => ceUnsigned@L k rfl\n  trivial\n'),
    ('S4R4-B10b-letrec-sig-nohelper', 'S4 R4-B3',
     'theorem a : True := by\n'
     '  let rec ceUnsigned@L : (ceUnsigned@R 0).isOk = true → Nat → Nat := fun _ n =>\n'
     '    match n with | 0 => 0 | k + 1 => ceUnsigned@L rfl k\n  trivial\n'),
    ('S4R4-B8a-for-typed', 'S4 R4-B4',
     'theorem a : True := by\n  let _ : Unit := Id.run do\n'
     '    for (x : Decidable ((ceUnsigned@R 0).isOk = true)) in ([] : List _) do\n'
     '      pure ()\n  trivial\n'),
    ('S4R4-B8a-for-memproof-ctl', 'S4 R4-B4 control',
     'def a (xs : List Nat) : Id Nat := do\n  let mut s := 0\n'
     '  for h : ceUnsigned@L in xs do\n    s := s + ceUnsigned@L\n  return s\n'),
    ('S4R4-REG4-for-stmt', 'S4 R4-B4',
     'theorem a : () = Id.run do for ceUnsigned@L in [1] do pure () := by\n'
     '  have g := (ceUnsigned@R 0).isOk\n  rfl\n'),
    ('S4R4-B8b-for-have-type', 'S4 R4-B4',
     'theorem a : True := by\n'
     '  have h : () = Id.run do for ceUnsigned@L in [1] do pure () := by have g :='
     ' (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('S4R4-A7d-for-show-from', 'S4 R4-B4',
     'theorem a : () = () :=\n'
     '  show () = Id.run do for ceUnsigned@L in [1] do pure () from (fun _ => rfl)'
     ' (ceUnsigned@R 0).isOk\n'),
    ('S4R4-for-ctor-head', 'S4 R4-B4',
     'def a (xs : List (Option Nat)) : Id Nat := do\n  let mut s := 0\n'
     '  for ceUnsigned x@L in xs do\n    s := s + x@L + (ceUnsigned@R 0).isOk.toNat\n'
     '  return s\n'),
    ('S4R4-B9b-obtain-var-guard', 'S4 R4-B6',
     '#guard (fun (obtain : Bool → Bool) => obtain (ceUnsigned@R 0).isOk) id\n'),
    ('S4R4-B9c-obtain-var-have', 'S4 R4-B6',
     'theorem a (obtain : Bool → Bool) : True := by\n'
     '  have h := obtain (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4R4-B9d-generalize-var', 'S4 R4-B6',
     '#guard let f := fun generalize ceUnsigned@L : Nat => ceUnsigned@L; (ceUnsigned@R'
     ' 0).isOk\n'),
    ('S4R4-B9-cases-var', 'S4 R4-B6',
     '#guard let f := fun cases ceUnsigned@L : Nat => ceUnsigned@L; (ceUnsigned@R 0).isOk\n'),
    ('S4R4-B9-obtain-ctl', 'S4 R4-B6 control',
     'theorem a (h : ∃ n : Nat, n = n) : True := by\n  obtain ⟨ceUnsigned@L, _⟩ := h\n'
     '  have : ceUnsigned@L = ceUnsigned@L := rfl\n  trivial\n'),
    ('S4R4-B7-fun-next', 'S4 R4-B6',
     'theorem a : True := by\n'
     '  have f : Nat → Bool := fun next => let ceUnsigned@L := true; ceUnsigned@L; have g'
     ' := (ceUnsigned@R 0).isOk\n  trivial\n'),
    ('S4R4-B7-fun-next-ctl', 'S4 R4-B6 control',
     'theorem a (x : Option Nat) : True := by\n  cases x\n  next => trivial\n'
     '  next ceUnsigned@L => have h := ceUnsigned@L; trivial\n'),
    ('S2R4-refine-sibling', 'S2-R4-06 control',
     'theorem a : (∀ n : Nat, n = n) ∧ True := by\n  constructor\n'
     '  · refine fun ceUnsigned@L => ?_\n    rfl\n  · have g := (ceUnsigned@R 0).isOk\n'
     '    trivial\n'),
    ('S2R4-refine-seqfocus', 'S2-R4-06 control',
     'theorem a : ∀ n : Nat, n = n := by\n'
     '  refine fun ceUnsigned@L => ?_ <;> have g := (ceUnsigned@P 0).isOk <;> rfl\n'),
    ('S2R4-rcases-shared', 'S2-R4-05 control',
     'theorem a (h : (∃ n : Nat, n = n) ∨ (∃ n : Nat, n = n)) : True := by\n'
     '  rcases h with ⟨ceUnsigned@L, heq⟩ | ⟨ceUnsigned@L, heq⟩\n'
     '  · have : ceUnsigned@L = ceUnsigned@L := heq\n    trivial\n'
     '  · have : ceUnsigned@L = ceUnsigned@L := heq\n    trivial\n'),
    ('S2R4-obtain-alt', 'S2-R4-05',
     'theorem a (h : (∃ n : Nat, n = n) ∨ True) : True := by\n'
     '  obtain ⟨ceUnsigned@L, heq⟩ | ht := h\n  · have : ceUnsigned@L = ceUnsigned@L := heq\n'
     '    trivial\n  · have g := (ceUnsigned@R 0).isOk\n    exact ht\n'),
    ('S2R4-rcases-second-alt', 'S2-R4-05',
     'theorem a (h : True ∨ (∃ n : Nat, n = n)) : True := by\n'
     '  rcases h with ht | ⟨ceUnsigned@L, heq⟩\n  · have g := (ceUnsigned@R 0).isOk\n'
     '    exact ht\n  · have : ceUnsigned@L = ceUnsigned@L := heq\n    trivial\n'),
    ('S2R4-rcases-alt-unstructured', 'S2-R4-05',
     'theorem a (h : (∃ n : Nat, n = n) ∨ True) : True := by\n'
     '  rcases h with ⟨ceUnsigned@L, heq⟩ | ht\n  have g := (ceUnsigned@P 0).isOk\n'
     '  all_goals trivial\n'),
    ('S3R4-C1-with-oneline', 'S3 C1',
     '#guard (match [1].find? fun ceUnsigned@L => ceUnsigned@L == 1 with | some _ =>'
     ' (ceUnsigned@R 0).isOk | none => true)\n'),
    ('S3R4-C1-with-deeper', 'S3 C1',
     'theorem a : True :=\n  match [1].find? fun ceUnsigned@L => ceUnsigned@L == 1 with\n'
     '    | some _ => have g := (ceUnsigned@R 0).isOk; trivial\n    | none => trivial\n'),
    ('S3R4-C1-cases-with', 'S3 C1',
     'theorem a : True := by\n'
     '  cases [1].find? fun ceUnsigned@L => ceUnsigned@L == 1 with | some _ => have g :='
     ' (ceUnsigned@R 0).isOk; trivial | none => trivial\n'),
    ('S3R4-C1-nested-match-ctl', 'S3 C1 control',
     '#guard (fun ceUnsigned@L : Option Nat => match ceUnsigned@L with | some _ =>'
     ' ceUnsigned@L.isSome | none => true) none\n'),
    ('S3R4-C2-suffices-by', 'S3 C2',
     'theorem a : True := by\n'
     '  suffices h : (id : Nat → Nat) = fun ceUnsigned@L => ceUnsigned@L by have g :='
     ' (ceUnsigned@R 0).isOk; trivial\n  rfl\n'),
    ('S3R4-C2-show-by', 'S3 C2',
     'theorem a : (id : Nat → Nat) = id :=\n'
     '  show (id : Nat → Nat) = fun ceUnsigned@L => ceUnsigned@L by have g := (ceUnsigned@R'
     ' 0).isOk; rfl\n'),
    ('S3R4-C2-fun-by-ctl', 'S3 C2 control',
     'theorem a : (id : Nat → Nat) = id := by\n'
     '  exact funext fun ceUnsigned@L => by exact rfl; have g := ceUnsigned@L\n'),
    ('S3R4-C4-nested-let', 'S3 C4',
     'theorem a : True := by\n'
     '  have t := let a := trivial; let ceUnsigned@L := a; ceUnsigned@L; have g :='
     ' (ceUnsigned@R 0).isOk; trivial\n'),
    ('S3R4-C4-by-have-type', 'S3 C4',
     'theorem a : True := by\n'
     '  have h : (fun _ => trivial : Nat → True) = fun ceUnsigned@L => by exact trivial :='
     ' by have g := (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('S3R4-C4-tactic-semis-ctl', 'S3 C4 control',
     'theorem a : True := by\n  have x := 1; have ceUnsigned@L := x; have g := ceUnsigned@L\n'
     '  trivial\n'),
    ('S3R4-C3-tactic-if-sibling', 'S3 C3',
     'theorem a : True ∧ True := by\n  constructor\n'
     '  if ceUnsigned@L : True then trivial else trivial\n  have g := (ceUnsigned@R 0).isOk\n'
     '  trivial\n'),
    ('S3R4-C3-tactic-if-multiline', 'S3 C3',
     'theorem a (b : Bool) : True := by\n  if ceUnsigned@L : b = true then\n'
     '    have h := ceUnsigned@L\n    trivial\n  else\n    have h := ceUnsigned@L\n'
     '    trivial\n  all_goals have g := (ceUnsigned@R 0).isOk\n'),
    ('S3R4-C3-rintro-alt', 'S3 C3',
     'theorem a : (∃ n : Nat, n = n) ∨ True → True := by\n  rintro (⟨ceUnsigned@L, h⟩ | h2)\n'
     '  · trivial\n  · have g := (ceUnsigned@R 0).isOk\n    trivial\n'),
    ('S3R4-C3-rintro-alt-first', 'S3 C3 control',
     'theorem a : (∃ n : Nat, n = n) ∨ True → True := by\n  rintro (⟨ceUnsigned@L, h⟩ | h2)\n'
     '  · have : ceUnsigned@L = ceUnsigned@L := h\n    trivial\n  · trivial\n'),
    ('S3R4-C3-rcases-tail', 'S3 C3 control',
     'theorem a (h : True ∨ (∃ n : Nat, n = n)) : True := by\n'
     '  rcases h with ht | ⟨ceUnsigned@L, heq⟩\n  · exact ht\n'
     '  have : ceUnsigned@L = ceUnsigned@L := heq\n  trivial\n'),
    ('S3R4-C3-rcases-nested-bullets', 'S3 C3 control',
     'theorem a (h : True ∨ (∃ n : Nat, n = n)) : True := by\n  constructor <;> skip\n'
     '  · rcases h with ht | ⟨ceUnsigned@L, heq⟩\n    · have g := (ceUnsigned@R 0).isOk\n'
     '      exact ht\n    · have : ceUnsigned@L = ceUnsigned@L := heq\n      trivial\n'),
    ('S3R4-C8-match-quant-with', 'S3 C8',
     'theorem a (d : Nat) : True :=\n'
     '  match d, ∀ ceUnsigned : Nat, ceUnsigned@L = ceUnsigned@L with\n'
     '  | _, _ => have g := (ceUnsigned@R 0).isOk; trivial\n'),
    ('R5-do-reassign', 'R5 do statement :=',
     'theorem a : True := by\n  have f := fun ceUnsigned : Nat => Id.run do\n'
     '    let mut s := 0\n    s := s + 1\n    pure (s + ceUnsigned@L)\n  trivial\n'),
    ('R5-head-newline', 'R5 pending head ends at its line',
     'theorem a (x : Bool) : True ∧ True :=\n  ⟨by\n    have ceUnsigned@L := 1\n    cases x\n'
     '    all_goals trivial, by have g := (ceUnsigned@R 0).isOk; trivial⟩\n'),
    ('R5-with-line', 'R5 a `with` line continues its head',
     'theorem a : Bool :=\n  let f := fun (ceUnsigned : Nat) =>\n    match ceUnsigned@L\n'
     '    with\n    | 0 => ceUnsigned@L == 0\n    | _ => true\n  f 0\n'),
    ('R5-set-variable', 'R5 `set` owns `:=` only as a tactic',
     'theorem a (set : Nat → Nat) : True := by\n'
     '  have h : (fun x => set x) = fun ceUnsigned@L => set ceUnsigned@L := by have g :='
     ' (ceUnsigned@R 0).isOk; rfl\n  trivial\n'),
    ('R5-for-do-body', 'R5 a term `for` body is a `do` sequence',
     'theorem a : (Id.run do for ceUnsigned in [1] do pure (); if ceUnsigned@L = 0 then'
     ' pure () else pure ()) = () := rfl\n'),
    ('R5-replace-owner', 'R5 `replace` owns its `:=`',
     'theorem a (h : True) : True := by\n  have f := fun ceUnsigned : Nat => by\n'
     '    replace h := h\n    exact (fun _ => h) ceUnsigned@L\n  trivial\n'),
    ('R5-haveI-owner', 'R5 `haveI` owns its `:=`',
     'theorem a : True := by\n  have f := fun ceUnsigned : Nat => by\n'
     '    haveI i : Inhabited Nat := ⟨0⟩\n    exact (fun _ => trivial) ceUnsigned@L\n'
     '  trivial\n'),
    ('R5-calc-steps', 'R5 `calc` owns one `:=` per step',
     'theorem a : True := by\n  have f := fun ceUnsigned : Nat =>\n'
     '    calc ceUnsigned@L = ceUnsigned@L := rfl\n      _ = ceUnsigned@L := rfl\n  trivial\n'),
    ('R5-by-extent', 'R5 a `by` block ends left of its first token',
     '#guard ({ fst := fun ceUnsigned => by\n            exact ceUnsigned@L\n'
     '          snd := (ceUnsigned@R 0).isOk } : (Nat → Nat) × Bool).snd\n'),
    ('R5-letsemi-deeper', 'R5 a `let` keeps its `;` on deeper lines',
     'theorem a : True := by\n  have h := fun ceUnsigned : Nat =>\n    let x :=\n'
     '      0; x + ceUnsigned@L\n  trivial\n'),
    ('R5-by-extent-semi', 'R5 a `by` block owns no `;` past its extent',
     '#guard\n  let f := fun ceUnsigned : Nat => by\n      exact ceUnsigned@L\n'
     '    ; (ceUnsigned@R 0).isOk\n'),
    ('R5-head-semi', 'R5 a pending head ends at `;`',
     'theorem a (x : Bool) : True ∧ True :=\n'
     '  ⟨by have ceUnsigned@L := 1; cases x; all_goals trivial, by have g := (ceUnsigned@R'
     ' 0).isOk; trivial⟩\n'),
    ('R5-for-typed-plain', 'R5 a typed `for` binder binds only its name',
     'def a : Id Nat := do\n  let mut s := 0\n  for (x : Fin ceUnsigned@R) in [] do\n'
     '    s := s + x@L\n  return s\n'),
)
# R5 false-credit probes (S4 R4-B5, S2-R4-06, S3 C5): `(id, finding, untested Spec def, text)`.
# Each def is used only as a local (`@L`) or possible local (`@P`), so it keeps universal 0.
_R5_CREDIT_PROBES = (
    ('S4R4-FC1-cases-multi', 'S4 R4-B5', 'ciR5FCcases',
     'theorem a (x y : Bool) : True := by\n  have ciR5FCcases@L := 0\n  cases x, y\n'
     '  all_goals exact (fun _ => trivial) ciR5FCcases@L\n'),
    ('S4R4-FC3-induction-multi', 'S4 R4-B5', 'ciR5FCinduction',
     'theorem a (x y : Nat) : True := by\n  have ciR5FCinduction@L := 0\n  induction x, y\n'
     '  all_goals exact (fun _ => trivial) ciR5FCinduction@L\n'),
    ('S4R4-FC4-rcases-multi', 'S4 R4-B5', 'ciR5FCrcases',
     'theorem a (x y : True ∧ True) : True := by\n  have ciR5FCrcases@L := 0\n'
     '  rcases x, y with ⟨_, _⟩\n  exact (fun _ => trivial) ciR5FCrcases@L\n'),
    ('S4R4-FC5-for-multi', 'S4 R4-B5', 'ciR5FCfor',
     'def a : Id Nat := do\n  let ciR5FCfor@L := 0\n  for i in [1], j in [2] do\n'
     '    pure ()\n  return ciR5FCfor@L\n'),
    ('S4R4-FCWrap1-wrapped-with', 'S4 R4-B5', 'ciR5FCwrapA',
     'theorem a (x : Option Nat) : Nat → True := by\n  cases hx : (x.map\n      id) with\n'
     '  | none => exact fun _ => trivial\n  | some n =>\n    intro ciR5FCwrapA@L\n'
     '    exact (fun _ => trivial) ciR5FCwrapA@L\n'),
    ('S4R4-FCWrap2-wrapped-with-semi', 'S4 R4-B5', 'ciR5FCwrapB',
     'theorem a (x : Option Nat) : True := by\n  cases hx : (x.map\n      id) with\n'
     '  | none => trivial\n'
     '  | some ciR5FCwrapB@L => have h := 0; skip; exact (fun _ => trivial) ciR5FCwrapB@L\n'),
    ('S2R4-refine', 'S2-R4-06', 'ciScopeRefine',
     'theorem a : ∀ n : Nat, n = n := by\n  refine fun ciScopeRefine@L => ?_\n'
     '  exact (rfl : ciScopeRefine@P = ciScopeRefine@P)\n'),
    ('S2R4-multi_for', 'S2-R4-06', 'ciScopeLoop',
     'theorem a : True := by\n  let b : Nat := Id.run do\n    let mut n := 0\n'
     '    for i in [1, 2], ciScopeLoop@L in [3, 4] do\n      n := n + i + ciScopeLoop@L\n'
     '    return n\n  trivial\n'),
    ('S3R4-C5-refine-anon', 'S3 C5', 'ciR5RefineAnon',
     'theorem a : (∀ n : Nat, n = n) ∧ True := by\n'
     '  refine ⟨fun ciR5RefineAnon@L => ?_, trivial⟩\n'
     '  exact (rfl : ciR5RefineAnon@P = ciR5RefineAnon@P)\n'),
)
# R5 matrix columns (S3 C1 unowned `with`, S3 C2 `suffices`/`show` `by`) for every R4 term binder.
_R5_MATRIX_TERM_CTX = {
    'with-oneline': '#guard (match {X} with | _ => (ceUnsigned@R 0).isOk)\n',
    'with-deeper': 'theorem a : Bool :=\n  match {X} with\n    | _ => (ceUnsigned@R 0).isOk\n',
    'cases-with': 'theorem a : True := by\n'
                  '  cases {X} with | _ => exact (fun _ => trivial) (ceUnsigned@R 0).isOk\n',
    'suffices-by': 'theorem a : True := by\n'
                   '  suffices h : True ∨ {X} by exact (fun _ => trivial) (ceUnsigned@R'
                   ' 0).isOk\n  exact Or.inl trivial\n',
    'show-by': 'theorem a : True ∨ True :=\n'
               '  show True ∨ {X} by exact (fun _ => Or.inl trivial) (ceUnsigned@R 0).isOk\n',
}


def _r5_scope_probes() -> list[tuple[str, str, str]]:
    out = list(_R5_SCOPE_PROBES) + [(p, f, t) for p, f, _, t in _R5_CREDIT_PROBES]
    for k, x in _R4_MATRIX_TERM.items():
        for c, t in _R5_MATRIX_TERM_CTX.items():
            out.append((f"M5-term-{k}-{c}", "R5 class matrix (S3 C1/C2)", t.replace("{X}", x)))
    return out


def _r4_scope_check(text: str, cl) -> list[str]:
    """R4: the `@L`/`@R` marks of one probe that the production scanner gets wrong. R5: and the
    `@P` marks (a possible local: no definite scope, but a `possible` one)."""
    marks = list(re.finditer(r"(?<![\w'!?.])([A-Za-z_][\w'!?]*)@([LRP])(?![\w'!?])", text))
    clean = re.sub(r"@[LRP](?![\w'!?])", "", text)
    names = {mk.group(1) for mk in marks}
    want, seen = {}, collections.Counter()
    for mk in re.finditer(r"(?<![\w'!?.])([A-Za-z_][\w'!?]*)(@[LRP](?![\w'!?]))?", text):
        if mk.group(1) in names:
            if mk.group(2):
                want[(mk.group(1), seen[mk.group(1)])] = mk.group(2)[1]
            seen[mk.group(1)] += 1
    got, seen = {}, collections.Counter()
    for c in commands(clean, cl):
        body = "\n".join(c["code"])
        km = CMD_KIND_RE.match(body)
        maybe: dict = collections.defaultdict(list)
        local = local_binders(body, km.end(), km.group(1), possible=maybe) if km else {}
        for mt in re.finditer(r"(?<![\w'!?.])[A-Za-z_][\w'!?]*", body):
            if mt.group(0) in names:
                k = (mt.group(0), seen[mt.group(0)])
                seen[mt.group(0)] += 1
                got[k] = "?" if not km else "L" if _lb_local_at(local, k[0], mt.start()) else \
                    "P" if _lb_local_at(maybe, k[0], mt.start()) else "R"
    return [f"{n}#{k}: expected {e}, got {got.get((n, k), 'missing')}"
            for (n, k), e in want.items() if got.get((n, k)) != e]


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
        # ---- CI-META-V3.2.2 S1-3: local binders never count as Spec references
        pq_out = tmp.parent / f"{tmp.name}-pq.json"

        def pq_doc(edit=None) -> tuple[int, str, dict]:
            reset()
            if edit:
                edit()
            pq_out.unlink(missing_ok=True)
            rc_, out_ = gate("--proof-quality", "--json", str(pq_out))
            doc_ = json.loads(pq_out.read_text(encoding="utf-8")) if pq_out.is_file() else {}
            pq_out.unlink(missing_ok=True)
            return rc_, out_, doc_
        s13 = "UPProtocol.Transport.Classic.Refusal.code"
        s13_thm = "UPProtocol/Thm/Transport/Classic.lean"
        rc0, out0, doc0 = pq_doc()
        if s13 in doc0.get("decls", {}) and (tmp / s13_thm).is_file():
            u0 = doc0["decls"][s13]["universal"]
            shadow = ("\ntheorem ciS13Shadow (code : UCode) {other : UCode} (h : code = other) :\n"
                      "    code = other := by\n  intro\n  exact h\n"
                      "theorem ciS13Quant : ∀ code : UCode, code = code := fun code => rfl\n"
                      "theorem ciS13Arm (x : Except UCode Nat) : (match x with\n"
                      "    | .error code => some code\n    | .ok _ => none) = x.toOption.map "
                      "(fun _ => .ok) ∨ True := by\n  obtain ⟨code, _⟩ := (⟨0, rfl⟩ : ∃ n, n = 0)\n"
                      "  exact Or.inr trivial\n")
            rc1, out1, doc1 = pq_doc(lambda: append(s13_thm, shadow))
            u1 = doc1.get("decls", {}).get(s13, {}).get("universal")
            record("S1-3 `(code : UCode)`/`∀ code`/`fun code`/`| .error code`/`obtain ⟨code, _⟩` "
                   "binders do not inflate Classic.Refusal.code", 0,
                   0 if rc1 == 0 and u1 == u0 else 1, f"universal {u0} -> {u1}\n{out1}")
            qualified = ("\ntheorem ciS13Qualified (r : Refusal) :\n"
                         "    Refusal.code r = Refusal.code r := rfl\n")
            rc2, out2, doc2 = pq_doc(lambda: append(s13_thm, qualified))
            u2 = doc2.get("decls", {}).get(s13, {}).get("universal")
            record("S1-3 control: a qualified `Refusal.code` reference still counts (+1)", 0,
                   0 if rc2 == 0 and u2 == u0 + 1 else 1, f"universal {u0} -> {u2}\n{out2}")
            dotted = ("\ntheorem ciS13Dotted (r : Refusal) (code : UCode) (h : r.code = code) :\n"
                      "    r.code = code := h\n")
            rc3, out3, doc3 = pq_doc(lambda: append(s13_thm, dotted))
            u3 = doc3.get("decls", {}).get(s13, {}).get("universal")
            record("S1-3 control: `r.code` beside a local `code` binder counts exactly once", 0,
                   0 if rc3 == 0 and u3 == u0 + 1 else 1, f"universal {u0} -> {u3}\n{out3}")
        else:
            record("S1-3 fixture Classic.Refusal.code present", 1, 0, "missing")
        # ---- CI-META-V3.2.2: T1_PUBLIC / T1_PRIVATE split (report-only; T1 total unchanged)
        sp0 = doc0.get("t1_split", {})
        # ---- CI-META-V3.2.2 R2 (Council R1 S1, S3-01..04, S4-F1..F4): binder scope regressions.
        # `ceUnsigned` (Spec/Transport/Bindings.lean, `Except UCode Nat`, a unique short name) is
        # the probe Spec def; each probe is a separate command appended to the Classic Thm file.
        r2_fn = "UPProtocol.Transport.Classic.ceUnsigned"
        if r2_fn in doc0.get("decls", {}) and s13 in doc0.get("decls", {}):
            r2_u0 = doc0["decls"][r2_fn]["universal"]
            c_u0 = doc0["decls"][s13]["universal"]
            # Anti-over-suppression: a bare Spec call inside a `have` type's parentheses, a `∀ ∈`
            # domain, a `simp only [next, ..]` list, a `let next :=` initializer, after `∃ next,`
            # or `fun ext =>` is a reference (+1) and its `.isOk` is a new strict-mode discard.
            over = (
                ("S4-F1/S1 `have c : compareClass (ceUnsigned ..) ..` type parentheses",
                 "  have c : compareClass (ceUnsigned 0).isOk = [] := sorry\n  trivial\n"),
                ("S3-01 `have h : (ceUnsigned 0).isOk = true` type parentheses",
                 "  have h : (ceUnsigned 0).isOk = true := rfl\n  exact True.intro\n"),
                ("S4-F4 `have h : (ceUnsigned ..) = false` relation then parentheses",
                 "  have h : ((ceUnsigned 0).isOk && true) = false := sorry\n  trivial\n"),
                ("S4-F1 `∀ x ∈ (ceUnsigned ..)` domain parentheses",
                 "  have h : ∀ x ∈ ((ceUnsigned 0).isOk :: []), x = x := sorry\n  trivial\n"),
                ("S4-F2 `simp only [next, ceUnsigned]` is no `next` tactic",
                 "  have h : (Except.ok 0 : Except UCode Nat).isOk = true := rfl\n"
                 "  simp only [next, ceUnsigned]\n"),
                ("S4-F2 `let next := (ceUnsigned ..)` initializer",
                 "  let next := (ceUnsigned 0).isOk\n  trivial\n"),
                ("S4-F2 `∃ next, ceUnsigned ..` is no `next` tactic",
                 "  have h : ∃ next, (ceUnsigned 0).isOk = next := ⟨_, rfl⟩\n  trivial\n"),
                ("S4-F2 `fun ext => ext (ceUnsigned ..)` is no `ext` tactic",
                 "  have h := (fun ext => ext (ceUnsigned 0).isOk) id\n  trivial\n"),
            )
            for k, (label, proof) in enumerate(over):
                probe = f"\ntheorem ciR2Over{k} : True := by\n{proof}"
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, p))
                u_ = doc_.get("decls", {}).get(r2_fn, {}).get("universal")
                record(f"R2 {label}: ceUnsigned still counts (+1)", 0,
                       0 if u_ == r2_u0 + 1 else 1, f"universal {r2_u0} -> {u_}\n{out_}")
                mode_case(f"R2 {label}: `.isOk` discard still fails strict", 1,
                          lambda p=probe: append(s13_thm, p), "--proof-quality",
                          "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
            # S3-02: a binder never hides its own nonrecursive initializer or an earlier sibling.
            scoped = (
                ("S3-02 `let ceUnsigned := ceUnsigned 0; ceUnsigned.isOk` initializer",
                 "\n#guard (let ceUnsigned := ceUnsigned 0; ceUnsigned.isOk)\n"),
                ("S3-02 `(ceUnsigned 0).isOk && (let ceUnsigned := true; ..)` earlier sibling",
                 "\n#guard ((ceUnsigned 0).isOk && (let ceUnsigned := true; ceUnsigned))\n"),
                ("S3-02 tactic `have ceUnsigned := (ceUnsigned 0).isOk` initializer",
                 "\ntheorem ciR2Init : True := by\n  have ceUnsigned := (ceUnsigned 0).isOk\n"
                 "  trivial\n"),
                ("S3-02 `| .ok ceUnsigned` arm does not reach a sibling arm",
                 "\ntheorem ciR2Arm (x : Except UCode Nat) : True := by\n  have := (match x with\n"
                 "    | .ok ceUnsigned => ceUnsigned\n    | .error _ => (ceUnsigned 0).isOk)\n"
                 "  trivial\n"),
            )
            for label, probe in scoped:
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, p))
                u_ = doc_.get("decls", {}).get(r2_fn, {}).get("universal")
                exp_u = r2_u0 + (0 if probe.lstrip().startswith("#guard") else 1)
                record(f"R2 {label}: ceUnsigned is still referenced", 0,
                       0 if u_ == exp_u and doc_["decls"][r2_fn]["discard_refs"] >
                       doc0["decls"][r2_fn]["discard_refs"] else 1,
                       f"universal {r2_u0} -> {u_}\n{out_}")
                mode_case(f"R2 {label}: strict mode catches the discard", 1,
                          lambda p=probe: append(s13_thm, p), "--proof-quality",
                          "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
            # Negative control: a purely local `ceUnsigned` (a header binder) is not the Spec def,
            # so neither the reference nor its `.isOk` is new evidence or a new discard.
            local_only = ("\ntheorem ciR2LocalOnly (ceUnsigned : Nat → Except UCode Nat) : True := by\n"
                          "  have h : (ceUnsigned 0).isOk = (ceUnsigned 0).isOk := rfl\n  trivial\n")
            _, out_, doc_ = pq_doc(lambda: append(s13_thm, local_only))
            u_ = doc_.get("decls", {}).get(r2_fn, {}).get("universal")
            record("R2 control: a header-bound local `ceUnsigned` is no reference (+0)", 0,
                   0 if u_ == r2_u0 else 1, f"universal {r2_u0} -> {u_}\n{out_}")
            mode_case("R2 control: a header-bound local `ceUnsigned` `.isOk` is no new discard", 0,
                      lambda: append(s13_thm, local_only), "--proof-quality",
                      "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
            # True suppression: `intro code`, `rename_i code` (S4-F3), `| .error code =>`, `fun code`
            # and `case _ code =>` / `next code =>` bind `code` (+0); the qualified
            # `Refusal.code` in the same command still counts (+1 each command).
            binds = (
                ("`intro code`", "theorem ciR2Intro (r : Refusal) : ∀ x : UCode, x = x ∧ "
                 "Refusal.code r = Refusal.code r := by\n  intro code\n  have : code = code := rfl\n"
                 "  exact ⟨rfl, rfl⟩\n"),
                ("`rename_i code`", "theorem ciR2Rename (r : Refusal) (x : Option UCode) : "
                 "Refusal.code r = Refusal.code r := by\n  cases x\n  · rfl\n  · rename_i code\n"
                 "    have : code = code := rfl\n    rfl\n"),
                ("`| .error code => some code`", "theorem ciR2ArmBind (r : Refusal) "
                 "(x : Except UCode Nat) : (match x with\n    | .error code => some code\n"
                 "    | .ok _ => none) = none ∨ Refusal.code r = Refusal.code r := Or.inr rfl\n"),
                ("`fun code =>`", "theorem ciR2Fun (r : Refusal) : (fun code : UCode => code) = id ∧ "
                 "Refusal.code r = Refusal.code r := ⟨rfl, rfl⟩\n"),
                ("`next code =>`", "theorem ciR2Next (r : Refusal) (x : Option UCode) : "
                 "Refusal.code r = Refusal.code r := by\n  cases x\n  next => rfl\n"
                 "  next code =>\n    have : code = code := rfl\n    rfl\n"),
            )
            for label, probe in binds:
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, "\n" + p))
                u_ = doc_.get("decls", {}).get(s13, {}).get("universal")
                record(f"R2 {label} binds `code` (+0); qualified `Refusal.code` counts (+1)", 0,
                       0 if u_ == c_u0 + 1 else 1, f"universal {c_u0} -> {u_}\n{out_}")
            # ---- CI-META-V3.2.2 R3 (Council R2 S2-R2-05): each bare binder alone gives `code` no
            # credit (+0); the qualified controls above stay +1. With suppression disabled each of
            # these would count `code` once.
            bare = (
                ("`intro code`", "theorem ciR3IntroBare : ∀ x : UCode, x = x := by\n  intro code\n"
                 "  have : code = code := rfl\n  rfl\n"),
                ("`rename_i code`", "theorem ciR3RenameBare (x : Option UCode) : True := by\n"
                 "  cases x\n  · trivial\n  · rename_i code\n    have : code = code := rfl\n"
                 "    trivial\n"),
                ("`| .error code => some code`", "theorem ciR3ArmBare (x : Except UCode Nat) : (match "
                 "x with\n    | .error code => some code\n    | .ok _ => none) = none ∨ True := "
                 "Or.inr trivial\n"),
                ("`fun code =>`", "theorem ciR3FunBare : (fun code : UCode => code) = id := rfl\n"),
                ("`next code =>`", "theorem ciR3NextBare (x : Option UCode) : True := by\n  cases x\n"
                 "  next => trivial\n  next code =>\n    have : code = code := rfl\n    trivial\n"),
            )
            for label, probe in bare:
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, "\n" + p))
                u_ = doc_.get("decls", {}).get(s13, {}).get("universal")
                record(f"R3 S2-R2-05 bare {label} alone gives `code` no credit (+0)", 0,
                       0 if u_ == c_u0 else 1, f"universal {c_u0} -> {u_}\n{out_}")
            # ---- CI-META-V3.2.2 R3 (Council R2 R2-F1..F6): every Seat 2/3/4 strict-mode probe. Each
            # names the Spec `ceUnsigned` outside any binder scope beside an `.isOk`, so it is one more
            # discard-referencing command and a new discard site that strict mode refuses.
            r3_probes = (
                ("R2-F1 bare `| ceUnsigned =>` cases tag binds nothing (Seat 3 F1)",
                 "theorem ciR3Tag (e : Bool) : True := by\n  cases e with\n  | false => trivial\n"
                 "  | ceUnsigned =>\n    have h : (ceUnsigned 0).isOk = true := rfl\n    trivial\n"),
                ("R2-F1 sole bare `| ceUnsigned =>` tag (Seat 4 F1)",
                 "theorem ciR3TagOnly (e : Unit) : True := by\n  cases e with\n  | ceUnsigned =>\n"
                 "    have h : (ceUnsigned 0).isOk = true := rfl\n    trivial\n"),
                ("R2-F2 nested `let` ends at its match arm (Seat 2 S2-R2-02)",
                 "#guard (match false with | true => let ceUnsigned := true; ceUnsigned "
                 "| false => (ceUnsigned 0).isOk)\n"),
                ("R2-F2 nested `let` ends at `else` (Seat 2 S2-R2-02)",
                 "#guard (if false then let ceUnsigned := true; ceUnsigned else (ceUnsigned 0).isOk)\n"),
                ("R2-F2 `let f (ceUnsigned : Nat) :=` parameter stays in the helper (Seat 4 F2a)",
                 "theorem ciR3LetParam : True := by\n  let f (ceUnsigned : Nat) := 0\n"
                 "  have h : (ceUnsigned 0).isOk = true := rfl\n  trivial\n"),
                ("R2-F2 `have helper (ceUnsigned : Nat) :` parameter stays in the helper (Seat 4 F2b)",
                 "theorem ciR3HaveParam : True := by\n  have helper (ceUnsigned : Nat) : True := trivial\n"
                 "  have h : (ceUnsigned 0).isOk = true := rfl\n  trivial\n"),
                ("R2-F3 colon-less `[Decidable (ceUnsigned ..)]` binds nothing (Seat 3 F2)",
                 "theorem ciR3Inst [Decidable (ceUnsigned 0 = .ok 0)] : (ceUnsigned 0).isOk = true := "
                 "rfl\n"),
                ("R2-F3 colon-less `[Decidable ((ceUnsigned ..).isOk ..)]` (Seat 4 F3)",
                 "theorem ciR3Inst2 [Decidable ((ceUnsigned 0).isOk = true)] :\n"
                 "    (ceUnsigned 0).isOk = true := by\n  trivial\n"),
                ("R2-F4 `have ceUnsigned : T := by` owns its `;` (Seat 4 F4a)",
                 "theorem ciR3HaveBy : True := by\n  have ceUnsigned : True := by\n"
                 "    skip; have g := (ceUnsigned 0).isOk\n    trivial\n  trivial\n"),
                ("R2-F4 inline `have ceUnsigned : T := by skip; ..` (Seat 3 F3)",
                 "theorem ciR3HaveByInline : True := by\n  have ceUnsigned : True := by skip; exact (by "
                 "have g := (ceUnsigned 0).isOk; trivial)\n  trivial\n"),
                ("R2-F4 `fun ceUnsigned => ..` ends at `;` in a `#guard` (Seat 4 F4b)",
                 "#guard let f := fun ceUnsigned : Nat => ceUnsigned; (ceUnsigned 0).isOk\n"),
                ("R2-F4 `fun ceUnsigned => ..` ends at a tactic `;` (Seat 4 F4c)",
                 "theorem ciR3FunSemi : True := by\n  have h := fun ceUnsigned : Nat => ceUnsigned; "
                 "have g := (ceUnsigned 0).isOk\n  trivial\n"),
                ("R2-F4 statement-tail `fun ceUnsigned =>` ends at `:=` (Seat 3 D1)",
                 "theorem ciR3StmtFun : (id : Nat → Nat) = fun ceUnsigned => ceUnsigned := by\n"
                 "  have h : (ceUnsigned 0).isOk = true := rfl\n  rfl\n"),
                ("R2-F4 `fun ceUnsigned =>` ends at a sibling `,` (Seat 3 D2)",
                 "theorem ciR3FunComma : True ∧ True := by\n  have h := (⟨fun ceUnsigned : Nat => "
                 "ceUnsigned, (ceUnsigned 0).isOk⟩ : (Nat → Nat) × Bool)\n  exact ⟨trivial, trivial⟩\n"),
                ("R2-F4 bracketed `by intro ceUnsigned; ..` ends at `,` (Seat 3 H1)",
                 "theorem ciR3IntroComma : (∀ n : Nat, n = n) ∧ True := ⟨by intro ceUnsigned; rfl, "
                 "by have g := (ceUnsigned 0).isOk; trivial⟩\n"),
                ("R2-F4 statement `∀ ceUnsigned` ends before equation arms (Seat 3 E1)",
                 "theorem ciR3EqnArms : ∀ ceUnsigned : Nat, ceUnsigned = ceUnsigned\n  | 0 => rfl\n"
                 "  | n + 1 => by\n    exact (fun _ => rfl) (ceUnsigned 0).isOk\n"),
                ("R2-F4 `fun | .ok ceUnsigned => ..` arm ends at the next arm (Seat 3 G1)",
                 "#guard (fun | Except.ok ceUnsigned => ceUnsigned | Except.error (_ : UCode) => "
                 "((ceUnsigned 0).isOk.toNat)) (Except.ok 1 : Except UCode Nat) == 1\n"),
                ("R2-F5 wrapped `fun (ext ..) =>\\n  ext (..)` is no `ext` tactic (Seat 2 S2-R2-03)",
                 "#guard (fun (ext : Bool → Bool) =>\n  ext (ceUnsigned 0).isOk) id\n"),
                ("R2-F5 `let ext := id; ext (..)` term is no `ext` tactic (Seat 2 S2-R2-03)",
                 "#guard (let ext : Bool → Bool := id; ext (ceUnsigned 0).isOk)\n"),
                ("R2-F5 line-leading `ext (..)` in a `#guard` is no tactic (Seat 4 F5a)",
                 "#guard\n  let ext := id\n  ext (ceUnsigned 0).isOk\n"),
                ("R2-F5 `set (..)` continuing a `have ..:=` line is no tactic (Seat 4 F5b)",
                 "theorem ciR3SetCont (set : Bool → Bool) : True := by\n  have h : Bool :=\n"
                 "    set (ceUnsigned 0).isOk\n  trivial\n"),
                ("R2-F5 a tactic-positioned `set` with no `:=` binds nothing (Seat 4 F5b)",
                 "theorem ciR3SetNoAssign (set : Bool → Bool) : True := by\n"
                 "  skip; set (ceUnsigned 0).isOk\n  trivial\n"),
                ("R2-F5 `ext (..)` continuing a `<|` line is no tactic (Seat 3 I1)",
                 "theorem ciR3ExtCont (ext : Bool → Bool) : True := by\n  have h : Bool := id <|\n"
                 "    ext (ceUnsigned 0).isOk\n  trivial\n"),
                ("R2-N2 a `have ceUnsigned :` type continued at the same column (Seat 4 N2)",
                 "theorem ciR3SameCol : True := by\n  have ceUnsigned :\n  (ceUnsigned 0).isOk = true := "
                 "rfl\n  trivial\n"),
                ("R2-F6 `within` is no `with` stop (Seat 4 F6a)",
                 "theorem ciR3Within (within : Bool → Prop) [DecidablePred within] : True := by\n"
                 "  have h := if ceUnsigned : within (ceUnsigned 0).isOk then true else false\n"
                 "  trivial\n"),
                ("R2-F6 `strengthen` is no `then` stop (Seat 4 F6b)",
                 "theorem ciR3Strengthen (strengthen : Bool → Bool) : True := by\n"
                 "  by_cases ceUnsigned : strengthen (ceUnsigned 0).isOk = true\n  · trivial\n"
                 "  · trivial\n"),
            )
            dr0 = doc0["decls"][r2_fn]["discard_refs"]
            for label, probe in r3_probes:
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, "\n" + p))
                dr_ = doc_.get("decls", {}).get(r2_fn, {}).get("discard_refs")
                record(f"R3 {label}: ceUnsigned is referenced beside its `.isOk` (+1)", 0,
                       0 if dr_ == dr0 + 1 else 1, f"discard_refs {dr0} -> {dr_}\n{out_}")
                mode_case(f"R3 {label}: strict mode exits 1", 1,
                          lambda p=probe: append(s13_thm, "\n" + p), "--proof-quality",
                          "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
            # Controls: a genuine local `ceUnsigned` inside the new scopes is still no reference (+0)
            # and no new discard: a helper's own body, a nested `let`'s own arm, an `if let`'s `then`
            # branch, a `fun` body past an inner `let ..;`, a real `ext` tactic, a bare tag never used.
            r3_locals = (
                ("helper parameter inside its own body",
                 "theorem ciR3CtlParam : True := by\n  let f (ceUnsigned : Nat → Except UCode Nat) := "
                 "(ceUnsigned 0).isOk\n  trivial\n"),
                ("helper parameter inside its own type",
                 "theorem ciR3CtlHaveParam : True := by\n  have helper (ceUnsigned : Nat → Except UCode "
                 "Nat) : (ceUnsigned 0).isOk = (ceUnsigned 0).isOk := rfl\n  trivial\n"),
                ("`fun` body past an inner `let ..;`",
                 "#guard (fun (ceUnsigned : Nat → Except UCode Nat) => let k := 0; (ceUnsigned k).isOk) "
                 "(fun n => .ok n)\n"),
                ("nested `let` inside its own arm",
                 "#guard (match false with | true => let ceUnsigned : Nat → Except UCode Nat := fun n "
                 "=> .ok n; (ceUnsigned 0).isOk | false => true)\n"),
                ("`if let` pattern in its `then` branch",
                 "#guard (if let some ceUnsigned := (some (fun n => .ok n) : Option (Nat → Except UCode "
                 "Nat)) then (ceUnsigned 0).isOk else true)\n"),
                ("real `ext ceUnsigned` tactic",
                 "theorem ciR3CtlExt (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by\n"
                 "  ext ceUnsigned\n  exact h ceUnsigned\n"),
                ("bare `| ceUnsigned =>` tag with no use (label only)",
                 "theorem ciR3CtlTag (e : Unit) (h : (Except.ok 0 : Except UCode Nat).isOk = true) : "
                 "True := by\n  cases e with\n  | ceUnsigned => trivial\n"),
            )
            for label, probe in r3_locals:
                _, out_, doc_ = pq_doc(lambda p=probe: append(s13_thm, "\n" + p))
                d_ = doc_.get("decls", {}).get(r2_fn, {})
                record(f"R3 control: {label} is no reference and no new discard (+0)", 0,
                       0 if d_.get("universal") == r2_u0 and d_.get("discard_refs") == dr0 and
                       doc_.get("discard_sites") == doc0.get("discard_sites") else 1,
                       f"{r2_u0}/{dr0} -> {d_.get('universal')}/{d_.get('discard_refs')}\n{out_}")
            mode_case("R3 control: a helper's own-body local `.isOk` is no new discard", 0,
                      lambda: append(s13_thm, "\n" + r3_locals[0][1]), "--proof-quality",
                      "--require-no-error-discard", must="NEW_DISCARD_SITES=0")
            # ---- CI-META-V3.2.2 R4 (Council R3: S1-R3-01..05, S2-R3-2..4, S3 C1..C8, S4 R3-B1..B5)
            # and R5 (Council R4: S2-R4-01..06, S3 C1..C5, S4 R4-B1..B6).
            # (a) Every probe, occurrence by occurrence, on the production scanner path.
            # (b) End to end: each probe that discards a Spec `ceUnsigned` result outside every
            # binder scope (an `@R` or, R5, a possible-local `@P` use) is a new discard site at
            # its own line, one more discard reference, and strict mode exits 1. The probes
            # without such a use add no site and no reference.
            for rnd, probes in (("R4", _r4_scope_probes()), ("R5", _r5_scope_probes())):
                for pid, finding, text in probes:
                    bad_ = _r4_scope_check(text, pin.cl)
                    record(f"{rnd} scope {pid} ({finding}): every @L local, every @R reference"
                           + (", every @P a possible local" if rnd == "R5" else ""), 0,
                           1 if bad_ else 0, "; ".join(bad_) or "ok")
                disc, ctl = [], []
                for pid, finding, text in probes:
                    clean = re.sub(r"@[LRP](?![\w'!?])", "", text)
                    if re.search(r"ceUnsigned@[RP]", text) and \
                            all(discard_in("\n".join(c["code"])) for c in commands(clean, pin.cl)):
                        disc.append((pid, clean))
                    elif not re.search(r"ceUnsigned@[RP]", text):
                        ctl.append((pid, clean))
                batch = "".join("\n" + clean for _, clean in disc)
                _, outb_, docb_ = pq_doc(lambda: append(s13_thm, batch))
                new_sites = set(docb_.get("discard_sites", {})) - set(doc0.get("discard_sites", {}))
                want_sites = set()
                for pid, clean in disc:
                    keys = {hashlib.sha256(f"{s13_thm}\x1f{_norm(chr(10).join(c['code']))}".encode(
                        "utf-8")).hexdigest() for c in commands(clean, pin.cl)}
                    want_sites |= keys
                    record(f"{rnd} end-to-end {pid}: its command is a new discard site", 0,
                           0 if keys and keys <= new_sites else 1, outb_)
                drb_ = docb_.get("decls", {}).get(r2_fn, {}).get("discard_refs")
                record(f"{rnd} end-to-end: {len(disc)} probes give {len(disc)} more discard "
                       f"references and exactly their {len(want_sites)} distinct new sites", 0,
                       0 if new_sites == want_sites and drb_ == dr0 + len(disc) else 1,
                       f"sites +{len(new_sites)} discard_refs {dr0} -> {drb_}\n{outb_}")
                mode_case(f"{rnd} end-to-end: the {len(disc)} probes fail strict mode", 1,
                          lambda b_=batch: append(s13_thm, b_), "--proof-quality",
                          "--require-no-error-discard", must="PROOF_ERROR_DISCARD_NEW")
                ctl_batch = "".join("\n" + clean for _, clean in ctl)
                _, outc_, docc_ = pq_doc(lambda: append(s13_thm, ctl_batch))
                dc_ = docc_.get("decls", {}).get(r2_fn, {})
                record(f"{rnd} end-to-end: {len(ctl)} local-only probes add no site and no "
                       f"reference", 0,
                       0 if docc_.get("discard_sites") == doc0.get("discard_sites") and
                       dc_.get("universal") == r2_u0 and dc_.get("discard_refs") == dr0 else 1,
                       f"{r2_u0}/{dr0} -> {dc_.get('universal')}/{dc_.get('discard_refs')}\n"
                       f"{outc_}")
            # (c) Seat 1 S1-R3-03/05: untested Spec defs used only as locals (a loop variable, a
            # `let rec` self-call, an outer arm payload inside a nested match, a helper parameter
            # past an inner `let ..;`) get no credit: universal 0, T1, strict PROOF_NEW_DECL_T1.
            s1_defs = ("ciProbeforLoop", "ciProbeletRec", "ciProbematchLocalNested",
                       "ciProbematchLocalNestedFun", "ciProbeletNestedLocal")
            s1_spec = "".join(f"\ndef {n} (n : Nat) : Nat := n\n" for n in s1_defs)
            s1_thm = "".join("\n" + re.sub(r"@[LR](?![\w'!?])", "", text)
                             for pid, _, text in probes if pid in (
                                 "S1-forLoop", "S1-letRec", "S1-matchLocalNested",
                                 "S1-matchLocalNestedFun", "S1-letNestedLocal"))

            def s1_edit():
                append(where(r2_fn)["file"], s1_spec)
                append(s13_thm, s1_thm)
            _, outs1_, docs1_ = pq_doc(s1_edit)
            for n in s1_defs:
                d_ = next((v for k_, v in docs1_.get("decls", {}).items()
                           if k_.rsplit(".", 1)[-1] == n), {})
                record(f"R4 S1-R3-03/05 `{n}` used only as a local gets no credit (universal 0, T1)",
                       0, 0 if d_.get("universal") == 0 and d_.get("tier") == "T1_CRITICAL" else 1,
                       f"{d_}\n{outs1_}")
            mode_case("R4 S1-R3-03/05: the five local-only defs are new T1s in strict mode", 1,
                      s1_edit, "--proof-quality", "--require-no-error-discard",
                      must="PROOF_NEW_DECL_T1")
            # (d) R5 (S4 R4-B5, S2-R4-06, S3 C5): untested Spec defs used only as locals of a
            # multi-target `cases`/`induction`/`rcases`, every `for` clause, a wrapped `with` arm,
            # or as possible locals after `refine fun x => ?_` get no credit (universal 0, T1,
            # strict PROOF_NEW_DECL_T1); a control def with one genuine reference gets credit.
            r5_defs = [d for _, _, d, _ in _R5_CREDIT_PROBES]
            r5_spec = "".join(f"\ndef {n} (n : Nat) : Nat := n\n"
                              for n in r5_defs + ["ciR5CreditRef"])
            r5_thm = "".join("\n" + re.sub(r"@[LRP](?![\w'!?])", "", t)
                             for _, _, _, t in _R5_CREDIT_PROBES) + \
                "\ntheorem ciR5CreditRefProof : ciR5CreditRef 0 = 0 := rfl\n"

            def r5_edit():
                append(where(r2_fn)["file"], r5_spec)
                append(s13_thm, r5_thm)
            _, outr5_, docr5_ = pq_doc(r5_edit)

            def r5_decl(n):
                return next((v for k_, v in docr5_.get("decls", {}).items()
                             if k_.rsplit(".", 1)[-1] == n), {})
            for pid, finding, n, _ in _R5_CREDIT_PROBES:
                d_ = r5_decl(n)
                record(f"R5 credit {pid} ({finding}) `{n}` used only as a local gets no credit "
                       f"(universal 0, T1)", 0, 0 if d_.get("universal") == 0 and
                       d_.get("tier") == "T1_CRITICAL" else 1, f"{d_}\n{outr5_}")
            d_ = r5_decl("ciR5CreditRef")
            record("R5 credit control: a genuine reference earns credit (universal 1, not T1)", 0,
                   0 if d_.get("universal") == 1 and d_.get("tier") != "T1_CRITICAL" else 1,
                   f"{d_}\n{outr5_}")
            mode_case(f"R5 credit: the {len(r5_defs)} local-only defs are new T1s in strict mode",
                      1, r5_edit, "--proof-quality", "--require-no-error-discard",
                      must="PROOF_NEW_DECL_T1")
            # R5 (S2-R4-06): a possible-local use earns no other credit either. `ciR5Pin` has one
            # genuine reference (universal 1); its error constructor `.zeroArg` appears only in a
            # command where `ciR5Pin` is a possible local, so it stays unpinned (T1). The control
            # pins it in a command with a genuine reference (not T1).
            pin_spec = ("\ndef ciR5Pin (n : Nat) : Except String Nat :=\n"
                        "  if n = 0 then .error .zeroArg else .ok n\n")
            pin_ref = "\ntheorem ciR5PinRef : ciR5Pin 1 = ciR5Pin 1 := rfl\n"
            pin_maybe = ("\ntheorem ciR5PinMaybe : ∀ n : Nat, n = n := by\n"
                         "  refine fun ciR5Pin => ?_\n"
                         "  have h : (Except.error .zeroArg : Except String Nat) =\n"
                         "      .error .zeroArg := rfl\n"
                         "  exact (rfl : ciR5Pin = ciR5Pin)\n")
            pin_ctl = ("\ntheorem ciR5PinCtl :\n"
                       "    ciR5Pin 0 = (Except.error .zeroArg : Except String Nat) := rfl\n")
            for label, thm, want_t1 in (
                    ("a possible-local use pins no error constructor (T1, unpinned)",
                     pin_ref + pin_maybe, True),
                    ("control: a genuine reference pins it (not T1)", pin_ref + pin_ctl, False)):
                def pin_edit(t=thm):
                    append(where(r2_fn)["file"], pin_spec)
                    append(s13_thm, t)
                _, outp_, docp_ = pq_doc(pin_edit)
                d_ = next((v for k_, v in docp_.get("decls", {}).items()
                           if k_.rsplit(".", 1)[-1] == "ciR5Pin"), {})
                ok_ = d_.get("universal", 0) >= 1 and (
                    d_.get("tier") == "T1_CRITICAL" and "zeroArg" in d_.get("unpinned_err", ())
                    if want_t1 else d_.get("tier") != "T1_CRITICAL")
                record(f"R5 credit: {label}", 0, 0 if ok_ else 1, f"{d_}\n{outp_}")
        else:
            record("R2 fixtures Classic.ceUnsigned / Classic.Refusal.code present", 1, 0, "missing")
        # S3-03: an adjacent `∀name` and a `_ :: name` list tail are binders, so an untested new
        # Spec def that only shares their name stays a new T1 (universal 0) and fails strict mode.
        adv_spec = where(adv)["file"]
        untested = "\ndef ciS3Untested (n : Nat) : Nat := n\n"
        for label, probe in (
                ("adjacent `∀ciS3Untested`", "\ntheorem ciR2Adjacent : ∀ciS3Untested : Nat, "
                 "ciS3Untested = ciS3Untested := by intro; rfl\n"),
                ("`_ :: ciS3Untested` list tail", "\ntheorem ciR2Cons : (match ([0] : List Nat) "
                 "with | [] => 0 | _ :: ciS3Untested => ciS3Untested.length) = 0 := rfl\n"),
                ("`rename_i ciS3Untested`", "\ntheorem ciR2RenameT (x : Option Nat) : True := by\n"
                 "  cases x\n  · trivial\n  · rename_i ciS3Untested\n"
                 "    have : ciS3Untested = ciS3Untested := rfl\n    trivial\n"),
                # R3 (Council R2 S2-R2-04): an `if let` pattern binds only in its `then` branch.
                ("`if let some ciS3Untested := ..` (R3 S2-R2-04)", "\ntheorem ciR3IfLet : (if let "
                 "some ciS3Untested := some 0 then ciS3Untested else 1) = 0 := rfl\n")):
            def edit(p=probe):
                append(adv_spec, untested)
                append(s13_thm, p)
            _, out_, doc_ = pq_doc(edit)
            d_ = next((v for n, v in doc_.get("decls", {}).items()
                       if n.rsplit(".", 1)[-1] == "ciS3Untested"), {})
            record(f"R2 S3-03 {label} gives an untested def no credit (universal 0, T1)", 0,
                   0 if d_.get("universal") == 0 and d_.get("tier") == "T1_CRITICAL" else 1,
                   f"{d_}\n{out_}")
            mode_case(f"R2 S3-03 {label}: the untested def is a new T1 in strict mode", 1, edit,
                      "--proof-quality", "--require-no-error-discard", must="PROOF_NEW_DECL_T1")
        # S3-04: `private` alone on the line above a column-0 `def` is still T1_PRIVATE.
        _, outs_, docs_ = pq_doc(lambda: append(
            adv_spec, "\nprivate\ndef ciPlantedSplitPrivate (n : Nat) : Except String Nat :=\n"
                      "  if n = 0 then .error \"z\" else .ok n\n"))
        sps = docs_.get("t1_split", {})
        record("R2 S3-04 T1 split: a split-line `private`/`def` is T1_PRIVATE (+1), T1_PUBLIC same",
               0, 0 if sps and sp0 and sps["private"] == sp0["private"] + 1 and
               sps["public"] == sp0["public"] else 1, outs_)
        # R3 (Council R2 S2-R2-06): a blank and a comment line between `private` and `def` too.
        _, outg_, docg_ = pq_doc(lambda: append(
            adv_spec, "\nprivate\n\n-- local helper\ndef ciPlantedGapPrivate (n : Nat) : Except String "
                      "Nat :=\n  if n = 0 then .error \"z\" else .ok n\n"))
        spg = docg_.get("t1_split", {})
        record("R3 S2-R2-06 T1 split: `private`, a blank and a comment line, then `def` is T1_PRIVATE "
               "(+1), T1_PUBLIC same", 0, 0 if spg and sp0 and spg["private"] == sp0["private"] + 1
               and spg["public"] == sp0["public"] else 1, outg_)
        # R4 (Council R3 seat 3 C8 X4): an attribute between a split-line `private` and `def`.
        _, outa_, doca_ = pq_doc(lambda: append(
            adv_spec, "\nprivate\n@[inline] def ciPlantedAttrPrivate (n : Nat) : Except String Nat :="
                      "\n  if n = 0 then .error \"z\" else .ok n\n"))
        spa = doca_.get("t1_split", {})
        record("R4 S3-C8 T1 split: `private` ⏎ `@[inline] def` is T1_PRIVATE (+1), T1_PUBLIC same", 0,
               0 if spa and sp0 and spa["private"] == sp0["private"] + 1 and
               spa["public"] == sp0["public"] else 1, outa_)
        # R4 (Council R3 seat 4 C1): a type colon at offset 0 never reads `seg[-1]`.
        record("R4 S4-C1 `_lb_has_colon` sees a colon at offset 0", 0,
               0 if _lb_has_colon(":", 0, 1) and not _lb_has_colon(":=", 0, 2) else 1,
               "_lb_has_colon")
        tc0 = doc0.get("tier_counts", {}).get("T1_CRITICAL")
        m0 = re.search(r" T1=(\d+) .*T1_PUBLIC=(\d+) T1_PRIVATE=(\d+) ", out0)
        record("T1 split: T1 = T1_PUBLIC + T1_PRIVATE in the report line and the JSON", 0,
               0 if m0 and sp0 and int(m0.group(1)) == tc0 == sp0["public"] + sp0["private"]
               and (int(m0.group(2)), int(m0.group(3))) == (sp0["public"], sp0["private"]) else 1,
               out0)
        adv_file = where(adv)["file"]
        _, outp_, docp = pq_doc(lambda: append(
            adv_file, "\nprivate def ciPlantedPrivate (n : Nat) : Except String Nat :=\n"
                      "  if n = 0 then .error \"z\" else .ok n\n"))
        spp = docp.get("t1_split", {})
        record("T1 split: an untested `private def` is T1_PRIVATE (+1), T1 +1, T1_PUBLIC same", 0,
               0 if spp and sp0 and spp["private"] == sp0["private"] + 1 and
               spp["public"] == sp0["public"] and docp["tier_counts"]["T1_CRITICAL"] == tc0 + 1 and
               any(n.rsplit(".", 1)[-1] == "ciPlantedPrivate" and d_.get("private")
                   for n, d_ in docp["decls"].items()) else 1, outp_)
        _, outq_, docq = pq_doc(lambda: append(
            adv_file, "\n@[inline] def ciPlantedPublic (n : Nat) : Except String Nat :=\n"
                      "  if n = 0 then .error \"z\" else .ok n\n"))
        spq = docq.get("t1_split", {})
        record("T1 split: an untested public `def` is T1_PUBLIC (+1), T1_PRIVATE same", 0,
               0 if spq and sp0 and spq["public"] == sp0["public"] + 1 and
               spq["private"] == sp0["private"] and
               docq["tier_counts"]["T1_CRITICAL"] == tc0 + 1 else 1, outq_)
        _, outr_, _ = pq_doc(lambda: append(
            adv_file, "\nprivate def ciPlantedPrivate (n : Nat) : Except String Nat :=\n"
                      "  if n = 0 then .error \"z\" else .ok n\n"))
        rcr, outr_ = gate("--proof-quality", "--require-no-error-discard")
        record("T1 split: a new untested `private def` still fails strict mode as a new T1", 1, rcr,
               outr_, "PROOF_NEW_DECL_T1")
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

        def blob_of(rel: str) -> str:
            b = (tmp / rel).read_bytes()
            return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()

        # CI-META-V3.2.2 F-2 (W0C Council R1 Astra seat 1, R2 Neon seat 4): from 695061f
        # (wave0c-hardened-integrated) on, the base already carries the landed 0J after-blobs.
        # F2-PREIMAGE-EVIDENCE (V3.2.2 Council R1 seat 1, R2 seat 3 F4): W0C2-PRO-01 pins both
        # recorded blobs because its gate contract is blob-exact. W0C-TRN-03, W0C-PRO-07 and RT-17
        # are hunk-scoped (the gate compares only the recorded prose, rename or field text), so
        # their fixtures are pinned to the pinned base instead: each is the base minus exactly the
        # recorded hunk (it must occur once, its other side not at all), and re-applying the hunk
        # must reproduce the base blob byte for byte.
        # The synchronized-edit cases run on a known preimage instead: a fixture commit that
        # reverse-applies the recorded hunks, accepted only if it reproduces both recorded
        # before-blobs exactly. A pre-0J base is its own preimage.
        # The base must be one recorded pair (pre-0J, post-0J, v0.9.0 or v0.11.0).
        # Both blobs must match exactly and both modes must be 100755. Any other base
        # state fails closed. script_states() undoes the recorded patches on the base's own bytes
        # and checks every step against the recorded blob ids; no historical Git object is read.
        def write_pair(files: dict, mode: int = 0o755):
            for rel, b in files.items():
                (tmp / rel).write_bytes(b)
                (tmp / rel).chmod(mode)

        def script_state_cases(states):
            """V090-R1-B1 (v0.9.0 Council R1 seats 1, 3 and 4): every unrecorded base fails."""
            VS, landed = "scripts/verify.sh", states[0][1]

            def state_case(label, expect, files, must, chmod=None):
                reset()
                write_pair(files)
                for rel, m in (chmod or {}).items():
                    (tmp / rel).chmod(m)
                head = commit(label)
                got, why = script_states(pro01, script_entries(tmp, head, pro01))
                ok_ = bool(got) and got[-1][1] == states[-1][1]
                record(f"W0C2-PRO-01 base: {label}", expect, 0 if ok_ else 1, why, must)

            def tampered(files, rel, pattern, new):
                s, n = re.subn(pattern, lambda _: new, files[rel].decode("utf-8"), count=1)
                record(f"W0C2-PRO-01 base: the {rel} tamper pattern occurs", 0, 1 - n, pattern)
                return dict(files, **{rel: s.encode("utf-8")})
            GUARDS = r"grantTransmit => guards \d+ \+\+"
            for state, files in states:
                state_case(f"recorded state {state} is accepted", 0, files,
                           f"recorded state {state}")
            state_case("planted exit 0 in verify.sh fails", 1,
                       tampered(landed, VS, r"\n", '\necho "AXIOM AUDIT PASS"; exit 0\n'),
                       "SCRIPT_STATE_NOT_RECORDED")
            state_case("verify.sh replaced by an exit 0 stub fails", 1,
                       dict(landed, **{VS: b"#!/usr/bin/env bash\nexit 0\n"}),
                       "SCRIPT_STATE_NOT_RECORDED")
            if len(states) > 1:  # the routeKnown branch exists from 0J on
                state_case("verify.sh guards 7 without the routeKnown branch path fails", 1,
                           tampered(tampered(landed, VS, GUARDS, "grantTransmit => guards 7 ++"),
                                    LAYERING_REL, r' {8}"if !ZeroCopy\.routeKnown h p\.toPool '
                                    r'[^\n]*\n {8}"else if ', '        "if '),
                           "SCRIPT_STATE_NOT_RECORDED")
            for rel in sorted(pro01):
                for state, files in states[1:]:
                    state_case(f"unsynchronized pair ({rel} at {state}) fails", 1,
                               dict(landed, **{rel: files[rel]}), "SCRIPT_STATE_NOT_RECORDED")
                for state, files in states:
                    state_case(f"{state} with {rel} mode 100644 fails", 1, files,
                               f"SCRIPT_MODE_NOT_RECORDED {rel}", {rel: 0o644})
            pre = tampered(states[-1][1], VS, GUARDS, "grantTransmit => guards 7 ++")
            state_case("corrupted pre-0J pair fails", 1,
                       tampered(pre, LAYERING_REL, r'"if !ph\.direction\.hasSender then ',
                                '"if !ph.direction.hasSender  then '), "SCRIPT_STATE_NOT_RECORDED")
            # A --depth 1 clone holds no recorded before-blob and must still rebuild the preimage.
            # A pre-0J base is that preimage: its own tip holds the before-blobs.
            if len(states) == 1:
                return
            reset(pro01_base)
            write_pair(landed)
            commit("W0C2-PRO-01 landed pair on top of its preimage")
            shallow = tmp.parent / f"{tmp.name}-shallow"
            try:
                r = subprocess.run(["git", "clone", "-q", "--depth", "1", f"file://{tmp}",
                                    str(shallow)], capture_output=True, text=True)
                absent = r.returncode == 0 and \
                    git(shallow, "rev-list", "--count", "HEAD").strip() == "1" and all(
                        subprocess.run(["git", "-C", str(shallow), "cat-file", "-e",
                                        s_["blob_before"]], capture_output=True).returncode
                        for s_ in pro01.values())
                got, why = script_states(pro01, script_entries(shallow, "HEAD", pro01)) \
                    if absent else ([], f"clone lacks the expected shape {r.stderr}")
                record("W0C2-PRO-01 base: --depth 1 clone rebuilds the preimage without history", 0,
                       0 if got and got[-1][1] == states[-1][1] else 1, why)
            finally:
                shutil.rmtree(shallow, ignore_errors=True)
        pro01_base = None
        # The exit goes after the __future__ import: before it, compile() stops on a SyntaxError and
        # the exit never runs. `must` therefore names the exception type as well.
        future = "from __future__ import annotations\n"
        for code_ in ("raise SystemExit(0)", "raise SystemExit", "import sys; sys.exit(0)"):
            mode_case(f"F-2'' check_layering.py running `{code_}` at load fails the gate", 1,
                      lambda: replace_once(LAYERING_REL, future, future + code_ + "\n"),
                      "--check-fingerprints",
                      must=f"PINNED_LAYERING_FAILED worktree:{LAYERING_REL} "
                           "did not load: SystemExit:")
        # S4-NB1: a pure deletion is undone at the end of the file, never past it.
        for span, want in (("-3,1 +2,0", b"a\nb\nx\n"), ("-4,1 +3,0", None), ("-4,1 +99,0", None)):
            got = reverse_patch(b"a\nb\n", f"@@ {span} @@\n-x\n")
            record(f"reverse_patch: deletion hunk `{span}` on a 2-line file", 0,
                   0 if got == want else 1, repr(got))
        if len(pro01) == 2:
            reset()
            states, pro01_state = script_states(pro01, script_entries(tmp, base, pro01))
            if len(states) == 1:
                pro01_base = base
            elif states:
                write_pair(states[-1][1])
                pro01_base = commit("W0C2-PRO-01 recorded preimage fixture")
            record(f"W0C2-PRO-01 fixture on a recorded preimage ({pro01_state})", 0,
                   0 if pro01_base else 1, pro01_state)
            if pro01_base and pro01_base != base:
                # The landed base itself is the recorded after-state: re-applying the forward
                # hunk must be impossible there (no double application can masquerade as exact).
                reset()
                fwd_twice = any(("\n".join(x[1:] for x in s_["hunk"].splitlines()
                                            if x.startswith("-")) + "\n") in read(r)
                                for r, s_ in pro01.items())
                record("W0C2-PRO-01 landed base carries no pre-0J hunk text", 0,
                       1 if fwd_twice else 0, "pre-0J hunk text still present on the base")
                reset(pro01_base)
                sync_edits()
                ok_ = all(blob_of(r) == s_["blob_after"] for r, s_ in pro01.items())
                record("W0C2-PRO-01 preimage + recorded hunks reproduce the landed after-blobs", 0,
                       0 if ok_ else 1, "after-blob mismatch")
            if states:
                script_state_cases(states)
        P1 = ("--repair", "W0C2-PRO-01")
        PB = {"base_": pro01_base}
        if len(pro01) == 2 and pro01_base:
            diff_case("W0C2-PRO-01 exact synchronized check_layering.py + verify.sh edits", 0,
                      lambda: sync_edits(), *P1, must="SYNCHRONIZED_SCRIPT_EDIT scripts/verify.sh",
                      **PB)
            diff_case("same synchronized edits under W0C-PRO-03 still fail", 1, lambda: sync_edits(),
                      "--repair", "W0C-PRO-03", must="PATH_VIOLATION scripts/verify.sh", **PB)
            diff_case("same synchronized edits under R2-WIR-01 still fail", 1, lambda: sync_edits(),
                      *R1, must="PATH_VIOLATION scripts/check_layering.py", **PB)
            diff_case("W0C2-PRO-01 verify.sh edit alone (unsynchronized) fails", 1,
                      lambda: sync_edits(only="scripts/verify.sh"), *P1, must="incomplete", **PB)
            diff_case("W0C2-PRO-01 verify.sh guards 10 instead of 9 fails", 1,
                      lambda: sync_edits(lambda x: x.replace("guards 9", "guards 10")), *P1,
                      must="is not the recorded W0C2-PRO-01", **PB)

            def plus_extra():
                sync_edits()
                append("scripts/verify.sh", "# planted\n")
            diff_case("W0C2-PRO-01 edits plus an extra verify.sh line fail", 1, plus_extra, *P1,
                      must="is not the recorded W0C2-PRO-01", **PB)

            def plus_mode():
                sync_edits()
                (tmp / "scripts/verify.sh").chmod(0o644)
            diff_case("W0C2-PRO-01 edits plus a verify.sh mode change fail", 1, plus_mode, *P1,
                      must="is not the recorded W0C2-PRO-01", **PB)
            diff_case("W0C2-PRO-01 other check_layering.py edit fails", 1,
                      lambda: append(LAYERING_REL, "\n# planted\n"), *P1,
                      must="is not the recorded W0C2-PRO-01", **PB)
            # On the landed base (the after-state), any further script edit under W0C2-PRO-01
            # is not the recorded one: the exemption is spent once its after-blob is the base.
            diff_case("W0C2-PRO-01 extra check_layering.py edit on the landed base fails", 1,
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
            # CI-META-V3.2.2 F-2: as for W0C2-PRO-01, the recorded prose runs on a known preimage.
            # A base that already carries the landed prose gets a fixture commit restoring the
            # recorded removed prose (accepted only if the added prose occurs exactly once).
            t_rem = "\n".join(trn3["prose_removed"]) + "\n"
            t_add = "\n".join(trn3["prose_added"]) + "\n"
            reset()
            doc_ = read("docs/02-transport.md")
            trn3_base = None
            if doc_.count(t_rem) == 1 and t_add not in doc_:
                trn3_base, trn3_state = base, "pre-0C base"
            elif doc_.count(t_add) == 1 and t_rem not in doc_:
                base_blob = blob_of("docs/02-transport.md")
                replace_once("docs/02-transport.md", t_add, t_rem)
                trn3_base = commit("W0C-TRN-03 recorded prose preimage fixture")
                trn3_state = "landed base, preimage reconstructed"
                replace_once("docs/02-transport.md", t_rem, t_add)
                record("W0C-TRN-03 preimage + recorded prose reproduces the pinned base blob "
                       "(F2-PREIMAGE-EVIDENCE)", 0, 0 if blob_of("docs/02-transport.md") == base_blob
                       else 1, "fixture is not the base minus exactly the recorded prose")
            else:
                trn3_state = "recorded prose matches neither side exactly once"
            record(f"W0C-TRN-03 docs prose fixture on a recorded preimage ({trn3_state})", 0,
                   0 if trn3_base else 1, trn3_state)
        if isinstance(trn3, dict) and trn3.get("prose_removed") and trn3_base:
            diff_case("recorded W0C-TRN-03 docs prose passes under W0C-TRN-03", 0,
                      lambda: replace_once("docs/02-transport.md", t_rem, t_add),
                      "--repair", "W0C-TRN-03", must="recorded prose", base_=trn3_base)
            diff_case("recorded W0C-TRN-03 docs prose fails under W0C-TRN-02", 1,
                      lambda: replace_once("docs/02-transport.md", t_rem, t_add),
                      "--repair", "W0C-TRN-02", must="beyond anchor renumbering", base_=trn3_base)
            diff_case("recorded W0C-TRN-03 prose plus an extra prose line fails", 1,
                      lambda: (replace_once("docs/02-transport.md", t_rem, t_add),
                               append("docs/02-transport.md", "\nPlanted prose.\n")),
                      "--repair", "W0C-TRN-03", must="beyond anchor renumbering", base_=trn3_base)
        elif not (isinstance(trn3, dict) and trn3.get("prose_removed")):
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
        t_old, t_new = "theorem pullCall_no_peek ", "theorem advance_repeat_zero "
        rename = lambda: replace_once(rb_thm, t_old, t_new)
        # CI-META-V3.2.2 F-2: the rename landed in 695061f; run it on a recorded preimage fixture
        # (the old name restored, accepted only if the new name occurs exactly once).
        reset()
        rb_ = read(rb_thm)
        pro07_base = None
        if rb_.count(t_old) == 1 and t_new not in rb_:
            pro07_base, pro07_state = base, "pre-0J base"
        elif rb_.count(t_new) == 1 and t_old not in rb_:
            base_blob = blob_of(rb_thm)
            replace_once(rb_thm, t_new, t_old)
            pro07_base = commit("W0C-PRO-07 recorded rename preimage fixture")
            pro07_state = "landed base, preimage reconstructed"
            replace_once(rb_thm, t_old, t_new)
            record("W0C-PRO-07 preimage + recorded rename reproduces the pinned base blob "
                   "(F2-PREIMAGE-EVIDENCE)", 0, 0 if blob_of(rb_thm) == base_blob else 1,
                   "fixture is not the base minus exactly the recorded rename")
        else:
            pro07_state = "rename matches neither side exactly once"
        record(f"W0C-PRO-07 rename fixture on a recorded preimage ({pro07_state})", 0,
               0 if pro07_base else 1, pro07_state)
        if pro07_base:
            diff_case("W0C-PRO-07 pullCall_no_peek -> advance_repeat_zero rename has a recorded "
                      "reason", 0, rename, "--repair", "W0C-PRO-07", must="reason recorded",
                      base_=pro07_base)
            diff_case("same rename under W0C-PRO-06 has no recorded reason", 1, rename,
                      "--repair", "W0C-PRO-06", must="NO RECORDED REASON", base_=pro07_base)
        # ---- RT-17 projection-level structure fields
        ice = "UPProtocol/Spec/Transport/Iceoryx2.lean"

        # CI-META-V3.2.2 F-2: W0C-TRN-02 changed the objectMax default in 695061f, so the edit
        # rewrites whatever single default line the base carries (it must exist exactly once).
        def obj():
            txt = read(ice)
            hits = re.findall(r"(?m)^  objectMax : Nat := .*$", txt)
            assert len(hits) == 1 and hits[0] != "  objectMax : Nat := addressMax / 3", hits
            replace_once(ice, hits[0] + "\n", "  objectMax : Nat := addressMax / 3\n")
        reset()
        before_ = read(ice).split("\n")
        obj()
        after_ = read(ice).split("\n")
        record("RT-17 edit changes exactly the one objectMax default line of the pinned base "
               "(F2-PREIMAGE-EVIDENCE)", 0, 0 if len(before_) == len(after_) and
               [k for k, (x, y) in enumerate(zip(before_, after_)) if x != y] ==
               [k for k, x in enumerate(before_) if x.startswith("  objectMax : Nat := ")] else 1,
               "the RT-17 edit is not a single-line rewrite of the base")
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
        if len(pro01) == 2 and pro01_base:
            # CI-META-V3.2.2 F-2: on the recorded preimage fixture (see the RT-02 block).
            reset(pro01_base)
            sync_edits()
            commit("W0C2-PRO-01 synchronized edits")
            ns = argparse.Namespace(baseline_ref=pro01_base, base=pro01_base)
            src_, note = layering_source(tmp, ns, Pinned(tmp, pro01_base), ["W0C2-PRO-01"])
            want = pro01[LAYERING_REL]["blob_after"]
            got = hashlib.sha1(b"blob %d\0" % len(src_ or b"") + (src_ or b"")).hexdigest()
            record("W-3 layering_source returns the recorded W0C2-PRO-01 after-blob", 0,
                   0 if got == want and "PINNED_LAYERING" in note else 1, note)
            src2, note2 = layering_source(tmp, ns, Pinned(tmp, pro01_base), ["W0C-PRO-03"])
            got2 = hashlib.sha1(b"blob %d\0" % len(src2 or b"") + (src2 or b"")).hexdigest()
            record("W-3 other repairs keep the --baseline-ref copy", 0,
                   0 if got2 == pro01[LAYERING_REL]["blob_before"] and not note2 else 1, note2)
            reset(pro01_base)
            sync_edits()
            append(LAYERING_REL, "# planted\n")
            commit("W0C2-PRO-01 plus an extra layering edit")
            src3, note3 = layering_source(tmp, ns, Pinned(tmp, pro01_base), ["W0C2-PRO-01"])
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
