#!/usr/bin/env python3
"""Programmatic Vertical Layering (L1) Import-Graph, Source-Role & Citation Purity Checker.

Enforces the strict L1 vertical layering and source-role dependency invariants over all Lean 4
modules under UPProtocol/ plus UPProtocol.lean:
  Layer 0 (Prelude):           imports ONLY Prelude
  Layer 1 (Basics):            imports ONLY Prelude, Basics
  Layer 2 (NeutralTransport):  imports ONLY Prelude, Basics, NeutralTransport
  Layer 2 (NeutralWires):      imports ONLY Prelude, Basics, NeutralWires
  Layer 2 (NeutralExecution):  imports ONLY Prelude, Basics, NeutralExecution
  Layer 3 (Profile):           imports ONLY Prelude, Basics, Neutral*, Profile (NEVER Safety)
  Layer 4 (Safety):            imports lower neutral + Profile + Safety
  Layer 5 (Root):              UPProtocol umbrella

Source-role direction within and across layers:
  Spec     -> imports ONLY Spec (never Thm, Examples, or Root)
  Thm      -> imports ONLY Spec, Thm (never Examples or Root)
  Examples -> imports ONLY Spec, Thm, Examples (never Root)
  Root     -> imports Spec, Thm, Examples, Root

Also checks (every check is driven by ONE shared Lean 4 lexer, `lex_lean`, that turns comments
into whitespace and blanks string/character-literal bodies while keeping offsets and lines):
  - The complete Lean 4 module header (`module`? `prelude`? then `public`/`private`/`meta`
    modifiers, `import`, `all`, one module per `import`, any whitespace/comment gaps including
    line breaks). Unconsumed header syntax, an `import` after the header, and lexical errors
    (unterminated comments/strings/raw strings/interpolations, malformed character literals)
    fail closed.
  - Direct external imports: only `Lean` in `UPProtocol/Examples/Safety.lean` is permitted; with
    `--compare-elab-edges` the elaborated direct external imports must equal the source set.
  - Spec source role: no standalone proof declarations (`theorem`, `lemma`, `example`), no
    tutorial/diagnostic commands (`#guard`, `#eval`, `#check`, ...), and no tactic blocks
    (`by`) in `UPProtocol/Spec/`, except the enumerated proof-carrying evidence fields in
    `SPEC_EVIDENCE_TACTIC_ALLOWLIST` (exact per-declaration counts).
  - Strict DAG (zero import cycles via Kahn's algorithm)
  - Zero profile/safety SID, path, or language-profile citations (`safety/*`, `safety-*`, `ssr-*`,
    `seooc-*`, `asil-*`, `strict-*`, `seooc`, `asil`, `up-rust`, `rust`) in Layer 0/1/2 neutral
    files; with `--spec-tree`, also zero neutral citations of any SID declared under `safety/`.
  - Non-empty Profile -> Neutral dependencies and Safety -> Profile dependencies
  - Optional `--compare-elab-edges <file>` exact parity check against Lean kernel module headers
  - Optional `--spec-tree <dir>` exact literal `oft-sid` validation against a pinned `up-spec`
    snapshot (the cited spelling must be declared verbatim; revisions only classify stale vs
    missing), plus a recomputed Git tree OID of that snapshot equal to `EXPECTED_TREE_OID`.
  - Tree pins: every 40-hex OID in Lean sources, README and docs equals `EXPECTED_TREE_OID`
    unless its line labels it as a `commit` of another artefact or as `historical`.
  - `--source-scan` (used by scripts/verify.sh step 1): line width <= 100, zero `noncomputable` in
    Spec, zero forbidden constructs, all on the lexer's code view.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import re
import sys
from collections import defaultdict, deque
from pathlib import Path

LAYER_RANK = {
    "Prelude": 0,
    "Basics": 1,
    "NeutralTransport": 2,
    "NeutralWires": 2,
    "NeutralExecution": 2,
    "Profile": 3,
    "Safety": 4,
    "Root": 5,
}

ALLOWED_IMPORT_LAYERS = {
    "Prelude": {"Prelude"},
    "Basics": {"Prelude", "Basics"},
    "NeutralTransport": {"Prelude", "Basics", "NeutralTransport"},
    "NeutralWires": {"Prelude", "Basics", "NeutralWires"},
    "NeutralExecution": {"Prelude", "Basics", "NeutralExecution"},
    "Profile": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
    },
    "Safety": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
        "Safety",
    },
    "Root": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
        "Safety",
    },
}

ALLOWED_IMPORT_ROLES = {
    "Spec": {"Spec"},
    "Thm": {"Spec", "Thm"},
    "Examples": {"Spec", "Thm", "Examples"},
    "Root": {"Spec", "Thm", "Examples", "Root"},
}

NEUTRAL_LAYERS = {"Basics", "NeutralTransport", "NeutralWires", "NeutralExecution"}
# The shared prelude is imported by every layer, so it is held to the same neutral citation and
# vocabulary purity as the neutral layers.
CITATION_SCAN_LAYERS = NEUTRAL_LAYERS | {"Prelude"}

MOD_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
FORBIDDEN_NEUTRAL_RE = re.compile(
    r"safety/(?:requirements|profiles|elements|assurance|languages)/"
    r"|safety/README\.adoc|\bsafety/[a-z0-9_/-]+\.adoc"
    r"|\b(?:ssr|seooc|asil|strict|safety)-[a-z0-9-]+"
    r"|\b(?:seooc|asil|up-rust|rust)\b",
    re.IGNORECASE,
)
SID_RE = re.compile(r"\b(?:req|dsn|def|aou)~[a-z0-9-]+~\d+\b")
SID_DECL_RE = re.compile(r'oft-sid="((?:req|dsn|def|aou)~[a-z0-9-]+~\d+)"')

EXPECTED_TREE_OID = "44d43ce34f28020c1a7d0ea400c6d661fe86c2ba"
TREE_PIN_RE = re.compile(r"\b[0-9a-f]{40}\b")

# Direct imports not rooted at `UPProtocol`: the toolchain's computable standard library (`Std`)
# is permitted anywhere; the `Lean` metaprogramming root is permitted ONLY as the single
# `import Lean` of the Safety example (its kernel-audit `#eval`); every other root is refused.
EXTERNAL_IMPORT_ALLOWLIST = {("UPProtocol/Examples/Safety.lean", "Lean")}
PERMITTED_EXTERNAL_ROOTS = {"Std"}


def external_import_allowed(path: str, target: str) -> bool:
    """Whether a direct non-`UPProtocol` import is permitted in source file `path`."""
    if target.split(".", 1)[0] in PERMITTED_EXTERNAL_ROOTS:
        return True
    return (path, target) in EXTERNAL_IMPORT_ALLOWLIST
# Implicitly added by Lean to every non-`prelude` module's elaborated header.
IMPLICIT_ELAB_IMPORTS = {"Init"}

FORBIDDEN_CODE_RE = re.compile(
    r"(?<![\w'.!?])(sorry|admit|native_decide|unsafe|implemented_by|extern|skipKernelTC|"
    r"addDecl|addAndCompile|modifyEnv|csimp|partial|axiom|run_cmd|run_meta|"
    r"run_elab|elab|macro|syntax|maxHeartbeats)(?![\w'!?])"
    r"|debug\.skipKernelTC"
    r"|(?<!\| )(?<![\w'.!?])opaque(?![\w'!?])"
)
NONCOMPUTABLE_RE = re.compile(r"(?<![\w'.!?])noncomputable(?![\w'!?])")
SPEC_ROLE_RE = re.compile(
    r"(?<![\w'.!?#])(theorem|lemma|example|by)(?![\w'!?])|(?<![\w'.!?])(#[A-Za-z_][\w]*)"
)
DECL_HEAD_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|partial)[ \t]+)*"
    r"(?:def|abbrev|structure|class|instance|inductive|theorem|lemma|example)\b[ \t]*([^\s:({\[]*)",
    re.MULTILINE,
)
# Proof-carrying evidence fields inside Spec definitions. These are dependent-type obligations
# (e.g. `codecVerified`, `tokenOk`, `admitted`) that must be discharged where the value is built;
# they are not standalone theorems or tutorials. Exact `(path, declaration) -> count` pins make any
# new tactic block anywhere else in Spec fail.
SPEC_EVIDENCE_TACTIC_ALLOWLIST: dict[tuple[str, str], int] = {
    # `TransmitState.codecVerified` discharged at grant/write/publish/return (R03).
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "grantTransmit"): 1,
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "writeTransmit"): 2,
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "publishTransmit"): 1,
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "returnUnsent"): 1,
    # `MetadataEncodingWitness.tokenOk` and `ProfileHandle.admitted` of the checked E03 fixture.
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "e03PrefixedWitness"): 1,
    ("UPProtocol/Spec/Profile/Transport/Iceoryx2.lean", "e03SendHandle"): 2,
    # Key and sending-tuple coherence fields of the role-bound sender (W-lane sender index).
    ("UPProtocol/Spec/Profile/Wires/Sender.lean", "openBoundSender"): 2,
}


def classify_module(mod: str) -> tuple[str, str]:
    if mod == "UPProtocol":
        return "Root", "Root"
    parts = mod.split(".")
    if len(parts) < 3 or parts[0] != "UPProtocol":
        raise ValueError(f"Unclassified UPProtocol module: {mod}")
    role = parts[1]
    if role not in ("Spec", "Thm", "Examples"):
        raise ValueError(f"Unknown source role '{role}' in module '{mod}'")
    domain = parts[2]
    if domain == "Prelude":
        return "Prelude", role
    if domain == "Basics":
        return "Basics", role
    if domain == "Transport":
        return "NeutralTransport", role
    if domain == "Wires":
        return "NeutralWires", role
    if domain == "Execution":
        return "NeutralExecution", role
    if domain == "Profile":
        return "Profile", role
    if domain == "Safety":
        return "Safety", role
    raise ValueError(f"Unknown domain '{domain}' in module '{mod}'")


def path_to_module(path: str) -> str:
    if path == "UPProtocol.lean":
        return "UPProtocol"
    return path[:-5].replace("/", ".")


# ---------------------------------------------------------------------------------------------
# Shared Lean 4 source lexer (used by this checker AND by scripts/verify.sh `--source-scan`).
#
# The lexer produces a *code view* of the source with exactly the same length and line structure:
# every comment (line, nested block, doc and module-doc comments), every string-literal body, and
# every character-literal body is replaced by spaces (newlines are kept), so that
#   * comments act as whitespace and can never splice two tokens together (`set_option/- -/x`),
#   * quoted text can never hide or fake code (`'"'` is a character literal, not a string start),
#   * offsets and line numbers of every remaining token are unchanged.
# Interpolated strings (`s!"..{e}.."`, `m!`, `f!`, ...) keep the interpolated code visible.
# Raw strings (`r"..."`, `r#"..."#`) are supported. Identifier primes (`h'`) are not mistaken for
# character literals. Any unterminated comment, string, raw string, character literal or
# interpolation, and any stray `'` that is neither a prime nor a well-formed character literal,
# is reported as a lexical error (fail closed).
# ---------------------------------------------------------------------------------------------

CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[\\'\"ntr])|[^\\'\n])'"
)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?"


class LexResult:
    """Code view plus lexical errors for one Lean source file."""

    def __init__(self, src: str) -> None:
        self.src = src
        self.code: list[str] = list(src)
        self.errors: list[tuple[int, str]] = []

    def blank(self, a: int, b: int) -> None:
        for k in range(a, b):
            if self.code[k] != "\n":
                self.code[k] = " "

    def line_of(self, off: int) -> int:
        return self.src.count("\n", 0, off) + 1

    def code_text(self) -> str:
        return "".join(self.code)


def _scan_block_comment(r: LexResult, i: int) -> int:
    src, n = r.src, len(r.src)
    depth, j = 1, i + 2
    while j < n and depth:
        if src.startswith("/-", j):
            depth += 1
            j += 2
        elif src.startswith("-/", j):
            depth -= 1
            j += 2
        else:
            j += 1
    if depth:
        r.errors.append((r.line_of(i), "unterminated block comment"))
    r.blank(i, j)
    return j


def _scan_string(r: LexResult, i: int, interp: bool) -> int:
    """`i` points at the opening quote. Returns the index after the closing quote."""
    src, n = r.src, len(r.src)
    j = i + 1
    seg = j
    while j < n:
        c = src[j]
        if c == "\\":
            if j + 1 >= n:
                break
            j += 2
            continue
        if c == '"':
            r.blank(seg, j)
            return j + 1
        if interp and c == "{":
            r.blank(seg, j)
            j = _scan_code(r, j + 1, in_interp=True)
            if j >= n or src[j] != "}":
                r.errors.append((r.line_of(i), "unterminated string interpolation"))
                return n
            j += 1
            seg = j
            continue
        j += 1
    r.errors.append((r.line_of(i), "unterminated string literal"))
    r.blank(seg, n)
    return n


def _scan_raw_string(r: LexResult, i: int) -> int | None:
    """`i` points at `r`. Returns end index, or None when this is not a raw string."""
    src, n = r.src, len(r.src)
    j = i + 1
    hashes = 0
    while j < n and src[j] == "#":
        hashes += 1
        j += 1
    if j >= n or src[j] != '"':
        return None
    close = '"' + "#" * hashes
    end = src.find(close, j + 1)
    if end < 0:
        r.errors.append((r.line_of(i), "unterminated raw string literal"))
        r.blank(j + 1, n)
        return n
    r.blank(j + 1, end)
    return end + len(close)


def _scan_code(r: LexResult, i: int, in_interp: bool = False) -> int:
    src, n = r.src, len(r.src)
    brace = 0
    while i < n:
        ch = src[i]
        prev = src[i - 1] if i > 0 else ""
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            r.blank(i, j)
            i = j
            continue
        if src.startswith("/-", i):
            i = _scan_block_comment(r, i)
            continue
        if ch == "«":
            j = src.find("»", i + 1)
            if j < 0:
                r.errors.append((r.line_of(i), "unterminated «» identifier"))
                return n
            i = j + 1
            continue
        if ch == "r" and not (prev and _is_ident_char(prev)):
            end = _scan_raw_string(r, i)
            if end is not None:
                i = end
                continue
        if ch == '"':
            interp = prev == "!" and i >= 2 and _is_ident_char(src[i - 2])
            i = _scan_string(r, i, interp)
            continue
        if ch == "'":
            if prev and (_is_ident_char(prev) or prev == "]"):
                i += 1  # identifier prime, or the `xs[i]'h` proof-carrying index form
                continue
            m = CHAR_LIT_RE.match(src, i)
            if not m:
                r.errors.append((r.line_of(i), "malformed character literal or stray quote"))
                i += 1
                continue
            r.blank(i + 1, m.end() - 1)
            i = m.end()
            continue
        if in_interp:
            if ch == "{":
                brace += 1
            elif ch == "}":
                if brace == 0:
                    return i
                brace -= 1
        i += 1
    return i


def lex_lean(src: str) -> LexResult:
    """Lex a whole Lean 4 file into a same-shape code view plus lexical errors."""
    r = LexResult(src)
    _scan_code(r, 0)
    return r


HEADER_TOKEN_RE = re.compile(r"\S+")
HEADER_MODIFIERS = ("public", "private", "meta")


def parse_header(code: str) -> tuple[list[tuple[str, int]], list[str], int]:
    """Parse the complete Lean 4 module header from a code view.

    Grammar (Lean 4.36): `module`? `prelude`? (`public`|`private`)? `meta`? `import` `all`? ident,
    repeated; one module per `import`, tokens may be separated by any whitespace including
    newlines and (already blanked) comments. Returns `(imports, errors, header_end_offset)` where
    each import is `(module, offset)`. Any `import` keyword after the header is an error.
    """
    toks = [(m.group(0), m.start()) for m in HEADER_TOKEN_RE.finditer(code)]
    imports: list[tuple[str, int]] = []
    errors: list[str] = []
    k = 0
    if k < len(toks) and toks[k][0] == "module":
        k += 1
    if k < len(toks) and toks[k][0] == "prelude":
        k += 1
    while k < len(toks):
        j = k
        while j < len(toks) and toks[j][0] in HEADER_MODIFIERS:
            j += 1
        if j >= len(toks) or toks[j][0] != "import":
            if j != k:
                errors.append(f"dangling import modifier at offset {toks[k][1]}")
            break
        j += 1
        if j < len(toks) and toks[j][0] == "all":
            j += 1
        if j >= len(toks) or not MOD_NAME_RE.match(toks[j][0]):
            off = toks[j][1] if j < len(toks) else len(code)
            errors.append(f"import without a module name at offset {off}")
            k = j
            break
        imports.append((toks[j][0], toks[j][1]))
        k = j + 1
    header_end = toks[k][1] if k < len(toks) else len(code)
    for m in re.finditer(r"(?<![\w'.!?])import(?![\w'!?])", code[header_end:]):
        errors.append(f"import keyword after the module header at offset {header_end + m.start()}")
    return imports, errors, header_end


def enclosing_decl(code: str, off: int) -> str:
    """Name of the nearest declaration head at or before `off` in a code view."""
    name = "<header>"
    for m in DECL_HEAD_RE.finditer(code, 0, off + 1):
        if m.start() <= off:
            name = m.group(1) or "<anonymous>"
    return name


def parse_imports(path: str) -> tuple[list[str], list[dict]]:
    """Parse the full Lean 4 module header with the shared lexer."""
    src = Path(path).read_text(encoding="utf-8")
    lexed = lex_lean(src)
    malformed: list[dict] = [
        {"path": path, "line": ln, "text": msg} for ln, msg in lexed.errors
    ]
    code = lexed.code_text()
    imps, errs, _ = parse_header(code)
    for e in errs:
        malformed.append({"path": path, "text": e})
    return [m for m, _ in imps], malformed


def spec_role_findings(path: str) -> tuple[list[dict], dict[tuple[str, str], int]]:
    """Standalone proofs, tutorial commands and tactic blocks in a Spec source file."""
    src = Path(path).read_text(encoding="utf-8")
    code = lex_lean(src).code_text()
    findings: list[dict] = []
    tactic_counts: dict[tuple[str, str], int] = defaultdict(int)
    for m in SPEC_ROLE_RE.finditer(code):
        tok = m.group(1) or m.group(2)
        line = src.count("\n", 0, m.start()) + 1
        if tok == "by":
            tactic_counts[(path, enclosing_decl(code, m.start()))] += 1
            continue
        findings.append({"path": path, "line": line, "token": tok,
                         "reason": "Spec role forbids standalone proofs and tutorial commands"})
    return findings, tactic_counts


def source_scan(lean_files: list[str]) -> int:
    """verify.sh step 1: width, Spec computability and forbidden constructs on the code view."""
    width_bad, spec_noncomp, forbidden, lex_errors = [], [], [], []
    for path in lean_files:
        src = Path(path).read_text(encoding="utf-8")
        for lineno, raw in enumerate(src.splitlines(), 1):
            if len(raw) > 100:
                width_bad.append((path, lineno, len(raw)))
        lexed = lex_lean(src)
        lex_errors.extend((path, ln, msg) for ln, msg in lexed.errors)
        code_lines = lexed.code_text().splitlines()
        for lineno, code in enumerate(code_lines, 1):
            if path.startswith("UPProtocol/Spec/") and NONCOMPUTABLE_RE.search(code):
                spec_noncomp.append((path, lineno, code.strip()))
            for m in FORBIDDEN_CODE_RE.finditer(code):
                forbidden.append((path, lineno, m.group(0), code.strip()))
        _, header_errs, _ = parse_header(lexed.code_text())
        lex_errors.extend((path, 0, e) for e in header_errs)
    lakefile = Path("lakefile.toml").read_text(encoding="utf-8")
    for lineno, raw in enumerate(lakefile.splitlines(), 1):
        line = raw.split("#", 1)[0]
        m = re.search(r"skipKernelTC|maxHeartbeats|moreLeanArgs", line)
        if m:
            forbidden.append(("lakefile.toml", lineno, m.group(0), line.strip()))
    print(
        f"SOURCE_SCAN_FILES={len(lean_files)} WIDTH_GT_100={len(width_bad)} "
        f"SPEC_NONCOMPUTABLE={len(spec_noncomp)} FORBIDDEN={len(forbidden)} "
        f"LEXICAL_ERRORS={len(lex_errors)}"
    )
    for tag, items in (("WIDTH_VIOLATION", width_bad), ("SPEC_NONCOMPUTABLE", spec_noncomp),
                       ("FORBIDDEN_CONSTRUCT", forbidden), ("LEXICAL_ERROR", lex_errors)):
        for x in items[:20]:
            print(f"{tag}:", x, file=sys.stderr)
    return 1 if (width_bad or spec_noncomp or forbidden or lex_errors) else 0


def git_tree_oid(root: Path) -> str:
    """Recompute the Git tree OID of a working directory (blobs, executables, symlinks)."""

    def tree(d: Path) -> bytes:
        entries = []
        for name in os.listdir(d):
            if name == ".git":
                continue
            p = d / name
            if p.is_symlink():
                data = os.readlink(p).encode()
                oid = hashlib.sha1(b"blob %d\0" % len(data) + data).digest()
                entries.append((name.encode(), b"120000", oid, False))
            elif p.is_dir():
                sub = tree(p)
                if sub is None:
                    continue
                entries.append((name.encode(), b"40000", sub, True))
            else:
                data = p.read_bytes()
                oid = hashlib.sha1(b"blob %d\0" % len(data) + data).digest()
                mode = b"100755" if os.access(p, os.X_OK) else b"100644"
                entries.append((name.encode(), mode, oid, False))
        if not entries:
            return None  # Git does not record empty directories
        entries.sort(key=lambda e: e[0] + (b"/" if e[3] else b""))
        body = b"".join(mode + b" " + name + b"\0" + oid for name, mode, oid, _ in entries)
        return hashlib.sha1(b"tree %d\0" % len(body) + body).digest()

    return tree(root).hex()


def tree_pin_findings(paths: list[str]) -> list[dict]:
    """Every 40-hex tree pin must equal `EXPECTED_TREE_OID` unless labelled commit/historical."""
    out: list[dict] = []
    for path in paths:
        for lineno, raw in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
            low = raw.lower()
            # A 40-hex OID is a tree pin unless the line labels it as a commit of another
            # artefact (e.g. the W3C draft) or as explicitly historical.
            if "commit" in low or "historical" in low:
                continue
            for oid in TREE_PIN_RE.findall(raw):
                if oid != EXPECTED_TREE_OID:
                    out.append({"path": path, "line": lineno, "oid": oid,
                                "expected": EXPECTED_TREE_OID})
    return out


def index_spec_tree(spec_tree: Path) -> tuple[set[str], dict[str, set[str]], dict[str, set[str]]]:
    """Literal declared SIDs, base -> literal spellings, and literal SID -> defining paths."""
    literal: set[str] = set()
    by_base: dict[str, set[str]] = defaultdict(set)
    paths: dict[str, set[str]] = defaultdict(set)
    for adoc in sorted(spec_tree.rglob("*.adoc")):
        rel = adoc.relative_to(spec_tree).as_posix()
        txt = adoc.read_text(encoding="utf-8", errors="ignore")
        for sid in SID_DECL_RE.findall(txt):
            literal.add(sid)
            by_base[sid.rsplit("~", 1)[0]].add(sid)
            paths[sid].add(rel)
    return literal, by_base, paths


def validate_sids(spec_tree: Path) -> tuple[list[dict], list[dict], int]:
    """Validate every cited `oft-sid` literally against a pinned `up-spec` tree.

    A citation passes only when its exact spelling is declared. The base-to-literal map is used
    only afterwards, to classify a failure as stale (base declared with another spelling, e.g. a
    different or zero-padded revision) or missing (base not declared at all).
    """
    literal, by_base, _ = index_spec_tree(spec_tree)
    stale: list[dict] = []
    missing: list[dict] = []
    checked = 0
    targets = sorted(
        glob.glob("UPProtocol/**/*.lean", recursive=True)
        + ["UPProtocol.lean"]
        + glob.glob("docs/*.md")
    )
    for path in targets:
        for lineno, raw in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
            for sid in SID_RE.findall(raw):
                checked += 1
                if sid in literal:
                    continue
                base = sid.rsplit("~", 1)[0]
                if base in by_base:
                    stale.append({"file": path, "line": lineno, "sid": sid,
                                  "stage5": sorted(by_base[base])})
                else:
                    missing.append({"file": path, "line": lineno, "sid": sid})
    return stale, missing, checked


def main() -> int:
    parser = argparse.ArgumentParser(description="Check L1 vertical layering and role rules.")
    parser.add_argument("--emit-json", default=None, help="Optional JSON output path.")
    parser.add_argument(
        "--compare-elab-edges",
        default=None,
        help="Optional tab-separated `<from>\\t<to>` file dumped from Lean kernel module headers.",
    )
    parser.add_argument(
        "--spec-tree",
        default=None,
        help="Optional pinned `up-spec` directory to validate every cited `oft-sid`.",
    )
    parser.add_argument(
        "--source-scan",
        action="store_true",
        help="Run only the verify.sh step-1 width/noncomputable/forbidden scan on the code view.",
    )
    args = parser.parse_args()

    lean_files = sorted(glob.glob("UPProtocol/**/*.lean", recursive=True) + ["UPProtocol.lean"])
    if args.source_scan:
        return source_scan(lean_files)
    spec_role_violations: list[dict] = []
    tactic_counts: dict[tuple[str, str], int] = defaultdict(int)
    modules: dict[str, dict] = {}
    project_edges: list[dict[str, str]] = []
    import_violations: list[dict[str, str]] = []
    role_violations: list[dict[str, str]] = []
    citation_violations: list[dict] = []
    malformed_imports: list[dict] = []

    for path in lean_files:
        mod = path_to_module(path)
        layer, role = classify_module(mod)
        imps, bad = parse_imports(path)
        malformed_imports.extend(bad)
        local_imps = [i for i in imps if i == "UPProtocol" or i.startswith("UPProtocol.")]
        ext_imps = [i for i in imps if i not in local_imps]
        for ext in ext_imps:
            if not external_import_allowed(path, ext):
                import_violations.append(
                    {"from": mod, "to": ext, "path": path,
                     "reason": "Direct external import outside the Safety example allowance"}
                )
        if role == "Spec":
            found, counts = spec_role_findings(path)
            spec_role_violations.extend(found)
            for k, v in counts.items():
                tactic_counts[k] += v
        modules[mod] = {
            "path": path,
            "layer": layer,
            "role": role,
            "rank": LAYER_RANK[layer],
            "local_imports": local_imps,
            "external_imports": ext_imps,
        }

    # Spec tactic blocks: exact per-declaration evidence allowlist (fail closed both ways).
    for key, cnt in sorted(tactic_counts.items()):
        allowed = SPEC_EVIDENCE_TACTIC_ALLOWLIST.get(key, 0)
        if cnt != allowed:
            spec_role_violations.append(
                {"path": key[0], "declaration": key[1], "token": "by", "count": cnt,
                 "allowed": allowed,
                 "reason": "Spec role forbids tactic blocks outside enumerated evidence fields"}
            )
    for key, allowed in sorted(SPEC_EVIDENCE_TACTIC_ALLOWLIST.items()):
        if key not in tactic_counts:
            spec_role_violations.append(
                {"path": key[0], "declaration": key[1], "token": "by", "count": 0,
                 "allowed": allowed, "reason": "Stale Spec evidence allowlist entry"}
            )
    role_violations.extend(spec_role_violations)

    # Check vertical import edges, source-role direction, and build graph for DAG check
    indegree: dict[str, int] = {m: 0 for m in modules}
    adj: dict[str, list[str]] = defaultdict(list)
    safety_to_profile_edges: list[dict[str, str]] = []
    profile_to_neutral_edges: list[dict[str, str]] = []

    for mod, info in sorted(modules.items()):
        src_layer = info["layer"]
        src_role = info["role"]
        allowed_layers = ALLOWED_IMPORT_LAYERS[src_layer]
        allowed_roles = ALLOWED_IMPORT_ROLES[src_role]
        for target in info["local_imports"]:
            if target not in modules:
                import_violations.append(
                    {
                        "from": mod,
                        "from_layer": src_layer,
                        "from_role": src_role,
                        "to": target,
                        "to_layer": "MISSING",
                        "to_role": "MISSING",
                        "reason": "Import target module not found in repository",
                    }
                )
                continue
            dst_layer = modules[target]["layer"]
            dst_role = modules[target]["role"]
            edge = {
                "from": mod,
                "from_layer": src_layer,
                "from_role": src_role,
                "to": target,
                "to_layer": dst_layer,
                "to_role": dst_role,
            }
            project_edges.append(edge)
            # Edge direction in dependency DAG: target -> mod
            adj[target].append(mod)
            indegree[mod] += 1
            if dst_layer not in allowed_layers:
                import_violations.append(
                    {
                        **edge,
                        "reason": f"Layer '{src_layer}' is forbidden from importing layer '{dst_layer}'",
                    }
                )
            if dst_role not in allowed_roles:
                v = {
                    **edge,
                    "reason": f"Source role '{src_role}' is forbidden from importing role '{dst_role}'",
                }
                role_violations.append(v)
                import_violations.append(v)
            if src_layer == "Safety" and dst_layer == "Profile":
                safety_to_profile_edges.append(edge)
            if src_layer == "Profile" and dst_layer in NEUTRAL_LAYERS:
                profile_to_neutral_edges.append(edge)

    # Topological sort (Kahn's algorithm) to prove strict DAG
    q = deque(sorted(m for m, deg in indegree.items() if deg == 0))
    topo_order: list[str] = []
    while q:
        u = q.popleft()
        topo_order.append(u)
        for v in sorted(adj[u]):
            indegree[v] -= 1
            if indegree[v] == 0:
                q.append(v)
    cycles_detected = len(topo_order) != len(modules)

    # Check neutral layer citation and vocabulary purity
    for mod, info in sorted(modules.items()):
        if info["layer"] not in CITATION_SCAN_LAYERS:
            continue
        with open(info["path"], encoding="utf-8") as f:
            for lineno, raw in enumerate(f, 1):
                m = FORBIDDEN_NEUTRAL_RE.search(raw)
                if m:
                    citation_violations.append(
                        {
                            "module": mod,
                            "layer": info["layer"],
                            "role": info["role"],
                            "path": info["path"],
                            "line": lineno,
                            "match": m.group(0),
                            "text": raw.strip(),
                        }
                    )

    layer_counts: dict[str, int] = defaultdict(int)
    role_counts: dict[str, int] = defaultdict(int)
    for info in modules.values():
        layer_counts[info["layer"]] += 1
        role_counts[info["role"]] += 1

    structural_errors: list[str] = []
    if malformed_imports:
        structural_errors.append(f"Malformed import statements detected: {len(malformed_imports)}")
    if cycles_detected:
        structural_errors.append("Import cycle detected in UPProtocol module graph")
    if layer_counts["Profile"] == 0:
        structural_errors.append("No Profile layer modules found")
    if not profile_to_neutral_edges:
        structural_errors.append("Profile layer does not import any Neutral layer modules")
    if not safety_to_profile_edges:
        structural_errors.append("Safety layer does not build on any Profile layer modules")

    # Optional kernel-elaborated edge parity check
    elab_edge_mismatches: dict[str, list[list[str]]] = {"missing_in_elab": [], "extra_in_elab": []}
    if args.compare_elab_edges:
        parsed_set = {(e["from"], e["to"]) for e in project_edges}
        parsed_ext = {(m, x) for m, info in modules.items() for x in info["external_imports"]}
        elab_set: set[tuple[str, str]] = set()
        elab_ext: set[tuple[str, str]] = set()
        for raw in Path(args.compare_elab_edges).read_text(encoding="utf-8").splitlines():
            raw = raw.strip()
            if not raw:
                continue
            src, dst = raw.split("\t", 1)
            if dst == "UPProtocol" or dst.startswith("UPProtocol."):
                elab_set.add((src, dst))
            elif dst not in IMPLICIT_ELAB_IMPORTS:
                elab_ext.add((src, dst))
        # Every elaborated direct external import is checked against the allowance BEFORE the
        # project-edge filter, and must equal the source-parsed external import set.
        mod_paths = {m: info["path"] for m, info in modules.items()}
        for src, dst in sorted(elab_ext):
            if src not in mod_paths or not external_import_allowed(mod_paths[src], dst):
                structural_errors.append(f"Elaborated external import not allowed: {src} -> {dst}")
        if elab_ext != parsed_ext:
            structural_errors.append(
                f"Elaborated external imports differ from source: "
                f"elab={sorted(elab_ext)} source={sorted(parsed_ext)}"
            )
        missing_in_elab = sorted(parsed_set - elab_set)
        extra_in_elab = sorted(elab_set - parsed_set)
        elab_edge_mismatches = {
            "missing_in_elab": [list(p) for p in missing_in_elab],
            "extra_in_elab": [list(p) for p in extra_in_elab],
        }
        if missing_in_elab or extra_in_elab:
            structural_errors.append(
                f"Elaborated import graph mismatch: missing={len(missing_in_elab)} "
                f"extra={len(extra_in_elab)}"
            )

    # Optional Stage 5 SID validation against pinned up-spec tree
    sid_stale: list[dict] = []
    sid_missing: list[dict] = []
    sid_checked = 0
    if args.spec_tree:
        sid_stale, sid_missing, sid_checked = validate_sids(Path(args.spec_tree))
        if sid_stale or sid_missing:
            structural_errors.append(
                f"SID validation failed against {args.spec_tree}: "
                f"stale={len(sid_stale)} missing={len(sid_missing)}"
            )

    # Neutral modules may not cite any SID declared under `safety/` in the pinned tree.
    tree_oid = None
    if args.spec_tree:
        _, _, sid_paths = index_spec_tree(Path(args.spec_tree))
        for mod, info in sorted(modules.items()):
            if info["layer"] not in CITATION_SCAN_LAYERS:
                continue
            text = Path(info["path"]).read_text(encoding="utf-8")
            for lineno, raw in enumerate(text.splitlines(), 1):
                for sid in SID_RE.findall(raw):
                    defs = sid_paths.get(sid, set())
                    if defs and all(p.startswith("safety/") for p in defs):
                        citation_violations.append(
                            {"module": mod, "layer": info["layer"], "role": info["role"],
                             "path": info["path"], "line": lineno, "match": sid,
                             "defined_in": sorted(defs), "text": raw.strip()}
                        )
        tree_oid = git_tree_oid(Path(args.spec_tree))
        if tree_oid != EXPECTED_TREE_OID:
            structural_errors.append(
                f"Pinned up-spec tree OID {tree_oid} != expected {EXPECTED_TREE_OID}"
            )

    pin_targets = lean_files + ["README.md"] + sorted(glob.glob("docs/*.md"))
    tree_pin_violations = tree_pin_findings(pin_targets)
    if tree_pin_violations:
        structural_errors.append(f"Stale tree pins: {len(tree_pin_violations)}")
    if spec_role_violations:
        structural_errors.append(f"Spec source-role violations: {len(spec_role_violations)}")

    status = (
        "PASS"
        if not import_violations and not citation_violations and not structural_errors
        else "FAIL"
    )

    report = {
        "schema": "up-spec-lean4.layering-import-graph.v2",
        "status": status,
        "module_count": len(modules),
        "edge_count": len(project_edges),
        "is_dag": not cycles_detected,
        "layer_counts": dict(sorted(layer_counts.items())),
        "role_counts": dict(sorted(role_counts.items())),
        "import_violations_count": len(import_violations),
        "role_violations_count": len(role_violations),
        "citation_violations_count": len(citation_violations),
        "spec_role_violations": spec_role_violations,
        "tree_pin_violations": tree_pin_violations,
        "spec_tree_oid": tree_oid,
        "malformed_imports": malformed_imports,
        "structural_errors": structural_errors,
        "import_violations": import_violations,
        "role_violations": role_violations,
        "citation_violations": citation_violations,
        "elab_edge_mismatches": elab_edge_mismatches,
        "sid_validation": {
            "enabled": bool(args.spec_tree),
            "checked": sid_checked,
            "stale_count": len(sid_stale),
            "missing_count": len(sid_missing),
            "stale": sid_stale,
            "missing": sid_missing,
        },
        "profile_to_neutral_edge_count": len(profile_to_neutral_edges),
        "safety_to_profile_edges": safety_to_profile_edges,
        "topological_order": topo_order,
        "modules": {k: modules[k] for k in sorted(modules)},
        "edges": project_edges,
    }

    if args.emit_json:
        out_path = Path(args.emit_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    sid_msg = (
        f" SID_CHECKED={sid_checked} SID_STALE={len(sid_stale)} SID_MISSING={len(sid_missing)}"
        if args.spec_tree
        else ""
    )
    print(
        f"LAYERING_CHECK={status} MODULES={len(modules)} EDGES={len(project_edges)} "
        f"DAG={not cycles_detected} IMPORT_VIOLATIONS={len(import_violations)} "
        f"ROLE_VIOLATIONS={len(role_violations)} "
        f"CITATION_VIOLATIONS={len(citation_violations)} "
        f"SAFETY_TO_PROFILE_EDGES={len(safety_to_profile_edges)} "
        f"SPEC_ROLE_VIOLATIONS={len(spec_role_violations)} "
        f"TREE_PIN_VIOLATIONS={len(tree_pin_violations)} "
        f"MALFORMED_HEADERS={len(malformed_imports)}{sid_msg}"
        + (f" SPEC_TREE_OID={tree_oid}" if tree_oid else "")
    )
    if import_violations:
        for v in import_violations[:20]:
            print("LAYERING_IMPORT_VIOLATION:", v, file=sys.stderr)
    if citation_violations:
        for v in citation_violations[:20]:
            print("NEUTRAL_CITATION_VIOLATION:", v, file=sys.stderr)
    for v in spec_role_violations[:20]:
        print("SPEC_ROLE_VIOLATION:", v, file=sys.stderr)
    for v in tree_pin_violations[:20]:
        print("TREE_PIN_VIOLATION:", v, file=sys.stderr)
    for v in malformed_imports[:20]:
        print("MALFORMED_HEADER:", v, file=sys.stderr)
    if sid_stale:
        for v in sid_stale[:20]:
            print("STALE_SID:", v, file=sys.stderr)
    if sid_missing:
        for v in sid_missing[:20]:
            print("MISSING_SID:", v, file=sys.stderr)
    if structural_errors:
        for err in structural_errors:
            print("LAYERING_STRUCTURAL_ERROR:", err, file=sys.stderr)

    return 0 if status == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
