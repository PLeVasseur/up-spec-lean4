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
  Proof    -> only the platform arithmetic bridge, importing Spec.Platform.Arch alone

The code checks share the Lean lexer `lex_lean`. It preserves lines and offsets, treats comments
as whitespace, shields quoted names and literal text and exposes interpolated expressions.
Documentary checks read the original text, including citations inside comments and strings.
  - The complete Lean 4 module header (`module`? `prelude`? then `public`/`meta`
    modifiers, `import`, `all`, one module per `import`, any whitespace/comment gaps including
    line breaks). Unconsumed header syntax, an `import` after the header, and lexical errors
    (unterminated comments/strings/raw strings/interpolations, malformed character literals)
    fail closed.
  - Direct external imports may use Std and its submodules anywhere. Only
    UPProtocol/Examples/Safety.lean may also import Lean itself. Elaborated external imports
    must match the source set after excluding the implicit Init import.
  - Spec source role: no standalone proof declarations (`theorem`, `lemma`, `example`), no
    tutorial/diagnostic commands (`#guard`, `#eval`, `#check`, ...), and no tactic blocks
    (`by`) in `UPProtocol/Spec/`, except the enumerated proof-carrying evidence fields in
    `SPEC_EVIDENCE_TACTIC_ALLOWLIST` (unique qualified definitions and evidence sites).
  - Strict DAG (zero import cycles via Kahn's algorithm)
  - No transitive concrete codec dependency from neutral definitions, proofs or umbrellas
  - Zero profile/safety SID, path, or language-profile citations (`safety/*`, `safety-*`, `ssr-*`,
    `seooc-*`, `asil-*`, `strict-*`, `seooc`, `asil`, `up-rust`, `rust`) in Layer 0/1/2 neutral
    files; with `--spec-tree`, also zero neutral citations of any SID declared under `safety/`.
  - Non-empty Profile -> Neutral dependencies and Safety -> Profile dependencies
  - Optional `--compare-elab-edges <file>` exact parity check against Lean kernel module headers
  - Optional `--spec-tree <dir>` exact literal `oft-sid` validation against a pinned `up-spec`
    snapshot (the cited spelling must be declared verbatim; revisions only classify stale vs
    missing), plus a recomputed Git tree OID of that snapshot equal to `EXPECTED_TREE_OID`.
  - Tree pins: every 40-hex OID in Lean sources, README and docs equals `EXPECTED_TREE_OID`
    unless that specific token is labelled as a historical reference or an external commit.
  - `--source-scan` (used by scripts/verify.sh step 1): line width <= 100, zero `noncomputable` in
    Spec, zero forbidden constructs, all on the lexer's code view.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import html.entities
import json
import os
import re
import string
import sys
import tomllib
import unicodedata
from collections import defaultdict, deque
from collections.abc import Iterator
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
    "Proof": {"Spec"},
    "Root": {"Spec", "Thm", "Examples", "Root"},
}

NEUTRAL_LAYERS = {"Basics", "NeutralTransport", "NeutralWires", "NeutralExecution"}
# The shared prelude is imported by every layer, so it is held to the same neutral citation and
# vocabulary purity as the neutral layers.
CITATION_SCAN_LAYERS = NEUTRAL_LAYERS | {"Prelude"}

MOD_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
FORBIDDEN_NEUTRAL_RE = re.compile(
    r"safety/(?:requirements|profiles|elements|assurance|languages)/"
    r"|safety/README\.adoc|\bsafety/[a-z0-9_/-]+\.adoc"
    r"|\b(?:ssr|seooc|asil|strict|safety)-[a-z0-9-]+"
    r"|\b(?:seooc|asil|up-rust|rust)\b",
    re.IGNORECASE,
)
# Capture candidates first. Do not silently discard a typo or match only the valid prefix
# of a bad revision. A final run of sentence punctuation (`.`, `?`, `!`) in prose is
# punctuation, unlike the same characters inside a candidate (`~2?bad`, `~2.x`).
SID_RE = re.compile(
    r"""(?<!\w)_*((?:req|dsn|def|aou|[a-z]\w*(?=~[\w*-]+~))~"""
    r"""(?:[^\s`"'()[\]{},;:<>.?!|]|[.?!](?![.?!]*(?:\s|[|`"'()\[\]{},;:<>]|$)))*)""",
    re.IGNORECASE,
)
SID_DECL_RE = re.compile(r'\boft-sid="([^"\n]+)"')
# Resolve emphasis only. Keep text (including code) and physical line numbers for
# literal SID validation. Inline code can contain backslashes and soft line breaks.
_MARK = re.compile(r"\\[!-/:-@\[-`{-~]|`+|\*+|_+|\|")
_FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)")
_ITEM = re.compile(r"^\s*(?:[-+*]|\d{1,9}[.)])(?:\s+|$)")
_HEADING = re.compile(r"^ {0,3}(?:#{1,6}(?:\s|$)|(?:=+|-+|([-*_])\s*(?:\1\s*){2,})\s*$)")
_QUOTE = re.compile(r"^(?: {0,3}>[ \t]?)*")


def _code_end(text: str, start: int) -> tuple[int, bool]:
    """End of the backtick run at `start`, and whether it opens a closed code span."""
    run = re.match(r"`+", text[start:])[0]
    close = re.compile(r"(?<!`)" + run + r"(?!`)").search(text, start + len(run))
    return (close.end(), True) if close else (start + len(run), False)


def _marks(text: str, lo: int = 0, hi: int | None = None,
           opaque: tuple[tuple[int, int], ...] = ()) -> Iterator[tuple[int, int]]:
    """Delimiter runs in [lo, hi). Escapes, code spans and `opaque` spans are skipped."""
    hi = len(text) if hi is None else hi
    spans = iter(sorted(opaque))
    span = next(spans, None)
    pos = lo
    while mark := _MARK.search(text, pos, hi):
        while span and span[1] <= mark.start():
            span = next(spans, None)
        if span and span[0] <= mark.start():
            pos = span[1]  # Links and autolinks are inline units of their own.
            continue
        pos = mark.end()
        if text[mark.start()] == "\\":
            continue
        if text[mark.start()] == "`":
            pos = _code_end(text, mark.start())[0]
            continue
        yield mark.span()


def _punct(char: str) -> bool:
    return char in string.punctuation or unicodedata.category(char)[0] in "PS"


# Inline links: the markdown-it 3.0.0 "commonmark" rules (link, image, autolink, html_inline,
# escape, backticks) that decide which spans are opaque to the paragraph's emphasis.
_AUTO_URL = re.compile(r"<([A-Za-z][A-Za-z0-9+.\-]{1,31}:[^<>\x00-\x20]*)\n?>")
_AUTO_MAIL = re.compile(  # Both forms: Python's `$` in markdown-it admits one final newline.
    r"<[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
    r"(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*\n?>")
_ATTRIBUTE = (r"(?:\s+[a-zA-Z_:][a-zA-Z0-9:._-]*"
              r"(?:\s*=\s*(?:[^\"'=<>`\x00-\x20]+|'[^']*'|\"[^\"]*\"))?)")
_HTML_TAG = re.compile(
    r"<[A-Za-z][A-Za-z0-9\-]*" + _ATTRIBUTE + r"*\s*/?>|</[A-Za-z][A-Za-z0-9\-]*\s*>"
    r"|<!---->|<!--(?:-?[^>-])(?:-?[^-])*-->|<[?][\s\S]*?[?]>|<![A-Z]+\s+[^>]*>"
    r"|<!\[CDATA\[[\s\S]*?\]\]>")
_UNESCAPE = re.compile(r"\\([!-/:-@\[-`{-~])|&([a-z#][a-z0-9]{1,31});", re.IGNORECASE)
_BAD_PROTOCOL = re.compile(r"(?:vbscript|javascript|file|data):", re.IGNORECASE)
_GOOD_DATA = re.compile(r"data:image/(?:gif|png|jpeg|webp);", re.IGNORECASE)
_MAX_NESTING = 20
_ESCAPABLE = frozenset(string.punctuation)
_REF_DEF = re.compile(
    r" {0,3}\[((?:[^\[\]\\]|\\.){1,999})\]:[ \t]*(?:<[^<>\n]*>|[^\s<]\S*)"
    r"(?:[ \t]+(?:\"(?:[^\"\\]|\\.)*\"|'(?:[^'\\]|\\.)*'|\((?:[^()\\]|\\.)*\)))?[ \t]*")


def _ref_key(label: str) -> str:
    return re.sub(r"\s+", " ", label.strip()).lower().upper()


def _safe_url(raw: str) -> bool:
    """markdown-it validateLink: script, file and non-image data URLs are not destinations."""
    url = _UNESCAPE.sub(lambda m: m[1] or html.unescape(m[0]), raw)
    return not _BAD_PROTOCOL.match(url) or bool(_GOOD_DATA.match(url))


class _Inline:
    """Link structure of one inline context (a paragraph or a table row).

    Spans are found left to right, like markdown-it's tokenizer: an escape, code span,
    autolink, raw HTML tag, image or link that starts first wins. A link label ends at the
    first `]` that is not inside one of those tokens. A link label may contain images, and an
    image may contain links, but a link label that directly contains a link is not a link.
    """

    def __init__(self, text: str, table: bool, refs: frozenset[str]) -> None:
        self.text, self.table, self.refs = text, table, refs
        self.cache: dict[int, int] = {}  # markdown-it caches skipToken by position only.

    def _blank(self, at: int, hi: int) -> int:
        while at < hi and self.text[at] in " \t\n":
            at += 1
        return at

    def _angle(self, i: int, hi: int) -> int | None:
        """End of an autolink or raw HTML tag at `<`."""
        url = _AUTO_URL.match(self.text, i, hi)
        if url and _safe_url(url[1]):
            return url.end()
        mail = None if url else _AUTO_MAIL.match(self.text, i, hi)
        if mail:
            return mail.end()
        if i + 2 < hi and (self.text[i + 1] in "!?/" or self.text[i + 1].isascii()
                           and self.text[i + 1].isalpha()):
            tag = _HTML_TAG.match(self.text, i, hi)
            if tag:
                return tag.end()
        return None

    def skip(self, i: int, hi: int, level: int) -> int:
        """markdown-it skipToken: the end of the single token that starts at `i`."""
        if i not in self.cache:
            self.cache[i] = hi if level >= _MAX_NESTING else self._token_end(i, hi, level + 1)
        return self.cache[i]

    def _token_end(self, i: int, hi: int, level: int) -> int:
        text = self.text
        char = text[i]
        if char == "\\":
            return i + 2 if i + 1 < hi else i + 1
        if char == "`":
            return min(_code_end(text, i)[0], hi)
        if char == "<":
            return self._angle(i, hi) or i + 1
        if char == "!" and i + 1 < hi and text[i + 1] == "[":
            image = self.link_at(i + 1, hi, True, level)
            return image[3] if image else i + 1
        if char == "[":
            link = self.link_at(i, hi, False, level)
            return link[3] if link else i + 1
        return i + 1

    def label_end(self, ob: int, hi: int, nested: bool, level: int) -> int | None:
        """markdown-it parseLinkLabel: the `]` closing the label opened at `ob`."""
        depth = 1
        i = ob + 1
        while i < hi:
            char = self.text[i]
            if char == "]":
                depth -= 1
                if not depth:
                    return i
            if self.table and char == "|":
                return None  # Table cells are separate inline contexts.
            after = self.skip(i, hi, level)
            if char == "[":
                if after == i + 1:
                    depth += 1
                elif not nested:
                    return None  # A link label may not contain a link.
            i = after
        return None

    def _destination(self, i: int, hi: int) -> tuple[int, str] | None:
        text = self.text
        if text[i] == "<":
            at = i + 1
            while at < hi:
                char = text[at]
                if char in "\n<" or self.table and char == "|":
                    return None
                if char == ">":
                    return at + 1, text[i + 1:at]
                at += 2 if char == "\\" and at + 1 < hi else 1
            return None
        depth = 0
        at = i
        while at < hi:
            char = text[at]
            if char == " " or ord(char) < 0x20 or char == "\x7f":
                break
            if char == "\\" and at + 1 < hi:
                if text[at + 1] == " ":
                    break
                at += 2
                continue
            if self.table and char == "|":
                return None
            if char == "(":
                depth += 1
                if depth > 32:
                    return None
            elif char == ")":
                if not depth:
                    break
                depth -= 1
            at += 1
        if at == i or depth:
            return None
        return at, text[i:at]

    def _title(self, i: int, hi: int) -> int | None:
        text = self.text
        if i >= hi or text[i] not in "\"'(":
            return None
        close = ")" if text[i] == "(" else text[i]
        at = i + 1
        while at < hi:
            char = text[at]
            if char == close:
                return at + 1
            if close == ")" and char == "(" or self.table and char == "|":
                return None
            at += 2 if char == "\\" and at + 1 < hi else 1
        return None

    def _tail(self, i: int, hi: int) -> tuple[int | None, int | None]:
        """Inline `(destination "title")` after `(` at i - 1: (end, None) or (None, resume)."""
        at = self._blank(i, hi)
        if at >= hi:
            return None, None  # Nothing after `(`: neither an inline nor a reference link.
        dest = self._destination(at, hi)
        if dest:
            if _safe_url(dest[1]):
                at = dest[0]
            start = at
            at = self._blank(at, hi)
            title = self._title(at, hi)
            if at < hi and start != at and title is not None:
                at = self._blank(title, hi)
        if at < hi and self.text[at] == ")":
            return at + 1, None
        return None, at + 1

    def link_at(self, ob: int, hi: int, image: bool, level: int) -> tuple[int, ...] | None:
        """(start, label start, label end, end, image) of a link, or of an image at `![`."""
        text = self.text
        cb = self.label_end(ob, hi, image, level)
        if cb is None:
            return None
        at = cb + 1
        if at < hi and text[at] == "(":
            end, at = self._tail(at + 1, hi)
            if end is not None:
                return ob, ob + 1, cb, end, image
            if at is None or image:
                return None  # Images do not fall back to references.
        if not self.refs:
            return None
        label = ""
        if at < hi and text[at] == "[":
            close = self.label_end(at, hi, True, level)
            if close is None:
                at = cb + 1
            else:
                label, at = text[at + 1:close], close + 1
        else:
            at = cb + 1
        if _ref_key(label or text[ob + 1:cb]) not in self.refs:
            return None
        return ob, ob + 1, cb, at, image

    def spans(self, lo: int, hi: int, level: int) -> list[tuple[int, ...]]:
        """Outermost links, images, autolinks and raw HTML in [lo, hi), left to right.

        Autolinks and HTML tags have no label (-1)."""
        text = self.text
        out: list[tuple[int, ...]] = []
        i = lo
        while i < hi:
            char = text[i]
            if char == "\\":
                i += 2
            elif char == "`":
                i = _code_end(text, i)[0]
            elif char == "<" and (end := self._angle(i, hi)):
                out.append((i, -1, -1, end, False))
                i = end
            elif char == "!" and i + 1 < hi and text[i + 1] == "[" and (
                    image := self.link_at(i + 1, hi, True, level)):
                out.append(image)
                i = image[3]
            elif char == "[" and (link := self.link_at(i, hi, False, level)):
                out.append(link)
                i = link[3]
            else:
                i += 1
        return out


_ENTITY = re.compile(r"&(?:#(x[0-9a-f]{1,6}|[0-9]{1,7})|([a-z][a-z0-9]{1,31}));", re.IGNORECASE)


def _entity(match: re.Match[str]) -> str | None:
    """markdown-it entity rule: the character(s) an entity reference stands for."""
    if match[2] is not None:
        return html.entities.html5.get(match[2] + ";")
    code = int(match[1][1:], 16) if match[1][0] in "xX" else int(match[1])
    bad = (0xD800 <= code <= 0xDFFF or 0xFDD0 <= code <= 0xFDEF or code & 0xFFFE == 0xFFFE
           or code <= 0x08 or code == 0x0B or 0x0E <= code <= 0x1F or 0x7F <= code <= 0x9F
           or code > 0x10FFFF)
    return "\ufffd" if bad else chr(code)


def _literal_range(inline: _Inline, chars: list[str], lo: int, hi: int,
                   spans: list[tuple[int, ...]]) -> None:
    """Show escapes and entity references as rendered text, outside code and opaque spans.

    `\\*` reads as `*` and `&amp;` as `&`, so a citation is checked as it is displayed.
    Each replacement stays in the first character's place; line breaks are kept.
    """
    text = inline.text
    ends = {span[0]: span[3] for span in spans}
    i = lo
    while i < hi:
        char = text[i]
        if i in ends:
            i = ends[i]
        elif char == "`":
            i = _code_end(text, i)[0]
        elif char == "\\":
            if i + 1 < hi and (text[i + 1] in _ESCAPABLE or text[i + 1] == "\n"):
                chars[i] = ""  # An escaped character or a hard line break.
            i += 2
        elif char == "&" and (match := _ENTITY.match(text, i, hi)) and (
                shown := _entity(match)) is not None:
            chars[i:match.end()] = [shown.replace("\n", " ").replace("\r", " ")] + [""] * (
                match.end() - i - 1)
            i = match.end()
        else:
            i += 1


def _resolve_range(inline: _Inline, chars: list[str], lo: int, hi: int, table: bool,
                   floor: int = 0, level: int = 0) -> None:
    """CommonMark §6.2 in [lo, hi). Consume the nearest compatible opener, two or one at a time.

    Links take precedence (§6.3-6.5): emphasis inside a link label or image description
    resolves only within it, and nothing in a destination, title, autolink or HTML tag is a
    delimiter. Label text is kept. As in markdown-it, a link label sees the real character
    before it, while an image description is parsed on its own (`floor`).
    """
    text = inline.text
    links = inline.spans(lo, hi, level)
    _literal_range(inline, chars, lo, hi, links)
    for _, start, end, _, image in links:
        if start >= 0 and image:  # markdown-it parses an image description on its own.
            _resolve_range(_Inline(text, False, inline.refs), chars, start, end, False, start)
        elif start >= 0:
            _resolve_range(inline, chars, start, end, False, floor, level + 1)
    # marker, start, original length, remaining length, can also close
    stack: list[tuple[str, int, int, int, bool]] = []
    for start, end in _marks(text, lo, hi, tuple((a, b) for a, _, _, b, _ in links)):
        mark = text[start]
        if mark == "|":
            if table:
                stack.clear()  # Each cell has its own inline context.
            continue
        before = text[start - 1] if start > floor else " "
        after = text[end] if end < hi else " "
        left = not after.isspace() and (
            not _punct(after) or before.isspace() or _punct(before))
        right = not before.isspace() and (
            not _punct(before) or after.isspace() or _punct(after))
        opens = left and (mark == "*" or not right or _punct(before))
        closes = right and (mark == "*" or not left or _punct(after))
        length = end - start
        cursor = start
        while closes and cursor < end:
            for i in range(len(stack) - 1, -1, -1):
                ch, at, original, remaining, both = stack[i]
                if ch != mark:
                    continue
                # Rule of three uses the original run lengths, even after a partial match.
                if (opens or both) and (original + length) % 3 == 0 and length % 3:
                    continue
                take = 2 if min(remaining, end - cursor) >= 2 else 1
                chars[at + remaining - take:at + remaining] = [""] * take
                chars[cursor:cursor + take] = [""] * take
                cursor += take
                del stack[i:]  # Nested delimiters may not cross the completed pair.
                if remaining > take:
                    stack.append((ch, at, original, remaining - take, both))
                break
            else:
                break
        if opens and cursor < end:
            stack.append((mark, cursor, length, end - cursor, closes))


def _resolve_emphasis(text: str, table: bool = False,
                      refs: frozenset[str] = frozenset()) -> str:
    """Remove matched emphasis delimiters; every other character keeps its place."""
    chars = list(text)
    _resolve_range(_Inline(text, table, refs), chars, 0, len(text), table)
    return "".join(chars)


def _reference_labels(lines: list[str]) -> frozenset[str]:
    """Labels of link reference definitions outside fenced code (§4.7)."""
    labels: set[str] = set()
    fence = ""
    previous = ""
    for raw in lines:
        line = raw[len(_QUOTE.match(raw)[0]):]
        marker = _FENCE.match(line)
        if fence:
            if re.fullmatch(r" {0,3}" + fence[0] + "{" + str(len(fence)) + r",}\s*", line):
                fence = ""
        elif marker and (marker[1][0] != "`" or "`" not in marker[2]):
            fence = marker[1]
        elif (definition := _REF_DEF.fullmatch(line)) and (
                not previous.strip() or _REF_DEF.fullmatch(previous)):
            labels.add(_ref_key(definition[1]))
        previous = "" if fence else line
    return frozenset(labels)


def _citation_lines(lines: list[str]) -> Iterator[tuple[int, str]]:
    """Resolve a paragraph before yielding its lines. Code blocks remain literal."""
    refs = _reference_labels(lines)
    paragraph: list[str] = []
    table = False
    depth = 0
    fence = ""
    start = 1
    listed = False  # The open paragraph belongs to a list item.

    def flush() -> Iterator[tuple[int, str]]:
        if paragraph and any("~" in line for line in paragraph):
            resolved = _resolve_emphasis("\n".join(paragraph), refs=refs)
            yield from enumerate(resolved.split("\n"), start)
        paragraph.clear()

    for number, raw in enumerate(lines, 1):
        quote = "" if fence and not depth else _QUOTE.match(raw)[0]
        line = raw[len(quote):]
        if depth != quote.count(">"):
            yield from flush()
            depth = quote.count(">")
            fence = ""
        if fence:
            yield number, line
            if re.fullmatch(r" {0,3}" + fence[0] + "{" + str(len(fence)) + r",}\s*", line):
                fence = ""
            continue
        item = _ITEM.match(line)
        if item and (_HEADING.match(line) or paragraph and not listed and (
                not line[item.end():].strip() or int(re.match(r"\s*(\d*)", line)[1] or 1) != 1)):
            item = None  # A thematic break, or an item that cannot interrupt a paragraph (§5.2).
        content = line[item.end():] if item else line
        marker = _FENCE.match(content)
        if marker and (marker[1][0] != "`" or "`" not in marker[2]):
            yield from flush()
            fence = marker[1]
            yield number, content
            continue
        if not content.strip():
            table = False
            yield from flush()
            continue
        # Bound standalone pipe rows and tables with optional outer pipes.
        pipes = "|" in content and any(content[i] == "|" for i, _ in _marks(content))
        divider = r"\s*\|?\s*:?-+:?\s*(?:\|\s*:?-+:?\s*)+\|?\s*"
        table = pipes and (table or content.strip().startswith("|") or
                           content.rstrip().endswith("|") or
                           number < len(lines) and re.fullmatch(divider, lines[number]))
        if table:
            yield from flush()
            yield number, _resolve_emphasis(content, table=True, refs=refs)
            continue
        if not paragraph and not item and _REF_DEF.fullmatch(content):
            yield number, content  # A definition is not inline text; nothing pairs with it.
            continue
        isolated = _HEADING.match(content)
        if item or isolated:
            yield from flush()
        if not paragraph:
            start, listed = number, bool(item)
        paragraph.append(content)
        if isolated:
            yield from flush()
    yield from flush()


def document_sids(text: str, *, lean: bool = False) -> Iterator[tuple[int, str, str]]:
    """One set of paragraph boundaries for exact validation and safety provenance."""
    lines = text.splitlines()
    prose = [re.sub(r"^\s*-- ?", "", row) for row in lines] if lean else lines
    for number, line in _citation_lines(prose):
        for sid in SID_RE.findall(line):
            yield number, lines[number - 1], sid


def sid_candidates(text: str) -> Iterator[str]:
    for _, _, sid in document_sids(text):
        yield sid



EXPECTED_TREE_OID = "44d43ce34f28020c1a7d0ea400c6d661fe86c2ba"
TREE_PIN_RE = re.compile(r"\b[0-9a-f]{40}\b", re.IGNORECASE)
# Only the label immediately to the left of this OID counts. The W3C citation uses
# "Editor's Draft of ... , §3.2, commit ...". Never exempt the rest of a line.
REFERENCE_LABEL_RE = re.compile(
    r"\b(?:historical(?:\s+(?:tree_oid|tree|commit))?|(?:external|W3C)\s+commit"
    r"|Editor's Draft of [\w ]+, §[\d.]+, commit)\b\s*[:=]?\s*[`\"']?$",
    re.IGNORECASE,
)

# Direct imports not rooted at `UPProtocol`: the toolchain's computable standard library (`Std`)
# is permitted anywhere; the `Lean` metaprogramming root is permitted ONLY as the single
# `import Lean` of the Safety example (its kernel-audit `#eval`); every other root is refused.
EXTERNAL_IMPORT_ALLOWLIST = {("UPProtocol/Examples/Safety.lean", "Lean")}
PERMITTED_EXTERNAL_ROOTS = {"Std"}
EXTERNAL_POLICY = (
    "Std and its submodules are allowed everywhere. "
    "Only Examples/Safety.lean may also import Lean itself."
)


def external_import_allowed(path: str, target: str) -> bool:
    """Whether a direct non-`UPProtocol` import is permitted in source file `path`."""
    if target.split(".", 1)[0] in PERMITTED_EXTERNAL_ROOTS:
        return True
    return (path, target) in EXTERNAL_IMPORT_ALLOWLIST


# Implicitly added by Lean to every non-`prelude` module's elaborated header.
IMPLICIT_ELAB_IMPORTS = {"Init"}

# Evaluation executes during elaboration. Only the terminal dependency audit in
# the Safety example is approved. Pin the command, including its local open and
# raw string contents, independently of any other edits to the example.
EVAL_AUDIT_PATH = "UPProtocol/Examples/Safety.lean"
EVAL_AUDIT_SHA256 = "d2facce01c47d2bf4061a74c806ee5c6c4f04676bc06292544c1362a8d180489"
FORBIDDEN_CODE_RE = re.compile(
    # Lean accepts a term immediately after either command, even a digit or identifier.
    r"#(?:eval|reduce)|"
    # Keep the Startup action constructor `| initialize` and its dotted uses.
    r"(?<![\w.])(?:builtin_)?initialize(?![\w'!?])|"
    # Match attributes on the whole masked file, including comments and line breaks
    # between tokens and initializers later in a list of attributes.
    r"(?:@|(?<![\w.])attribute)\s*\[(?:[^\[\]]|\[[^\[\]]*\])*?"
    r"(?<![\w.])(?:builtin_)?init(?![\w'!?])|"
    r"(?<![\w.])(sorry|admit|native_decide|unsafe|implemented_by|extern|skipKernelTC|"
    r"addDecl|addAndCompile|modifyEnv|csimp|partial|axiom|run_cmd|run_meta|"
    r"run_elab|elab|macro|elab_rules|macro_rules|syntax|maxHeartbeats)(?![\w'!?])"
    r"|debug\.skipKernelTC"
    r"|(?<![\w.])opaque(?![\w'!?])"
)
NONCOMPUTABLE_RE = re.compile(r"(?<![\w'.!?])noncomputable(?![\w'!?])")
SPEC_ROLE_RE = re.compile(
    r"(?<![\w'.!?#])(theorem|lemma|example|by)(?![\w'!?])|(?<![\w'.!?])(#[A-Za-z_][\w]*)"
)
# The allowed sites are whole success expressions through the end of their definitions.
# Match on the comment-free code view, preserving the actual offsets for Lean.
_ICE = "UPProtocol/Spec/Profile/Transport/Iceoryx2.lean"
_SENDER = "UPProtocol/Spec/Profile/Wires/Sender.lean"
_ICE_NS = "UPProtocol.Profile.Transport.Iceoryx2"
SPEC_EVIDENCE_TACTIC_ALLOWLIST = {
    (_ICE, f"{_ICE_NS}.grantTransmit"):
        "else .ok { pool := next grantKey := k grantAttrs := { attrs with payload := none } "
        "limits := pr headerBase := headerBase base := base regionLen := regionLen metaLen := "
        "metaLen payloadOffset := payloadOffset requested := requested initialPayloadLen := "
        "w.extent currentPayloadLen := w.extent alignment := a headerBytes := Iceoryx2.header "
        "pr.order hdrLayout region := List.replicate regionLen 0 phase := .granted codecVerified "
        ":= fun hc => by cases hc } | _ => .error .failedPrecondition",
    (_ICE, f"{_ICE_NS}.writeTransmit"):
        "match edited with | none => none | some p4 => some { st with pool := st.pool.install p4 "
        "{ st.claim with initialized := true, tokenSpan } metadata := some decoded tokenSpan := "
        "tokenSpan recorded := decoded.present.bind fun b => if b then some payloadBytes.length "
        "else none headerBytes := hdrBytes elementInitialized := true complementInitialized := "
        "true region := fullRegion frame := some f phase := .initialized codecVerified := fun _ "
        "=> by refine ⟨decoded, rfl, ?_⟩ have hTake : fullRegion.take st.metaLen = metaBytes := "
        "by dsimp only [fullRegion] rw [List.append_assoc, List.append_assoc, List.take_left' "
        "hML] rw [hTake] exact hDec } else none else none",
    (_ICE, f"{_ICE_NS}.publishTransmit"):
        "let (code, p') := ZeroCopy.submit h st.pool.toPool st.grantKey h.route.number event let "
        "exposed := p'.port.tickets.any (·.key == st.grantKey) let nextPhase := if code == .ok "
        "then .published else .submitFailed code exposed have hNotInit : nextPhase ≠ "
        "TransmitPhase.initialized := by dsimp only [nextPhase] split <;> intro hc <;> cases hc "
        ".ok { code := code exposed := exposed frame := f state := { st with pool := "
        "st.pool.retain p' phase := nextPhase codecVerified := fun hc => absurd hc hNotInit } } "
        "| _, _ => .error .frameInvalid",
    (_ICE, f"{_ICE_NS}.returnUnsent"):
        "match wipeUnsent st with | none => none | some clean => match ZeroCopy.giveBack ph.core "
        "clean.pool.toPool clean.grantKey with | none => none | some q => some { clean with pool "
        ":= clean.pool.retain q phase := .returnedWiped codecVerified := fun hc => by cases hc }",
    (_SENDER, "UPProtocol.Profile.Wires.Sender.openBoundSender"):
        "match start, entropy with | some st, some en => match newSender expected st en with | "
        ".error e => .error (.widthError e) | .ok snd => if hEq : snd.dataID.toNat = expected "
        "then .ok ⟨role, expected, snd, hEq, hDer, by simpa using hKey, by simpa using hCoh, "
        "hResp⟩ else .error (.widthError .dataID) | _, _ => .error (.readingUnavailable "
        "role.role role.key)",
}

# A change to a guard, pattern or let initializer can make the entire success
# result unreachable without changing a single field. Bind those computations too.
# These are source constraints only. The verifier independently checks the actual
# branch edges, constructor identities and proof types in the elaborated term.
_BRANCH_PATHS = {
    "grantTransmit": (
        "Except UCode (TransmitState ph decode)",
        "let h := ph.core "
        "let pr := profileLimits r "
        "if !ZeroCopy.routeKnown h p.toPool then .error .notFound "
        "else if !ph.direction.hasSender then .error .failedPrecondition "
        "else if (checkLimitsForHandle pr h).isSome then .error .invalidArgument "
        "else if !mapped pr headerBase base (pr.metadata + pr.payload + pr.alignment - 1) then "
        ".error .invalidArgument "
        "else if metaLen == 0 || metaLen > pr.metadata || requested > pr.payload || "
        "(h.route.fixed && (attrs.encoding.isNone || attrs.payload == some []) && requested != "
        "0) then .error .invalidArgument else "
        "let a := pr.alignment "
        "let gap := (a - (base + metaLen) % a) % a "
        "let payloadOffset := metaLen + gap "
        "let regionLen := pr.metadata + pr.payload + a - 1 "
        "if payloadOffset ≥ 2^64 || requested ≥ 2^64 || payloadOffset + pr.payload > regionLen "
        "then .error .invalidArgument else "
        "let hdrLayout : Layout := ⟨UInt64.ofNat metaLen, UInt64.ofNat payloadOffset, "
        "UInt64.ofNat requested, UInt64.ofNat a⟩ "
        "if (checkLayout pr base regionLen hdrLayout).isSome then .error .invalidArgument "
        "else if p.bound == (h.route, h.capability) && !ZeroCopy.consistent h p.toPool then "
        ".error .failedPrecondition "
        "else if !p.covered then .error .failedPrecondition else "
        "match ZeroCopy.grant h p.toPool requested attrs with "
        "| .error e => .error e "
        "| .ok (k, p') => "
        "match ZeroCopy.lookup h p' k with "
        "| some (.writer w) => "
        "let a₀ : Tenure := ⟨k, pr, headerBase, base, regionLen, metaLen, payloadOffset, "
        "requested, w.extent, false, none⟩ "
        "let next := p.install p' a₀ "
        "if !next.separated || !next.covered then .error .failedPrecondition"
    ),
    "writeTransmit": (
        "Option (TransmitState ph decode)",
        "let h := ph.core "
        "if !ph.direction.hasSender then none "
        "else if st.phase != .granted then none "
        "else if !(st.grantKey.route == h.route.number && st.pool.bound == (h.route, "
        "h.capability)) then none "
        "else if hML : metaBytes.length = st.metaLen then "
        "if decoded.attributes != st.grantAttrs then none "
        "else if !tokenBytesValid decoded metaBytes tokenSpan then none "
        "else if hDec : decode metaBytes = some decoded then "
        "if !(Metadata.checkDecodedFor .sendOnly h.route decoded payloadBytes.length "
        "ph.senderMin).isOk then none else "
        "let materialized : Message := { decoded.attributes with payload := "
        "if decoded.present == some true then some payloadBytes else none } "
        "if !ph.acceptsSend materialized then none "
        "else if !payloadPresentOk h.route st.requested st.currentPayloadLen decoded.present "
        "payloadBytes then none "
        "else if !(ZeroCopy.lookup h st.pool.toPool st.grantKey).any (fun "
        "| .writer w => grantMatches st w "
        "| _ => false) then none else "
        "let gapLen := st.payloadOffset - st.metaLen "
        "let tailLen := st.regionLen - (st.payloadOffset + payloadBytes.length) "
        "let hdrLayout : Layout := ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset, "
        "UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩ "
        "let hdrBytes := Iceoryx2.header st.limits.order hdrLayout "
        "let fullRegion := metaBytes ++ List.replicate gapLen 0 ++ payloadBytes ++ "
        "List.replicate tailLen 0 "
        "if fullRegion.length != st.regionLen then none else "
        "let f : Frame := { headerBase := st.headerBase, headerBytes := hdrBytes, base := "
        "st.base, region := fullRegion } "
        "if (Iceoryx2.check st.limits f).isSome then none else "
        "let edited : Option ZeroCopy.Pool := "
        "match decoded.present with "
        "| some true => do "
        "let p1 ← ZeroCopy.edit h st.pool.toPool st.grantKey (.write payloadBytes) "
        "let p2 ← ZeroCopy.edit h p1 st.grantKey .initializeTail "
        "let p3 ← ZeroCopy.edit h p2 st.grantKey (.length (some payloadBytes.length)) "
        "ZeroCopy.edit h p3 st.grantKey (.fill h.capability.complement) "
        "| some false => do "
        "let p1 ← ZeroCopy.edit h st.pool.toPool st.grantKey .initializeTail "
        "let p2 ← ZeroCopy.edit h p1 st.grantKey (.length none) ZeroCopy.edit h p2 st.grantKey "
        "(.fill h.capability.complement) "
        "| none => none"
    ),
    "publishTransmit": (
        "Except SubmitPreflightError (SubmitOutcome ph decode)",
        "let h := ph.core "
        "if !(st.phase == .initialized && st.elementInitialized && st.complementInitialized) "
        "then .error .notInitialized "
        "else if !ph.direction.hasSender then .error .routeMismatch "
        "else if !(st.grantKey.route == h.route.number && st.pool.bound == (h.route, "
        "h.capability)) then .error .routeMismatch else "
        "match st.metadata, st.frame with "
        "| some dec, some f => "
        "if !(f.region == st.region && f.region.length == st.regionLen) then .error "
        ".frameInvalid "
        "else if decode (st.region.take st.metaLen) != some dec then .error .frameInvalid "
        "else if ¬ linked st dec f then .error .frameInvalid else"
    ),
    "returnUnsent": ("Option (TransmitState ph decode)", ""),
    "openBoundSender": (
        "Except SenderSetupError BoundSender",
        "match checkRole role with "
        "| .error e => .error e "
        "| .ok () => "
        "if hResp : role.key.kind = .response then .error (.echoRole role.role role.key) "
        "else if hKey : validRouteKey role.key = false then .error (.invalidRole role.role "
        "role.key .invalidTuple) "
        "else if hCoh : coherent role.key role.sender = false then .error (.invalidRole "
        "role.role role.key .incoherentResource) else "
        "match hDer : deriveID role.key role.sender with "
        "| none => .error (.invalidRole role.role role.key .invalidTuple) "
        "| some expected => "
        "if suppliedID.any (· ≠ expected) then .error (.idMismatch role.role expected "
        "(suppliedID.getD expected)) else"
    ),
}


PLATFORM_RANK = {
    "Arch": "Basics", "Clock": "Safety", "Entropy": "Safety", "Memory": "Profile",
    "Ordering": "Profile", "Dma": "Profile", "Faults": "Profile", "Contract": "Safety",
}
BRIDGE = "UPProtocol.Proof.Platform.AeneasBridge"


CONCRETE_CODECS = {
    "UPProtocol.Spec." + name for name in (
        "Wires.Protobuf", "Wires.Xcdr", "Wires.Native", "Wires.Serialized",
        "Profile.Wires.Native", "Profile.Wires.Serialized",
    )
}


def neutral_root(mod: str) -> bool:
    """Cover neutral domains at the umbrella itself and at every leaf in both roles."""
    if mod == BRIDGE:
        return True
    parts = mod.split(".")
    return (len(parts) >= 3 and parts[1] in {"Spec", "Thm"} and (
        parts[2] in {"Prelude", "Basics", "Transport", "Execution", "Safety", "Platform"}
        or parts[2:] in (["Wires", "Slots"], ["Profile", "Execution", "Clock"])))


def classify_module(mod: str) -> tuple[str, str]:
    if mod == "UPProtocol":
        return "Root", "Root"
    parts = mod.split(".")
    if len(parts) < 3 or parts[0] != "UPProtocol":
        raise ValueError(f"Unclassified UPProtocol module: {mod}")
    if mod == BRIDGE:
        return "Basics", "Proof"
    role = parts[1]
    if role not in ("Spec", "Thm", "Examples"):
        raise ValueError(f"Unknown source role '{role}' in module '{mod}'")
    domain = parts[2]
    if domain == "Platform":
        if (len(parts) != 4 or parts[3] not in PLATFORM_RANK or
                (role == "Examples" and parts[3] != "Contract")):
            raise ValueError(f"Unknown Platform leaf: {mod}")
        return PLATFORM_RANK[parts[3]], role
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


# Lean 4.36 syntax with an immediately following interpolatedStr(term) argument.
# The spelling alone is insufficient. In an Init/Std file, m! can be a local function.
INIT_INTERPOLATIONS = {"s!", "f!", "println!"}
# A prelude header suppresses implicit Init. The Std imports used here bring in
# the string and IO macros, but not the format macro. Keep defining imports distinct.
ISSUE_INTERPOLATIONS = {"m!", "throwError", "reportIssue!", "reportDbgIssue!"}
IMPORTED_INTERPOLATIONS = {
    "Init": INIT_INTERPOLATIONS,
    "Init.Data.ToString.Macro": {"s!"},
    "Init.Data.Format.Macro": {"f!"},
    "Init.System.IO": {"s!", "println!"},
    "Std": {"s!", "println!"},
    "Std.Data.String.ToNat": {"s!", "println!"},
    "Lean.Message": INIT_INTERPOLATIONS | {"m!"},
    "Lean.Exception": INIT_INTERPOLATIONS | {"m!", "throwError"},
    "Lean.Meta.Sym.SymM": INIT_INTERPOLATIONS | ISSUE_INTERPOLATIONS,
    "Lean.Meta.Tactic.Grind.EMatch":
        INIT_INTERPOLATIONS | ISSUE_INTERPOLATIONS | {"reportEMatchIssue!"},
}
INTERPOLATION_PREFIXES = {"dbg_trace"}.union(*IMPORTED_INTERPOLATIONS.values())


class LexResult:
    """Code view plus lexical errors for one Lean source file."""

    def __init__(self, src: str) -> None:
        self.src = src
        self.code: list[str] = list(src)
        self.errors: list[tuple[int, str]] = []
        self.char_spans: list[tuple[int, int]] = []
        self.literal_spans: list[tuple[int, int]] = []
        self.interpolations: list[int] = []
        self.prefixes: set[str] = set()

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
            r.literal_spans.append((seg, j))
            r.blank(seg, j)
            return j + 1
        if interp and c == "{":
            r.literal_spans.append((seg, j))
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
    r.literal_spans.append((j + 1, end))
    r.blank(j + 1, end)
    return end + len(close)


def _scan_code(r: LexResult, i: int, in_interp: bool = False) -> int:
    src, n = r.src, len(r.src)
    brace = 0
    # Consume whole identifier tokens. A digit, closing quote or indexing suffix
    # outside an identifier does not make the next quote an identifier prime.
    ident_start = ident_end = 0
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
            # Keep one non-keyword token, distinct from whitespace, with the original
            # source span. A quoted name must never impersonate an approved bare name.
            r.literal_spans.append((i + 1, j))
            for k in range(i + 1, j):
                if src[k] != "\n":
                    r.code[k] = "_"
            i = j + 1
            continue
        if ch == "r":
            end = _scan_raw_string(r, i)
            if end is not None:
                i = end
                continue
        if ch == '"':
            # Comments have already become whitespace in this view, including nested
            # block comments and line comments between an introducer and its literal.
            k = i
            while k > 0 and r.code[k - 1].isspace():
                k -= 1
            start = ident_start if k == ident_end else k
            prefix = "".join(r.code[start:k])
            qualified = start > 0 and r.code[start - 1] == "."
            interp = not qualified and prefix in r.prefixes
            if interp:
                r.interpolations.append(i)
            i = _scan_string(r, i, interp)
            continue
        if ch.isalpha() or ch == "_":
            ident_start = i
            i += 1
            while i < n and _is_ident_char(src[i]):
                i += 1
            ident_end = i
            continue
        if ch == "'":
            if prev == "]":
                i += 1  # the `xs[i]'h` proof-carrying index form
                continue
            m = CHAR_LIT_RE.match(src, i)
            if not m:
                r.errors.append((r.line_of(i), "malformed character literal or stray quote"))
                i += 1
                continue
            r.literal_spans.append((i, m.end()))
            r.char_spans.append((i, m.end()))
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


def _interpolation_prefixes(src: str) -> set[str]:
    """Resolve syntax through source headers before diagnosing any string bodies.

    Under the external import policy, only Lean brings in message/issue notation.
    Trace project imports too, including the Safety example behind the umbrella.
    The verifier independently replays the compiled parser entries for each Spec file.
    """
    active = {"dbg_trace"}  # Built-in term and do parsers.
    pending = [src]
    seen: set[str] = set()
    while pending:
        # The header precedes any string. This provisional pass only masks comments
        # and literals for parse_header, never emits diagnostics or follows late imports.
        view = LexResult(pending.pop())
        _scan_code(view, 0)
        code = view.code_text()
        if not re.match(r"\s*(?:module\s+)?prelude\b", code):
            active.update(INIT_INTERPOLATIONS)
        imports, _, _ = parse_header(code)
        for name, _ in imports:
            if name in seen:
                continue
            seen.add(name)
            if name == "Lean":
                return INTERPOLATION_PREFIXES
            active.update(IMPORTED_INTERPOLATIONS.get(name, ()))
            if name == "UPProtocol" or name.startswith("UPProtocol."):
                dep = Path(name.replace(".", "/") + ".lean")
                if dep.is_file():
                    pending.append(dep.read_text(encoding="utf-8"))
        if all(p in active or p not in src for p in INTERPOLATION_PREFIXES):
            break
    return active


def lex_lean(src: str) -> LexResult:
    """Lex a whole Lean 4 file into a same-shape code view plus lexical errors."""
    r = LexResult(src)
    if any(p in src for p in INTERPOLATION_PREFIXES):
        r.prefixes = _interpolation_prefixes(src)
    _scan_code(r, 0)
    return r


HEADER_TOKEN_RE = re.compile(r"\S+")
HEADER_MODIFIERS = ("public", "meta")


def parse_header(code: str) -> tuple[list[tuple[str, int]], list[str], int]:
    """Parse the complete Lean 4 module header from a code view.

    Grammar (Lean 4.36): `module`? `prelude`? `public`? `meta`? `import` `all`? ident,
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
            # Lookahead did not consume an import. Leave declaration modifiers
            # (e.g. private def) in the body, including for the late-import check.
            break
        mods = tuple(t[0] for t in toks[k:j])
        if mods not in ((), ("public",), ("meta",), ("public", "meta")):
            errors.append(f"malformed import modifiers at offset {toks[k][1]}")
        j += 1
        if j < len(toks) and toks[j][0] == "all":
            j += 1
        if (j >= len(toks) or not MOD_NAME_RE.fullmatch(toks[j][0])
                or toks[j][0] in {"import", "all", "module", "prelude", *HEADER_MODIFIERS}):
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


# Only the two audited modules can contain evidence tactics. Bound their definition
# spans by command tokens, even for a second declaration on the same line. Sections
# add scope but no name. Quoted identifiers have already been shielded by the lexer.
COMMAND_RE = re.compile(
    r"(?<![\w'.!?])(?:namespace|section|mutual|end|private|protected|def|abbrev|"
    r"structure|class|instance|"
    r"inductive|theorem|lemma|example|variable|open|notation|attribute)(?![\w'!?])"
)


def definition_spans(code: str) -> dict[str, list[tuple[int, int]]]:
    """Find qualified def spans in the audited files, retaining duplicate occurrences."""
    spans: dict[str, list[tuple[int, int]]] = defaultdict(list)
    scopes: list[str] = []
    heads = list(COMMAND_RE.finditer(code))
    for i, head in enumerate(heads):
        kind = head.group()
        stop = heads[i + 1].start() if i + 1 < len(heads) else len(code)
        if kind == "end":
            if scopes:
                scopes.pop()
        elif kind in ("section", "mutual"):
            scopes.append("")
        elif kind in ("def", "namespace"):
            ident = re.match(r"\s+([^\s:({\[]+)", code[head.end():stop])
            name = ident[1] if ident else "<unknown>"
            if kind == "namespace":
                scopes.append(name)
            else:
                qualified = ".".join(part for part in [*scopes, name] if part)
                spans[qualified].append((head.start(), stop))
    return spans


def _expected_result(name: str, prefix: str) -> bool:
    """Check the route to the anchored term, not just a matching field name."""
    short = name.rsplit(".", 1)[-1]
    if short in _BRANCH_PATHS:
        result, path = _BRANCH_PATHS[short]
        text = " ".join(prefix.split())
        _, found, body = text.partition(f" : {result} :=")
        return bool(found) and body.strip() == path

    # v0.9.0: the closed E03 fixtures moved to the Thm layer, so every remaining Spec
    # evidence site is reached through its recorded branch path.
    return False


def evidence_sites(path: str, code: str) -> tuple[dict[int, str], list[dict]]:
    """Bind each allowance to a unique qualified def, then to its specific evidence."""
    allowed: dict[int, str] = {}
    findings: list[dict] = []
    expected = {name: text for (file, name), text in SPEC_EVIDENCE_TACTIC_ALLOWLIST.items()
                if file == path}
    if not expected:
        return allowed, findings
    spans = definition_spans(code)
    for name, fragment in expected.items():
        defs = spans.get(name, [])
        error = {"path": path, "declaration": name, "token": "by"}
        if len(defs) != 1:
            findings.append({**error, "reason": "Expected one evidence definition",
                             "count": len(defs)})
            continue
        start, stop = defs[0]
        pattern = r"\s+".join(re.escape(word) for word in fragment.split())
        anchor = re.compile(r"(?<![\w'.!?])" + pattern + r"\s*\Z")
        matches = [m for m in anchor.finditer(code, start, stop)
                   if _expected_result(name, code[start:m.start()])]
        if len(matches) != 1:
            findings.append({**error, "reason": "Missing or ambiguous evidence site",
                             "line": code.count("\n", 0, start) + 1, "count": len(matches)})
            continue
        site = matches[0]
        for token in SPEC_ROLE_RE.finditer(code, site.start(), site.end()):
            if token.group(1) == "by":
                allowed[token.start()] = name
    return allowed, findings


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


def spec_role_findings(path: str) -> list[dict]:
    """Reject standalone proofs, tutorial commands and unapproved tactics in Spec."""
    lexed = lex_lean(Path(path).read_text(encoding="utf-8"))
    code = lexed.code_text()
    allowed, findings = evidence_sites(path, code)
    for m in SPEC_ROLE_RE.finditer(code):
        tok = m.group(1) or m.group(2)
        if tok == "by" and m.start() in allowed:
            continue
        reason = ("Tactic outside enumerated evidence sites" if tok == "by" else
                  "Spec role forbids standalone proofs and tutorial commands")
        findings.append({"path": path, "line": lexed.line_of(m.start()),
                         "token": tok, "reason": reason})
    return findings


def forbidden_constructs(path: str, src: str, code: str) -> list[tuple[int, str, str]]:
    """Check the lexer's code view and require the unique approved audit at its source site."""
    findings = []
    approved = 0
    # Lean resolves quoted attribute names too. Restore only these two identifiers
    # at spans the lexer marked as quoted names, never inside a comment or literal.
    def attribute_name(match):
        name = src[match.start():match.end()]
        return name if name in ("«init»", "«builtin_init»") else match.group()

    code = re.sub(r"«_+»", attribute_name, code)
    for m in FORBIDDEN_CODE_RE.finditer(code):
        line = code.count("\n", 0, m.start()) + 1
        constructors = {"UPProtocol/Spec/Basics/Startup.lean": "initialize",
                        "UPProtocol/Spec/Transport/SomeIp.lean": "opaque"}
        if m.group() == constructors.get(path) and re.fullmatch(
                r"[ \t]+\|[ \t]*", code[code.rfind("\n", 0, m.start()) + 1:m.start()]):
            continue
        if path == EVAL_AUDIT_PATH and m.group() == "#eval":
            start = m.start() - len("open Lean in\n")
            if (start >= 0 and (start == 0 or code[start - 1] == "\n")
                    and code.startswith("open Lean in\n", start)
                    and hashlib.sha256(src[start:].encode()).hexdigest() == EVAL_AUDIT_SHA256):
                approved += 1
                continue
        findings.append((line, m.group(), code.split("\n")[line - 1].strip()))
    if path == EVAL_AUDIT_PATH and approved != 1:
        findings.append((0, "missing or modified Safety dependency audit", ""))
    return findings


def source_scan(lean_files: list[str]) -> int:
    """verify.sh step 1: width, Spec computability and forbidden constructs on the code view."""
    width_bad, spec_noncomp, forbidden, lex_errors = [], [], [], []
    theorems = guards = 0
    if EVAL_AUDIT_PATH not in lean_files:
        forbidden.append((EVAL_AUDIT_PATH, 0, "missing Safety dependency audit file", ""))
    for path in lean_files:
        # Preserve line endings when hashing the approved audit.
        src = Path(path).read_bytes().decode("utf-8")
        for lineno, raw in enumerate(src.splitlines(), 1):
            if len(raw) > 100:
                width_bad.append((path, lineno, len(raw)))
        lexed = lex_lean(src)
        lex_errors.extend((path, ln, msg) for ln, msg in lexed.errors)
        code = lexed.code_text()
        for token in SPEC_ROLE_RE.finditer(code):
            theorems += token.group() == "theorem"
            guards += token.group() == "#guard"
        for lineno, line in enumerate(code.splitlines(), 1):
            if path.startswith("UPProtocol/Spec/") and NONCOMPUTABLE_RE.search(line):
                spec_noncomp.append((path, lineno, line.strip()))
        forbidden.extend((path, *issue) for issue in forbidden_constructs(path, src, code))
        _, header_errs, _ = parse_header(code)
        lex_errors.extend((path, 0, e) for e in header_errs)
    # Only the reviewed package and library options are build inputs. Parsing
    # resolves escaped keys, nested tables and quoted values before comparison.
    if os.path.lexists("lakefile.lean"):
        forbidden.append(("lakefile.lean", 0, "alternate Lake configuration", ""))
    try:
        with Path("lakefile.toml").open("rb") as stream:
            config = tomllib.load(stream)
        expected = {
            "name": "up-spec-lean4", "version": "0.11.2", "defaultTargets": ["UPProtocol"],
            "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False,
                            "linter": {"unusedVariables": True, "missingDocs": True}},
            "lean_lib": [
                {"name": "UPProtocol", "globs": ["UPProtocol", BRIDGE]},
                {"name": "UPProtocolCI", "leanOptions": {"warningAsError": True}}],
        }
        if json.dumps(config, sort_keys=True, default=str) != json.dumps(expected, sort_keys=True):
            forbidden.append(("lakefile.toml", 0, "unreviewed package or library settings", ""))
    except (OSError, ValueError) as exc:
        forbidden.append(("lakefile.toml", 0, "invalid Lake configuration", str(exc)))
    print(
        f"SOURCE_SCAN_FILES={len(lean_files)} WIDTH_GT_100={len(width_bad)} "
        f"SPEC_NONCOMPUTABLE={len(spec_noncomp)} FORBIDDEN={len(forbidden)} "
        f"LEXICAL_ERRORS={len(lex_errors)} "
        f"SOURCE_THEOREMS={theorems} SOURCE_GUARDS={guards}"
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
    """Check each standalone OID independently, even on mixed reference lines."""
    out: list[dict] = []
    for path in paths:
        for lineno, raw in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
            for match in TREE_PIN_RE.finditer(raw):
                oid = match.group()
                if REFERENCE_LABEL_RE.search(raw[:match.start()]):
                    continue
                if oid.lower() != EXPECTED_TREE_OID:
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
        txt = adoc.read_text(encoding="utf-8")
        for sid in SID_DECL_RE.findall(txt):
            literal.add(sid)
            by_base[sid.rsplit("~", 1)[0]].add(sid)
            paths[sid].add(rel)
    return literal, by_base, paths


def citation_paths(lean_files: list[str]) -> list[str]:
    """Single inventory for both documentary pins and exact SID checks."""
    return sorted(lean_files + ["README.md"] + glob.glob("docs/**/*.md", recursive=True))


def validate_sids(
    targets: list[str], literal: set[str], by_base: dict[str, set[str]]
) -> tuple[list[dict], list[dict], int]:
    """Validate every cited `oft-sid` literally against a pinned `up-spec` tree.

    A citation passes only when its exact spelling is declared. The base-to-literal map is used
    only afterwards, to classify a failure as stale (base declared with another spelling, e.g. a
    different or zero-padded revision) or missing (base not declared at all).
    """
    stale: list[dict] = []
    missing: list[dict] = []
    checked = 0
    for path in targets:
        text = Path(path).read_text(encoding="utf-8")
        for lineno, _, sid in document_sids(text, lean=path.endswith(".lean")):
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
    for path in lean_files:
        mod = path_to_module(path)
        if not MOD_NAME_RE.fullmatch(mod) or mod.replace(".", "/") + ".lean" != path:
            print(f"INVALID_MODULE_PATH {path!r}")
            return 1
    if args.source_scan:
        return source_scan(lean_files)
    spec_role_violations: list[dict] = []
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
        if mod == BRIDGE and imps != ["UPProtocol.Spec.Platform.Arch"]:
            import_violations.append({"from": mod, "reason": "Bridge requires only Arch"})
        for ext in ext_imps:
            if not external_import_allowed(path, ext):
                import_violations.append(
                    {"from": mod, "to": ext, "path": path, "reason": EXTERNAL_POLICY}
                )
        if role == "Spec":
            spec_role_violations.extend(spec_role_findings(path))
        modules[mod] = {
            "path": path,
            "layer": layer,
            "role": role,
            "rank": LAYER_RANK[layer],
            "local_imports": local_imps,
            "external_imports": ext_imps,
        }

    for path in sorted({file for file, _ in SPEC_EVIDENCE_TACTIC_ALLOWLIST} - set(lean_files)):
        spec_role_violations.append({"path": path, "reason": "Missing Spec evidence file"})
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
                        "reason": f"Layer '{src_layer}' cannot import layer '{dst_layer}'",
                    }
                )
            if dst_role not in allowed_roles:
                v = {
                    **edge,
                    "reason": f"Source role '{src_role}' cannot import role '{dst_role}'",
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

    # Dependencies precede importers. Retain one concrete path per reachable codec,
    # including hops through adapters that have no neutrality obligation themselves.
    paths = {}
    neutral_roots = sorted(mod for mod in modules if neutral_root(mod))
    for mod in topo_order:
        found = {mod: [mod]} if mod in CONCRETE_CODECS else {}
        for dep in modules[mod]["local_imports"]:
            for codec, path in paths.get(dep, {}).items():
                found.setdefault(codec, [mod, *path])
        paths[mod] = found
        if neutral_root(mod):
            for codec, path in sorted(found.items()):
                import_violations.append({"from": mod, "to": codec,
                                          "reason": "neutral dependency: " + " -> ".join(path)})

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
                structural_errors.append(
                    f"Elaborated external import not allowed: {src} -> {dst}. {EXTERNAL_POLICY}"
                )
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
    targets = citation_paths(lean_files)
    sid_declared = 0
    tree_oid = None
    if args.spec_tree:
        literal, by_base, sid_paths = index_spec_tree(Path(args.spec_tree))
        sid_declared = len(literal)
        sid_stale, sid_missing, sid_checked = validate_sids(targets, literal, by_base)
        if sid_stale or sid_missing:
            structural_errors.append(
                f"SID validation failed against {args.spec_tree}: "
                f"stale={len(sid_stale)} missing={len(sid_missing)}"
            )

        # Check the same candidate spellings against the very same index for provenance.
        for mod, info in sorted(modules.items()):
            if info["layer"] not in CITATION_SCAN_LAYERS:
                continue
            text = Path(info["path"]).read_text(encoding="utf-8")
            for lineno, raw, sid in document_sids(text, lean=True):
                defs = sid_paths.get(sid, set())
                if any(p.startswith("safety/") for p in defs):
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

    tree_pin_violations = tree_pin_findings(targets)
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
            "declared": sid_declared,
            "checked": sid_checked,
            "stale_count": len(sid_stale),
            "missing_count": len(sid_missing),
            "stale": sid_stale,
            "missing": sid_missing,
        },
        "profile_to_neutral_edge_count": len(profile_to_neutral_edges),
        "safety_to_profile_edges": safety_to_profile_edges,
        "concrete_codecs": sorted(CONCRETE_CODECS),
        "neutral_roots": neutral_roots,
        "topological_order": topo_order,
        "modules": {k: modules[k] for k in sorted(modules)},
        "edges": project_edges,
    }

    if args.emit_json:
        out_path = Path(args.emit_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    sid_msg = (
        f" SID_DECLARED={sid_declared} SID_CHECKED={sid_checked} "
        f"SID_STALE={len(sid_stale)} SID_MISSING={len(sid_missing)}"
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
