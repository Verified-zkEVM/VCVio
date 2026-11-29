#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Extract structured documentation fragments from the VCVio codebase.

Generates markdown tables for:
1. Tactic declarations (from ProgramLogic/)
2. Notation declarations (from VCVio/)
3. Simp lemma catalog (from EvalDist/Monad/)

Usage:
  uv run --no-project --python 3.12 python scripts/extract-doc-fragments.py           # print fragments
  uv run --no-project --python 3.12 python scripts/extract-doc-fragments.py --check    # check if docs are up to date
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

PROGRAM_LOGIC_DIR = REPO_ROOT / "VCVio" / "ProgramLogic"
VCVIO_DIR = REPO_ROOT / "VCVio"
EVALDIST_MONAD_DIR = REPO_ROOT / "VCVio" / "EvalDist" / "Monad"

TACTIC_MACRO_RE = re.compile(r'(?:macro|syntax)\s+"([\w\']+)".*:\s*tactic')

NOTATION_RE = re.compile(
    r'(?:scoped\s+)?notation(?:\s*:\s*\d+)?\s+'
    r'(?:\(name\s*:=\s*(\w+)\)\s*)?'
    r'"([^"]+)"'
)

SIMP_LEMMA_RE = re.compile(
    r'@\[(?:[^\]]*\b(?:simp|grind)\b[^\]]*)\]\s*'
    r'(?:protected\s+)?(?:theorem|lemma|def)\s+(\w+)'
)

BEGIN_AUTO_RE = re.compile(r'<!--\s*BEGIN AUTO:(\w+)\s*-->')
END_AUTO_RE = re.compile(r'<!--\s*END AUTO:(\w+)\s*-->')


def extract_tactics() -> list[tuple[str, str]]:
    """Extract tactic macro names and source files."""
    tactics = []
    for lean_file in sorted(PROGRAM_LOGIC_DIR.rglob("*.lean")):
        text = lean_file.read_text()
        rel_path = lean_file.relative_to(REPO_ROOT)
        for m in TACTIC_MACRO_RE.finditer(text):
            line_num = text[:m.start()].count('\n') + 1
            tactics.append((m.group(1), f"{rel_path}:{line_num}"))
    return tactics


def extract_notations() -> list[tuple[str, str, str]]:
    """Extract notation symbols, names, and source files."""
    notations = []
    for lean_file in sorted(VCVIO_DIR.rglob("*.lean")):
        text = lean_file.read_text()
        rel_path = lean_file.relative_to(REPO_ROOT)
        for m in NOTATION_RE.finditer(text):
            name = m.group(1) or ""
            symbol = m.group(2).strip()
            if len(symbol) < 2:
                continue
            notations.append((symbol, name, str(rel_path)))
    return notations


def extract_simp_lemmas() -> list[tuple[str, str]]:
    """Extract @[simp]/@[grind] lemma names from EvalDist/Monad/."""
    lemmas = []
    for lean_file in sorted(EVALDIST_MONAD_DIR.rglob("*.lean")):
        text = lean_file.read_text()
        rel_path = lean_file.relative_to(REPO_ROOT)
        for m in SIMP_LEMMA_RE.finditer(text):
            lemmas.append((m.group(1), str(rel_path)))
    return lemmas


def format_tactic_table(tactics: list[tuple[str, str]]) -> str:
    lines = ["| Tactic | Defined in |", "|--------|------------|"]
    for name, source in tactics:
        lines.append(f"| `{name}` | `{source}` |")
    return "\n".join(lines)


def format_notation_table(notations: list[tuple[str, str, str]]) -> str:
    lines = ["| Notation | Name | Defined in |",
             "|----------|------|------------|"]
    for symbol, name, source in notations:
        name_col = f"`{name}`" if name else "—"
        lines.append(f"| `{symbol}` | {name_col} | `{source}` |")
    return "\n".join(lines)


def format_simp_catalog(lemmas: list[tuple[str, str]]) -> str:
    lines = ["| Lemma | Defined in |", "|-------|------------|"]
    for name, source in lemmas:
        lines.append(f"| `{name}` | `{source}` |")
    return "\n".join(lines)


def load_writing_checker():
    """Load the writing checker, whose Markdown parser decides which markers are outside code.

    PolyFun keeps the checker. `polyfun.py` explains how VCVio loads it.
    """
    scripts = Path(__file__).resolve().parent
    if str(scripts) not in sys.path:
        sys.path.insert(0, str(scripts))
    from polyfun import ROOT, polyfun_scripts
    return polyfun_scripts.writing_checker(ROOT)


def auto_markers(text: str) -> list[tuple[str, str, int]]:
    """Return `("begin" | "end", name, line index)` for each marker that `check-writing.py`
    recognizes."""
    markers: list[tuple[str, str, int]] = []
    load_writing_checker().markdown_blocks("doc.md", text, markers=markers)
    return markers


def auto_region(text: str, name: str) -> tuple[int, int] | None:
    """Return the offsets just after `<!-- BEGIN AUTO:name -->` and at the start of its
    matching `<!-- END AUTO:name -->`, or None if the text has no such region.

    The markers are the ones that `check-writing.py` recognizes, so a marker inside code, in
    a list item or a block quote, follows the same rules in both scripts. A begin marker
    without a matching end marker is an error.
    """
    markers = auto_markers(text)
    lines = text.split("\n")
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line) + 1)
    begin = next((index for kind, found, index in markers
                  if kind == "begin" and found == name), None)
    if begin is None:
        return None
    end = next((index for kind, found, index in markers
                if kind == "end" and found == name and index > begin), None)
    if end is None:
        raise ValueError(f"<!-- BEGIN AUTO:{name} --> on line {begin + 1} has no matching "
                         f"<!-- END AUTO:{name} -->")
    opening = BEGIN_AUTO_RE.search(lines[begin])
    closing = END_AUTO_RE.search(lines[end])
    assert opening and closing
    return starts[begin] + opening.end(), starts[end] + closing.start()


def splice_auto_sections(filepath: Path, fragments: dict[str, str]) -> str | None:
    """Replace AUTO sections in a file. Returns new content if changed, None otherwise."""
    if not filepath.exists():
        return None

    text = filepath.read_text()
    changed = False
    # A misspelled, repeated or overlapping region would leave text that this script never
    # checks, or that it rewrites in the wrong place.
    seen: set[str] = set()
    open_region: tuple[str, int] | None = None
    for kind, name, index in auto_markers(text):
        if kind == "open":
            # GitHub hides everything after this comment or tag up to its end, wherever that
            # falls, so the markers after it may not mean what they say.
            raise ValueError(f"{filepath}: the HTML {name} that opens on line {index + 1} is "
                             f"still open where its block ends. Close it inside that block.")
        if kind == "end":
            if open_region is None or open_region[0] != name:
                raise ValueError(f"{filepath}: <!-- END AUTO:{name} --> on line {index + 1} "
                                 f"closes no open generated section.")
            open_region = None
            continue
        if name not in fragments:
            raise ValueError(f"{filepath}: <!-- BEGIN AUTO:{name} --> on line {index + 1} names "
                             f"no generated section. The known names are "
                             f"{', '.join(sorted(fragments))}.")
        if name in seen:
            raise ValueError(f"{filepath}: <!-- BEGIN AUTO:{name} --> on line {index + 1} "
                             f"repeats a generated section. Each name may appear once.")
        if open_region is not None:
            raise ValueError(f"{filepath}: <!-- BEGIN AUTO:{name} --> on line {index + 1} "
                             f"opens inside the generated section that begins on line "
                             f"{open_region[1] + 1}. Generated sections may not overlap.")
        seen.add(name)
        open_region = (name, index)

    for section_name, new_content in fragments.items():
        try:
            region = auto_region(text, section_name)
        except ValueError as error:
            raise ValueError(f"{filepath}: {error}") from None
        if region is None:
            continue

        begin, end = region
        new_text = f"{text[:begin]}\n{new_content}\n{text[end:]}"

        if new_text != text:
            changed = True
            text = new_text

    return text if changed else None


def main():
    check_mode = "--check" in sys.argv

    tactics = extract_tactics()
    notations = extract_notations()
    simp_lemmas = extract_simp_lemmas()

    fragments = {
        "tacticTable": format_tactic_table(tactics),
        "notationTable": format_notation_table(notations),
        "simpCatalog": format_simp_catalog(simp_lemmas),
    }

    if not check_mode:
        print("## Tactic Declarations\n")
        print(fragments["tacticTable"])
        print(f"\n({len(tactics)} tactics found)\n")

        print("## Notation Declarations\n")
        print(fragments["notationTable"])
        print(f"\n({len(notations)} notations found)\n")

        print("## Simp/Grind Lemmas (EvalDist/Monad/)\n")
        print(fragments["simpCatalog"])
        print(f"\n({len(simp_lemmas)} lemmas found)\n")
        return

    docs_dir = REPO_ROOT / "docs" / "agents"
    drifted = []

    for doc_file in sorted(docs_dir.glob("*.md")):
        try:
            new_content = splice_auto_sections(doc_file, fragments)
        except ValueError as error:
            print(error)
            sys.exit(1)
        if new_content is not None:
            drifted.append(doc_file.relative_to(REPO_ROOT))

    if drifted:
        print(f"Auto-generated sections are stale in {len(drifted)} file(s):")
        for f in drifted:
            print(f"  - {f}")
        print("\nRun `uv run --no-project --python 3.12 python scripts/extract-doc-fragments.py` to see current values.")
        sys.exit(1)
    else:
        print("All auto-generated doc sections are up to date.")
        sys.exit(0)


if __name__ == "__main__":
    main()
