#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check the declaration names the documentation cites.

Retired-name checks cover all first-party Markdown and comments in active Lean libraries.
Declaration resolution covers the agent guides (`docs/agents/*.md`, `AGENTS.md`,
`CONTRIBUTING.md`, `README.md`) and the docstrings and comments of the proof libraries.

1. Retired names (needs no build). A name the downstream codemod renames or removes
   (`scripts/migrate-native-probability.py`: `RENAMES`, `MODULES`, `LEGACY_HINTS`,
   `LEGACY_TOKENS`), or a retired label of a reading of `OracleComp` ("structural reading",
   "angelic triple", "structural support", "structurally reachable"), may appear only in the
   migration guide, in a
   document whose status line calls it historical (a record of past work), and on a line that
   says it is retired (one mentioning the migration guide, the codemod, or a legacy, retired or
   removed name). A label is also allowed on a line that mentions PolyFun, whose own API names
   its readings demonic and angelic, and inside a code span. In Lean sources, the check reads
   only docstrings and comments.
2. Resolution (`--resolve`, after `lake build`). Every inline code span that looks like a
   declaration name — an identifier path with a dot, an underscore or a capital letter — must
   resolve in the compiled environment of the proof libraries: `lake exe docnames` accepts a
   declaration, a namespace, a module, an option, a simp set, an attribute, a parser token or a
   suffix of a declaration name (see `scripts/DocNames.lean`); a Lake target or keyword
   (`lean_lib`, `extern_lib`) resolves too. The codemod's own targets (`RENAMES` and `MODULES`
   values, the names its hints cite) are resolved with the guides. Not resolved: the design
   notes, which describe work that may not exist yet; the migration guide's retired names (every
   table column but the ones whose header says replacement, current or fix, and a name followed
   by `→`) and a retired name on a line that says it is retired; the interop guide, whose library is not a default build target;
   name fragments (`_of_support`, `prEvent_`) and tokens of fewer than three characters.
3. Lean prose (`--resolve`). The code spans of the docstrings and comments of the proof
   libraries (`LEAN_LIBRARY_ROOTS`) resolve the same way, outside fenced blocks. Spans that name
   local things are skipped: a name without a dot that occurs as an identifier in the code of
   any Lean source (a binder, a local definition, a field), a subscripted variable (`x_i`,
   `C_t`), a hypothesis name (`hMinEntropy`), an all-capitals name from a paper or standard
   (`EUF_CMA`), and an EasyCrypt file (`.eca`, `.ec`). A span whose first component is a single
   letter (`R.State`, `σ.commit`) is a field access on a variable and resolves by its last
   component.

`scripts/doc_names_allowlist.txt` lists the tokens that may stay unresolved, one per line with
an optional `# reason`; an entry that resolves, or is no longer cited, is obsolete and fails the
check, so the list only shrinks. `--emit FILE` writes the tokens for the resolver and exits.

`scripts/doc_names_lean_baseline.txt` lists the Lean prose spans that did not resolve when the
Lean check was added, one `path token` pair per line. A span in that list passes; any other
unresolved span fails, so a new or edited docstring must cite names that exist. An entry that
resolves, or is no longer cited, does not fail the check, because the documentation pull
requests that fix these names would otherwise conflict on the list; the check counts such
entries, and `--prune-lean-baseline` deletes them. Add an entry by hand only for a name that
cannot resolve, such as notation from a paper, and prefer writing it without backticks.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

from doc_refs import source_files

REPO_ROOT = Path(__file__).resolve().parent.parent
CODEMOD = REPO_ROOT / "scripts" / "migrate-native-probability.py"
ALLOWLIST = REPO_ROOT / "scripts" / "doc_names_allowlist.txt"
MIGRATION_GUIDE = REPO_ROOT / "docs" / "agents" / "probability-migration.md"
DESIGN_DIR = REPO_ROOT / "docs" / "design"

IDENT = r"[^\W\d][\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*"
TOKEN_RE = re.compile(rf"^\.?{IDENT}(?:\.{IDENT})*$")
CODE_SPAN_RE = re.compile(r"`([^`\n]+)`")
FENCE_RE = re.compile(r"^\s*(```|~~~)")
FILE_SUFFIXES = (".lean", ".md", ".py", ".sh", ".json", ".toml", ".yml", ".yaml", ".tsv", ".txt",
                 ".csv", ".c", ".h", ".eca", ".ec")
SORTS = {"Prop", "Type", "Sort"}
LAKEFILE = REPO_ROOT / "lakefile.lean"
LAKE_DSL = {"lean_lib", "lean_exe", "extern_lib", "input_file", "input_dir", "leanOptions"}
TABLE_SEPARATOR_RE = re.compile(r"^\s*\|?\s*:?-{2,}")
CURRENT_HEADER_RE = re.compile(r"replacement|current|fix|instead|\bnow\b", re.I)
ARROW_AFTER_RE = re.compile(r"^\s*\)?\s*(?:→|->)")
LAKE_TARGET_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:lean_lib|lean_exe|extern_lib|input_file|input_dir)\s+(\S+)", re.M)
RESOLUTION_EXEMPT = {REPO_ROOT / "docs" / "agents" / "interop.md"}
RETIRED_CONTEXT_RE = re.compile(r"migration guide|codemod|legacy|retired|removed", re.I)
READING_DIR = REPO_ROOT / "docs" / "reading"
STATUS_RE = re.compile(r"^\W*status\W", re.I)
RETIRED_LABEL_RE = re.compile(
    r"\b(?:structural|angelic|demonic)\s+(?:readings?|interpretations?|triples?|WP|"
    r"weakest\s+preconditions?)\b|\bstructural\s+support\b|\bstructurally\s+"
    r"(?:reachable|possible)\b", re.I)
LEAN_ROOTS = ("ToMathlib/", "VCVio/", "LatticeCrypto/", "HashSig/", "Examples/",
              "Extern/", "VCVioTest/", "LatticeCryptoTest/", "HashSigTest/")
# The libraries whose docstrings resolve against the default roots of `lake exe docnames`.
LEAN_LIBRARY_ROOTS = ("ToMathlib/", "VCVio/", "LatticeCrypto/", "HashSig/", "Examples/",
                      "Extern/")
LEAN_BASELINE = REPO_ROOT / "scripts" / "doc_names_lean_baseline.txt"
IDENT_RE = re.compile(IDENT)
SUBSCRIPT_RE = re.compile(r"^[^\W_][^\W_]?'*_[^\W_]+'*$")
HYPOTHESIS_RE = re.compile(r"^h[A-Z]")
CAPITALS_RE = re.compile(r"^[A-Z0-9_]+$")
VARIABLE_HEAD_RE = re.compile(r"^[^\W\d_][0-9'₀-₉]*\.")


def default_docs() -> tuple[list[Path], list[Path]]:
    """The documents of the two checks: (retired-name scan, resolution)."""
    guides = sorted((REPO_ROOT / "docs" / "agents").glob("*.md")) + [
        REPO_ROOT / "AGENTS.md", REPO_ROOT / "CONTRIBUTING.md", REPO_ROOT / "README.md"]
    guides = [doc for doc in guides if doc.is_file()]
    return source_files(REPO_ROOT, "*.md"), guides


def historical(text: str) -> bool:
    """Whether a document's status line, among its first fifteen lines, calls it historical."""
    for line in text.splitlines()[:15]:
        if STATUS_RE.match(line):
            return "historical" in line.lower()
    return False


def lean_sources() -> list[Path]:
    """The tracked Lean sources of the libraries and test libraries."""
    listed = subprocess.check_output(["git", "ls-files", "-z", "*.lean"], cwd=REPO_ROOT)
    return [REPO_ROOT / name for name in listed.decode("utf-8").split("\0")
            if name.startswith(LEAN_ROOTS)]


def lean_prose(text: str):
    """(line number, text) of the docstring and comment parts of each line of a Lean source."""
    depth = 0
    for number, line in enumerate(text.splitlines(), 1):
        prose = []
        j = 0
        while j < len(line):
            if line.startswith("/-", j):
                depth += 1
                j += 2
            elif depth and line.startswith("-/", j):
                depth -= 1
                j += 2
            elif not depth and line.startswith("--", j):
                prose.append(line[j:])
                break
            elif not depth and line[j] == '"':
                j += 1
                while j < len(line) and line[j] != '"':
                    j += 2 if line[j] == "\\" else 1
                j += 1
            else:
                if depth:
                    prose.append(line[j])
                j += 1
        if prose:
            yield number, "".join(prose)


def lean_code_identifiers(paths: list[Path]) -> set[str]:
    """The identifiers that occur in the code (outside docstrings and comments) of the sources."""
    identifiers: set[str] = set()
    for path in paths:
        text = path.read_text(encoding="utf-8")
        prose = dict(lean_prose(text))
        for number, line in enumerate(text.splitlines(), 1):
            comment = prose.get(number)
            identifiers.update(IDENT_RE.findall(line.replace(comment, " ") if comment else line))
    return identifiers


def lean_query(token: str, code_identifiers: set[str]) -> str | None:
    """The name to resolve for a code span of Lean prose, or `None` when the span names a local
    thing (see item 3 of the module docstring)."""
    if not declaration_like(token):
        return None
    if "." not in token and token in code_identifiers:
        return None
    if SUBSCRIPT_RE.match(token) or HYPOTHESIS_RE.match(token) or CAPITALS_RE.match(token):
        return None
    if VARIABLE_HEAD_RE.match(token):
        return "." + token.rsplit(".", 1)[-1]
    return token


def lean_spans(paths: list[Path], code_identifiers: set[str]):
    """Sites by span, and the name each span resolves by, for the prose of Lean sources."""
    sites: dict[str, list[tuple[Path, int]]] = defaultdict(list)
    queries: dict[str, str] = {}
    for path in paths:
        fence = False
        for number, prose in lean_prose(path.read_text(encoding="utf-8")):
            if FENCE_RE.match(prose.lstrip("-!/ ")):
                fence = not fence
                continue
            if fence:
                continue
            for span in CODE_SPAN_RE.findall(prose):
                span = span.strip()
                query = queries.get(span) or lean_query(span, code_identifiers)
                if query is not None:
                    queries[span] = query
                    sites[span].append((path, number))
    return sites, queries


def read_lean_baseline(path: Path) -> set[tuple[str, str]]:
    entries: set[tuple[str, str]] = set()
    if not path.is_file():
        return entries
    for line in path.read_text(encoding="utf-8").splitlines():
        body = line.split("#", 1)[0].split()
        if len(body) == 2:
            file = Path(body[0])
            entries.add((rel(file.resolve()) if file.is_absolute() else body[0], body[1]))
    return entries


def write_lean_baseline(path: Path, entries: set[tuple[str, str]]) -> None:
    header = [line for line in path.read_text(encoding="utf-8").splitlines()
              if line.startswith("#")] if path.is_file() else []
    body = [f"{file} {token}" for file, token in sorted(entries)]
    path.write_text("\n".join(header + body) + "\n", encoding="utf-8")


def declaration_like(token: str) -> bool:
    if not TOKEN_RE.match(token) or "/" in token or token.endswith(FILE_SUFFIXES):
        return False
    if token in SORTS or len(token) < 3 or token.startswith("_") or token.endswith("_"):
        return False
    return "." in token or "_" in token or any(c.isupper() for c in token)


def lake_targets() -> set[str]:
    if not LAKEFILE.is_file():
        return set(LAKE_DSL)
    return set(LAKE_TARGET_RE.findall(LAKEFILE.read_text(encoding="utf-8"))) | LAKE_DSL


def table_cells(line: str) -> list[str]:
    """The cells of a Markdown table row, or the whole line as one cell."""
    if not line.lstrip().startswith("|"):
        return [line]
    return re.split(r"(?<!\\)\|", line.strip().strip("|"))


def code_spans(text: str):
    """(line number, span, line) for every inline code span outside fenced blocks."""
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        opened = FENCE_RE.match(line)
        if opened:
            if fence is None:
                fence = opened.group(1)
            elif opened.group(1) == fence:
                fence = None
            continue
        if fence is not None:
            continue
        for span in CODE_SPAN_RE.findall(line):
            yield number, span.strip(), line


def guide_spans(text: str):
    """The spans of the migration guide that name current declarations: in a table with a
    replacement, current or fix column, only those columns count, and a span followed by `→` is
    the retired side of a rename."""
    lines = text.splitlines()
    fence = None
    current_columns: set[int] = set()
    for index, line in enumerate(lines):
        number = index + 1
        opened = FENCE_RE.match(line)
        if opened:
            if fence is None:
                fence = opened.group(1)
            elif opened.group(1) == fence:
                fence = None
            continue
        if fence is not None:
            continue
        next_line = lines[index + 1] if index + 1 < len(lines) else ""
        if line.lstrip().startswith("|"):
            if TABLE_SEPARATOR_RE.match(line):
                continue
            cells = table_cells(line)
            if TABLE_SEPARATOR_RE.match(next_line):
                current_columns = {k for k, cell in enumerate(cells)
                                   if CURRENT_HEADER_RE.search(cell)}
                continue
            segments = [(cell, "") for k, cell in enumerate(cells)
                        if not current_columns or k in current_columns]
        else:
            current_columns = set()
            segments = [(line, next_line)]
        for segment, continuation in segments:
            for match in CODE_SPAN_RE.finditer(segment):
                rest = segment[match.end():]
                following = rest if rest.strip() else rest + " " + continuation
                if ARROW_AFTER_RE.match(following):
                    continue
                yield number, match.group(1).strip(), line


def collect_tokens(docs: list[Path], patterns) -> dict[str, list[tuple[Path, int]]]:
    """Resolution sites by token; retired names in their place are not sites."""
    sites: dict[str, list[tuple[Path, int]]] = defaultdict(list)
    targets = lake_targets()
    for doc in docs:
        if doc in RESOLUTION_EXEMPT:
            continue
        text = doc.read_text(encoding="utf-8")
        spans = guide_spans(text) if doc == MIGRATION_GUIDE else code_spans(text)
        for number, span, line in spans:
            if not declaration_like(span) or span in targets:
                continue
            if doc == MIGRATION_GUIDE or RETIRED_CONTEXT_RE.search(line):
                if retired_name(span, patterns) is not None:
                    continue
            sites[span].append((doc, number))
    return sites


def codemod_targets(sites: dict[str, list[tuple[Path, int]]]) -> None:
    """The codemod's own targets: `RENAMES` and `MODULES` values and the names its hints cite."""
    spec = importlib.util.spec_from_file_location("codemod", CODEMOD)
    codemod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(codemod)
    lines = CODEMOD.read_text(encoding="utf-8").splitlines()

    def add(name: str, spelling: str | None = None) -> None:
        if declaration_like(name):
            number = next((k for k, text in enumerate(lines, 1) if (spelling or name) in text), 0)
            sites[name].append((CODEMOD, number))

    for name in codemod.RENAMES.values():
        add(name)
    for name in set(codemod.STAT_DISTANCE_RENAMES.values()):
        add(name, f'"{name.rsplit(".", 1)[-1]}"')
    for modules in codemod.MODULES.values():
        for module in modules:
            add(module)
    for hint in list(codemod.LEGACY_HINTS.values()) + list(codemod.REPORT_NAMES.values()):
        for span in CODE_SPAN_RE.findall(hint):
            add(span.strip())


def retired_patterns() -> list[tuple[re.Pattern[str], str | None]]:
    spec = importlib.util.spec_from_file_location("codemod", CODEMOD)
    codemod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(codemod)
    patterns = []
    names = set(codemod.RENAMES) | set(codemod.MODULES) | set(codemod.LEGACY_HINTS)
    for regex, _ in codemod.CLASS_BINDERS:  # the retired answer-measure classes
        names |= set(re.findall(r"\b(Is[A-Za-z]*Spec)\b", regex.pattern))
    for name in sorted(names):
        patterns.append((re.compile(r"(?<![\w'.])" + re.escape(name) + r"(?![\w'.])"), name))
    for pattern, _ in codemod.LEGACY_TOKENS + codemod.LEGACY_DISTANCE_TOKENS:
        if "\\s" not in pattern and "\\(" not in pattern:  # identifier-level patterns only
            patterns.append((re.compile(pattern), None))
    return patterns


def retired_name(text: str, patterns) -> str | None:
    """First matching rule in migration order. Only literal names admit a substring check."""
    for pattern, name in patterns:
        if name is not None and name not in text:
            continue
        if pattern.search(text):
            return name if name is not None else pattern.pattern
    return None


def retired_in(line: str, patterns) -> str | None:
    """The retired name or reading label a line uses, if it does not say it is retired."""
    if RETIRED_CONTEXT_RE.search(line):
        return None
    name = retired_name(line, patterns)
    if name is not None:
        return f"retired name `{name}`"
    if "PolyFun" not in line:
        label = RETIRED_LABEL_RE.search(CODE_SPAN_RE.sub("", line))
        if label:
            return f"retired reading label \"{label.group(0)}\""
    return None


def check_retired(docs: list[Path], patterns) -> list[str]:
    failures = []
    for doc in docs:
        if doc == MIGRATION_GUIDE:
            continue
        text = doc.read_text(encoding="utf-8")
        lines = (lean_prose(text) if doc.suffix == ".lean"
                 else [] if historical(text) else enumerate(text.splitlines(), 1))
        for number, line in lines:
            found = retired_in(line, patterns)
            if found:
                failures.append(f"{rel(doc)}:{number}: {found} (see the migration guide)")
    return failures


def read_allowlist(path: Path) -> dict[str, str]:
    entries: dict[str, str] = {}
    if not path.is_file():
        return entries
    for line in path.read_text(encoding="utf-8").splitlines():
        body = line.split("#", 1)[0].strip()
        if body:
            entries[body] = line.strip()
    return entries


def resolve(tokens: list[str], roots: list[str] | None = None) -> tuple[dict[str, str], int]:
    """Unresolved tokens with their suggestions, by `lake exe docnames`; the second component is
    its exit status."""
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False,
                                     encoding="utf-8") as handle:
        json.dump({"names": tokens}, handle, ensure_ascii=False)
        names_path = handle.name
    try:
        root_args = [arg for root in (roots or []) for arg in ("--root", root)]
        result = subprocess.run(["lake", "exe", "docnames", names_path, *root_args], cwd=REPO_ROOT,
                                capture_output=True, text=True, encoding="utf-8")
    finally:
        Path(names_path).unlink(missing_ok=True)
    if result.stderr:
        print(result.stderr.rstrip(), file=sys.stderr)
    if result.returncode != 0:
        print(result.stdout.rstrip())
        return {}, result.returncode
    unresolved: dict[str, str] = {}
    for line in result.stdout.splitlines():
        if line.startswith("UNRESOLVED\t"):
            _, token, hints = (line.split("\t", 2) + [""])[:3]
            unresolved[token] = hints
    return unresolved, 0


def rel(path: Path) -> str:
    try:
        return str(path.relative_to(REPO_ROOT))
    except ValueError:
        return str(path)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("files", nargs="*", type=Path,
                        help="documents or Lean sources to check (default: the guides, design "
                             "notes, reading documents and library sources)")
    parser.add_argument("--root", action="append", default=[], metavar="MODULE",
                        help="compiled root for resolution (repeat for optional libraries)")
    parser.add_argument("--resolve", action="store_true",
                        help="also resolve the tokens with `lake exe docnames`")
    parser.add_argument("--emit", type=Path, metavar="FILE",
                        help="write the tokens as the resolver's input and exit")
    parser.add_argument("--allowlist", type=Path, default=ALLOWLIST,
                        help="tokens that may stay unresolved")
    parser.add_argument("--lean-baseline", type=Path, default=LEAN_BASELINE,
                        help="Lean prose spans that may stay unresolved")
    parser.add_argument("--prune-lean-baseline", action="store_true",
                        help="with --resolve, delete the baseline entries that resolve or are no "
                             "longer cited")
    args = parser.parse_args()
    sources = lean_sources()
    if args.files:
        retired_docs = [doc.resolve() for doc in args.files]
        resolve_docs = [doc for doc in retired_docs if doc.suffix != ".lean"]
        lean_docs = [doc for doc in retired_docs if doc.suffix == ".lean"]
    else:
        retired_docs, resolve_docs = default_docs()
        retired_docs = retired_docs + sources
        lean_docs = [doc for doc in sources if rel(doc).startswith(LEAN_LIBRARY_ROOTS)]
    patterns = retired_patterns()
    sites = collect_tokens(resolve_docs, patterns)
    if not args.files:
        codemod_targets(sites)
    lean_sites: dict[str, list[tuple[Path, int]]] = {}
    queries: dict[str, str] = {}
    if args.resolve or args.emit:
        code = sorted(set(sources) | set(lean_docs))
        lean_sites, queries = lean_spans(lean_docs, lean_code_identifiers(code))
    tokens = sorted(set(sites) | set(queries.values()))
    if args.emit:
        args.emit.write_text(json.dumps({"names": tokens}, ensure_ascii=False, indent=1) + "\n",
                             encoding="utf-8")
        print(f"Documentation names: wrote {len(tokens)} tokens to {args.emit}")
        return 0
    failures = check_retired(retired_docs, patterns)
    resolved_count = 0
    if args.resolve:
        unresolved, status = resolve(tokens, args.root)
        if status != 0:
            print(f"Documentation names: the resolver failed with status {status}")
            return 2
        allowlist = read_allowlist(args.allowlist)
        guide_unresolved = {token: hints for token, hints in unresolved.items() if token in sites}
        for token in sorted(set(guide_unresolved) - set(allowlist)):
            hint = f" (constants named like it: {unresolved[token]})" if unresolved[token] else ""
            for doc, number in sites[token]:
                failures.append(f"{rel(doc)}:{number}: `{token}` does not resolve to a "
                                f"declaration, namespace, module, option, simp set, attribute "
                                f"or parser token{hint}")
        for token in sorted(set(allowlist) - set(guide_unresolved)):
            failures.append(f"{rel(args.allowlist)}: obsolete allowlist entry `{token}` "
                            f"({'resolves' if token in sites else 'no longer cited'})")
        baseline = read_lean_baseline(args.lean_baseline)
        lean_unresolved: set[tuple[str, str]] = set()
        for span, places in sorted(lean_sites.items()):
            if queries[span] not in unresolved:
                continue
            hints = unresolved[queries[span]]
            hint = f" (constants named like it: {hints})" if hints else ""
            for doc, number in places:
                lean_unresolved.add((rel(doc), span))
                if (rel(doc), span) not in baseline:
                    failures.append(f"{rel(doc)}:{number}: `{span}` does not resolve to a "
                                    f"declaration, namespace, module, option, simp set, "
                                    f"attribute or parser token{hint}")
        checked = {rel(doc) for doc in lean_docs}
        stale = {entry for entry in baseline if entry[0] in checked} - lean_unresolved
        if args.prune_lean_baseline:
            write_lean_baseline(args.lean_baseline, baseline - stale)
            print(f"Documentation names: pruned {len(stale)} entries from "
                  f"{rel(args.lean_baseline)}")
        elif stale:
            print(f"Documentation names: {len(stale)} entries of {rel(args.lean_baseline)} "
                  f"resolve or are no longer cited; `--resolve --prune-lean-baseline` deletes them")
        resolved_count = len(tokens) - len(unresolved)
    for failure in failures:
        print(failure)
    scope = f"{len(tokens)} tokens in {len(resolve_docs)} documents"
    if lean_docs and (args.resolve or args.emit):
        scope += f" and {len(lean_docs)} Lean sources"
    if failures:
        print(f"Documentation names: {len(failures)} problems ({scope})")
        return 1
    detail = f"{resolved_count} resolved, " if args.resolve else "retired names only, "
    print(f"Documentation names: OK ({detail}{scope})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
