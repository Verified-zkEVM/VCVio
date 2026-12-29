#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Estimate which Lean declarations a change adds and removes, as a Markdown section.

The script reads `git diff BASE HEAD` over the tracked `.lean` files, outside `third_party/`. It
uses both revisions' source files to skip lines in block comments. It takes the name from an
added or removed line that starts a declaration at the left margin, after attributes and modifiers:

    theorem lemma def abbrev instance structure class inductive coinductive
    axiom opaque alias irreducible_def

A name added as often as it is removed counts as edited or moved, and the report does not list
it. Other names are listed as added or removed, with their files. A name that is both added and
removed, but a different number of times, is listed separately. The script matches names as
written, omits universe parameters, and ignores surrounding `namespace` commands. For example,
it treats `map_zero` in two namespaces as one name. An instance without a name is
identified by the rest of its first line. The report cannot see a declaration whose name is
not on the line of its keyword, or an edit below a declaration's first line.

The matching rule follows `scripts/pr_summary/declarations_diff.sh` in
https://github.com/leanprover-community/mathlib-ci (Apache-2.0).

Run `declarations-diff.py BASE [HEAD]` from the repository root. CI passes the pull request's
base commit and the merge commit it checked out, so the report shows the pull request's change.
"""

from __future__ import annotations

import argparse
import ast
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
import os
import re
import subprocess
import sys


KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
    "coinductive", "axiom", "opaque", "alias", "irreducible_def",
})
MODIFIERS = frozenset({
    "private", "protected", "public", "noncomputable", "nonrec", "partial", "unsafe", "meta",
    "scoped", "local",
})
WORD = re.compile(r"(?:\.(?!\{)|[^.\s:(){}\[\]⦃⦄⟨⟩,])+")
HUNK = re.compile(r"^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@")
SOURCE_TOKEN = re.compile(
    r'''
    /- | --[^\n]*
    | (?<![\w'])r(?P<hashes>[#]*)"(?s:.*?)"(?P=hashes)
    | "(?:\\[\s\S]|[^"\\])*"
    | «[^»]*»
    | '(?:\\.|[^'\\\n])'
    ''',
    re.VERBOSE,
)
BLOCK_DELIMITER = re.compile(r"/-|-/")
DEFAULT_LIMIT = 100


@dataclass(frozen=True)
class Occurrence:
    """One added (`+`) or removed (`-`) line that starts a declaration."""

    sign: str
    path: str
    kind: str
    key: str


def strip_prefix(text: str) -> str | None:
    """Drop leading attributes and modifiers, or return `None` if an attribute is unclosed."""
    while True:
        text = text.lstrip()
        if text.startswith("@["):
            depth = 0
            for index, char in enumerate(text):
                if char == "[":
                    depth += 1
                elif char == "]":
                    depth -= 1
                    if depth == 0:
                        text = text[index + 1:]
                        break
            else:
                return None
            continue
        word = text.split(maxsplit=1)
        if word and word[0] in MODIFIERS:
            text = word[1] if len(word) > 1 else ""
            continue
        return text


def skip_group(text: str) -> str:
    """Drop one leading parenthesised group, such as `(priority := low)`."""
    depth = 0
    for index, char in enumerate(text):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return text[index + 1:].lstrip()
    return ""


def declarations(line: str) -> list[tuple[str, str]]:
    """The `(kind, key)` pairs that a source line starts, often none."""
    if not line or line[0].isspace():
        return []
    text = strip_prefix(line)
    if not text:
        return []
    parts = text.split(maxsplit=1)
    kind, rest = parts[0], (parts[1] if len(parts) > 1 else "")
    if kind not in KEYWORDS:
        return []
    words = rest.split(maxsplit=1)
    if kind == "class" and words and words[0] in ("inductive", "abbrev"):
        rest = words[1] if len(words) > 1 else ""
    rest = rest.strip()
    if kind == "alias" and rest.startswith("⟨"):
        inside = rest[1:].split("⟩", 1)[0]
        names = [name.strip() for name in inside.split(",")]
        return [(kind, name) for name in names if name and name != "_"]
    if kind == "instance":
        if rest.startswith("(priority"):
            rest = skip_group(rest)
        match = WORD.match(rest)
        if match is None or match.group() in ("where", ":="):
            body = re.split(r"\s+(?::=|where)(?:\s|$)", " " + rest, maxsplit=1)[0]
            return [(kind, "instance " + " ".join(body.split()))]
        return [(kind, match.group())]
    match = WORD.match(rest)
    return [(kind, match.group())] if match else []


def block_comment_lines(source: str) -> set[int]:
    """Find the one-based line numbers whose first characters are inside block comments."""
    lines: set[int] = set()
    position = 0
    line_number = 1
    while token := SOURCE_TOKEN.search(source, position):
        line_number += source.count("\n", position, token.end())
        position = token.end()
        if token[0] != "/-":
            continue
        depth = 1
        for delimiter in BLOCK_DELIMITER.finditer(source, position):
            depth += 1 if delimiter[0] == "/-" else -1
            if depth == 0:
                end = delimiter.end()
                break
        else:
            end = len(source)
        closing_line = line_number + source.count("\n", position, end)
        lines.update(range(line_number + 1, closing_line + 1))
        line_number = closing_line
        position = end
    return lines


def header_path(header: str, prefix: str) -> str:
    """Decode a Git patch path and remove its side prefix."""
    path = header.removesuffix("\t")
    if path.startswith('"'):
        path = os.fsdecode(ast.literal_eval("b" + path))
    return "" if path == "/dev/null" else path.removeprefix(prefix)


def parse_diff(text: str, read_source: Callable[[str, str], str]) -> list[Occurrence]:
    """Collect declaration lines, reading each side's source by sign and path as needed."""
    occurrences: list[Occurrence] = []
    paths: dict[str, str] = {}
    line_numbers: dict[str, int] = {}
    comments: dict[str, set[int]] = {}
    for line in text.split("\n"):
        if line.startswith("diff --git "):
            paths.clear()
            line_numbers.clear()
            comments.clear()
            continue
        if hunk := HUNK.match(line):
            line_numbers = {"-": int(hunk[1]), "+": int(hunk[2])}
            continue
        if not line_numbers:
            if line.startswith("--- "):
                paths["-"] = header_path(line[4:], "a/")
            elif line.startswith("+++ "):
                paths["+"] = header_path(line[4:], "b/")
            continue
        sign = line[:1]
        if sign == " ":
            line_numbers["-"] += 1
            line_numbers["+"] += 1
            continue
        if sign not in line_numbers:
            continue
        number = line_numbers[sign]
        line_numbers[sign] += 1
        candidates = declarations(line[1:])
        if not candidates:
            continue
        path = paths[sign]
        if sign not in comments:
            comments[sign] = block_comment_lines(read_source(sign, path))
        if number in comments[sign]:
            continue
        for kind, key in candidates:
            occurrences.append(Occurrence(sign, path, kind, key))
    return occurrences


@dataclass
class Report:
    added: list[Occurrence]
    removed: list[Occurrence]
    uneven: list[tuple[str, int, int]]
    matched: int


def classify(occurrences: list[Occurrence]) -> Report:
    """Pair names added and removed equally often, and sort the rest."""
    by_key: dict[str, list[Occurrence]] = defaultdict(list)
    for occurrence in occurrences:
        by_key[occurrence.key].append(occurrence)
    report = Report([], [], [], 0)
    for key, group in by_key.items():
        plus = [item for item in group if item.sign == "+"]
        minus = [item for item in group if item.sign == "-"]
        if len(plus) == len(minus):
            report.matched += len(plus)
        elif not minus:
            report.added.extend(plus)
        elif not plus:
            report.removed.extend(minus)
        else:
            report.uneven.append((key, len(plus), len(minus)))
    order = lambda item: (item.path, item.key)  # noqa: E731
    report.added.sort(key=order)
    report.removed.sort(key=order)
    report.uneven.sort()
    return report


def cell(text: str) -> str:
    """Code-format text for a Markdown table cell."""
    text = text.replace("\t", "\\t").replace("\r", "\\r").replace("\n", "\\n")
    return "`" + text.replace("`", "'").replace("|", "\\|") + "`"


def table(rows: list[Occurrence], limit: int) -> list[str]:
    lines = ["| Declaration | File |", "|---|---|"]
    for item in rows[:limit]:
        label = item.key if item.key.startswith("instance ") else f"{item.kind} {item.key}"
        lines.append(f"| {cell(label)} | {cell(item.path)} |")
    if len(rows) > limit:
        lines.append(f"\n…and {len(rows) - limit} more.")
    return lines


def render(report: Report, limit: int = DEFAULT_LIMIT) -> str:
    """The Markdown section for the pull request comment and the job summary."""
    lines = ["## Declarations", ""]
    if not (report.added or report.removed or report.uneven):
        moved = f" {report.matched} edited or moved." if report.matched else ""
        lines.append("No declarations added or removed." + moved)
        return "\n".join(lines) + "\n"
    counts = (
        f"**{len(report.added)}** added, **{len(report.removed)}** removed, "
        f"**{report.matched}** edited or moved."
    )
    if report.uneven:
        counts += f" **{len(report.uneven)}** with different added and removed counts."
    lines += [counts, "", "This source-based estimate matches names as written on declaration "
              "lines and ignores surrounding `namespace` commands."]
    for title, rows in (("Added", report.added), ("Removed", report.removed)):
        if rows:
            lines += ["", f"<details><summary>{title} ({len(rows)})</summary>", ""]
            lines += table(rows, limit)
            lines += ["", "</details>"]
    if report.uneven:
        lines += ["", f"<details><summary>Added and removed a different number of times "
                  f"({len(report.uneven)})</summary>", "",
                  "| Name | Added | Removed |", "|---|---|---|"]
        lines += [f"| {cell(key)} | {plus} | {minus} |"
                  for key, plus, minus in report.uneven[:limit]]
        if len(report.uneven) > limit:
            lines.append(f"\n…and {len(report.uneven) - limit} more.")
        lines += ["", "</details>"]
    lines += ["", "`scripts/declarations-diff.py <base> [<head>]` prints the full lists."]
    return "\n".join(lines) + "\n"


def git_output(*args: str) -> str:
    result = subprocess.run(
        ["git", "-c", "core.quotePath=true", *args], check=True, capture_output=True,
    )
    return result.stdout.decode("utf-8", errors="replace")


def row_limit(value: str) -> int:
    limit = int(value)
    if limit < 0:
        raise argparse.ArgumentTypeError("expected a non-negative row limit")
    return limit


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("base", help="The commit to compare against.")
    parser.add_argument("head", nargs="?", default="HEAD", help="The changed commit (HEAD).")
    parser.add_argument("--limit", type=row_limit, default=None,
                        help=f"Rows per list (CI uses {DEFAULT_LIMIT}; default: all).")
    args = parser.parse_args(argv)
    revisions = {"-": args.base, "+": args.head}
    try:
        diff = git_output("diff", "--unified=0", "--no-color", "--no-ext-diff", "--no-textconv",
                          "--src-prefix=a/", "--dst-prefix=b/", args.base, args.head,
                          "--", "*.lean", ":(exclude)third_party/**")
        occurrences = parse_diff(
            diff, lambda sign, path: git_output("show", f"{revisions[sign]}:{path}"),
        )
    except subprocess.CalledProcessError as error:
        message = error.stderr.decode("utf-8", errors="replace").strip()
        print(f"declarations-diff.py: git {error.cmd[3]} failed: {message}", file=sys.stderr)
        return 2
    report = classify(occurrences)
    limit = args.limit if args.limit is not None else sys.maxsize
    sys.stdout.write(render(report, limit))
    return 0


if __name__ == "__main__":
    sys.exit(main())
