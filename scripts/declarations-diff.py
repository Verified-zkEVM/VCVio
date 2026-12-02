#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""List the Lean declarations that a change adds and removes, as a Markdown section.

The script reads `git diff BASE HEAD` over the tracked `.lean` files, outside `third_party/`. It
keeps the added and removed lines that start a declaration at the beginning of the line, after
any attributes and modifiers, and takes the declaration's name from that line:

    theorem lemma def abbrev instance structure class inductive coinductive
    axiom opaque alias irreducible_def

A name added as often as it is removed counts as edited or moved, and the report does not list
it. Other names are listed as added or removed, with their files. A name that is both added and
removed, but a different number of times, is listed separately. Names are compared without
their namespaces, so `map_zero` in two namespaces is one name. An instance without a name is
identified by the rest of its first line. The report cannot see a declaration whose name is
not on the line of its keyword, or an edit below a declaration's first line.

The matching rule follows `scripts/pr_summary/declarations_diff.sh` in
https://github.com/leanprover-community/mathlib-ci (Apache-2.0).

Run `declarations-diff.py BASE [HEAD]` from the repository root. CI passes the pull request's
base commit and the merge commit it checked out, so the report shows the pull request's change.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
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
WORD = re.compile(r"[^\s:(){}\[\]⦃⦄⟨⟩,]+")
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


def parse_diff(text: str) -> list[Occurrence]:
    """Collect the declaration lines of a unified diff."""
    occurrences: list[Occurrence] = []
    old_path = new_path = ""
    in_header = False
    for line in text.splitlines():
        if line.startswith("diff --git "):
            in_header, old_path, new_path = True, "", ""
            continue
        if in_header:
            if line.startswith("--- "):
                old_path = "" if line == "--- /dev/null" else line[6:]
            elif line.startswith("+++ "):
                new_path = "" if line == "+++ /dev/null" else line[6:]
            elif line.startswith("@@"):
                in_header = False
            continue
        if line[:1] not in ("+", "-"):
            continue
        sign = line[0]
        path = new_path if sign == "+" else old_path
        for kind, key in declarations(line[1:]):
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
    lines.append(
        f"**{len(report.added)}** added, **{len(report.removed)}** removed, "
        f"**{report.matched}** edited or moved. Names are matched without namespaces, from the "
        "line that starts each declaration."
    )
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


def git_diff(base: str, head: str) -> str:
    result = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--unified=0", "--no-color",
         "--no-ext-diff", base, head, "--", "*.lean", ":(exclude)third_party/**"],
        check=True, text=True, encoding="utf-8", errors="replace", capture_output=True,
    )
    return result.stdout


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("base", help="The commit to compare against.")
    parser.add_argument("head", nargs="?", default="HEAD", help="The changed commit (HEAD).")
    parser.add_argument("--limit", type=int, default=None,
                        help=f"Rows per list (CI uses {DEFAULT_LIMIT}; default: all).")
    args = parser.parse_args(argv)
    try:
        diff = git_diff(args.base, args.head)
    except subprocess.CalledProcessError as error:
        print(f"declarations-diff.py: git diff failed: {error.stderr.strip()}", file=sys.stderr)
        return 2
    report = classify(parse_diff(diff))
    limit = args.limit if args.limit is not None else sys.maxsize
    sys.stdout.write(render(report, limit))
    return 0


if __name__ == "__main__":
    sys.exit(main())
