"""Match the breaking-change marker in a PR title to a new downstream upgrade entry."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess


def check(title: str, entries: list[Path]) -> str | None:
    marked = re.match(r"^[a-z]+(?:\([^()\n]+\))?!: ", title) is not None
    if marked and not entries:
        return "Add a Markdown file under docs/upgrades/pending/ with the downstream migration."
    if entries and not marked:
        return "Put ! before the colon in the breaking-change title."
    if any(not path.read_text().strip() for path in entries):
        return "Describe the old API, its replacement or removal, and the caller change."
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("head")
    parser.add_argument("title")
    args = parser.parse_args()
    paths = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "--diff-filter=A", "-z",
         args.base, args.head, "--", "docs/upgrades/pending/*.md"],
        text=True,
    )
    error = check(args.title, [Path(path) for path in paths.split("\0") if path])
    if error:
        print(error)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
