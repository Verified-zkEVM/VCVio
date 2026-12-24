"""Match the breaking-change marker in a PR title to a new downstream upgrade entry."""
from __future__ import annotations

import argparse
import re
import subprocess

REGULAR_FILE_MODES = {"100644", "100755"}


def check(title: str, entries: list[str | None]) -> str | None:
    """Check a title against the contents of the new entries (None: not a regular file)."""
    marked = re.match(r"^[a-z]+(?:\([^()\n]+\))?!: ", title) is not None
    if marked and not entries:
        return "Add a Markdown file under docs/upgrades/pending/ with the downstream migration."
    if entries and not marked:
        return "Put ! before the colon in the breaking-change title."
    if any(text is None for text in entries):
        return "Make each file under docs/upgrades/pending/ a regular file, not a symlink."
    if any(not text.strip() for text in entries):
        return "Describe the old API, its replacement or removal, and the caller change."
    return None


def read_entry(head: str, path: str) -> str | None:
    """Return the text of the blob at `path` in the tree of `head`, or None if it is not a regular file."""
    listing = subprocess.check_output(["git", "ls-tree", "-z", head, "--", path], text=True)
    info, _, _ = listing.rstrip("\0").partition("\t")
    mode, kind, blob = info.split(" ") if info else ("", "", "")
    if kind != "blob" or mode not in REGULAR_FILE_MODES:
        return None
    return subprocess.check_output(["git", "cat-file", "blob", blob]).decode(errors="replace")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("head")
    parser.add_argument("title")
    args = parser.parse_args()
    # -M100% pairs exact renames inside the pending directory, so a filename-only rename is not
    # a new entry. A file moved in from elsewhere still counts as added.
    paths = subprocess.check_output(
        ["git", "diff", "-M100%", "--name-only", "--diff-filter=A", "-z",
         args.base, args.head, "--", "docs/upgrades/pending/*.md"],
        text=True,
    )
    entries = [read_entry(args.head, path) for path in paths.split("\0") if path]
    error = check(args.title, entries)
    if error:
        print(error)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
