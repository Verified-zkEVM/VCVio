#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Fail when a build log contains warnings that match a scoped warning budget.

With `--github`, the checker emits an error annotation for each offending warning. The job summary
includes up to 50 warning lines within a 512 KiB UTF-8 limit and counts any omitted lines.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path


LOCATION = re.compile(r"^warning: (?P<file>[^:]+):(?P<line>\d+):(?P<col>\d+): (?P<message>.*)$")
SUMMARY_ROW_LIMIT = 50
SUMMARY_BYTE_LIMIT = 512 * 1024
FENCE = "`" * 3


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Check a build log for warnings under selected path prefixes."
    )
    parser.add_argument("log_file", help="Path to the captured build log.")
    parser.add_argument(
        "--path-prefix",
        action="append",
        default=[],
        help="Only match warnings whose path starts with this prefix. Repeatable.",
    )
    parser.add_argument(
        "--exclude-substring",
        action="append",
        default=[],
        help="Ignore matching warnings that contain this substring. Repeatable.",
    )
    parser.add_argument(
        "--label",
        default="matching warnings",
        help="Human-readable name for the warning class being checked.",
    )
    parser.add_argument(
        "--github",
        action="store_true",
        help="Also report offenders as GitHub annotations and in the job summary.",
    )
    return parser.parse_args()


def escape(text: str, property_value: bool = False) -> str:
    """Escape text for a GitHub workflow command."""
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    if property_value:
        text = text.replace(":", "%3A").replace(",", "%2C")
    return text


def report_to_github(offenders: list[str], label: str) -> None:
    """Annotate each offender and append a bounded excerpt to the job summary."""
    for line in offenders:
        match = LOCATION.match(line)
        if match:
            print(f"::error file={escape(match['file'], True)},line={match['line']},"
                  f"col={int(match['col']) + 1},title={escape(label, True)}::{escape(match['message'])}")
        else:
            print(f"::error title={escape(label, True)}::{escape(line)}")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary:
        return
    heading = f"### {len(offenders)} {label}\n\n{FENCE}text\n"
    closing_fence = f"{FENCE}\n"
    omitted = "\n…and {count} more in the log.\n"
    # Reserve space for the closing fence and the largest possible omitted count.
    reserved = heading + closing_fence + omitted.format(count=len(offenders)) + "\n"
    remaining_bytes = SUMMARY_BYTE_LIMIT - len(reserved.encode("utf-8"))
    shown = []
    for line in offenders[:SUMMARY_ROW_LIMIT]:
        row = line.replace(FENCE, "'''") + "\n"
        row_bytes = len(row.encode("utf-8"))
        if row_bytes > remaining_bytes:
            break
        shown.append(row)
        remaining_bytes -= row_bytes

    with open(summary, "a", encoding="utf-8", newline="\n") as handle:
        handle.write(heading)
        handle.writelines(shown)
        handle.write(closing_fence)
        if len(offenders) > len(shown):
            handle.write(omitted.format(count=len(offenders) - len(shown)))
        handle.write("\n")


def main() -> int:
    args = parse_args()
    log_path = Path(args.log_file)
    lines = log_path.read_text(encoding="utf-8").splitlines()

    prefixes = tuple(f"warning: {prefix}" for prefix in args.path_prefix)
    offenders: list[str] = []

    for line in lines:
        if not line.startswith("warning: "):
            continue
        if prefixes and not line.startswith(prefixes):
            continue
        if any(substr in line for substr in args.exclude_substring):
            continue
        offenders.append(line)

    if not offenders:
        print(f"No {args.label} found.")
        return 0

    print(f"ERROR: Found {len(offenders)} {args.label}:", file=sys.stderr)
    for line in offenders:
        print(line, file=sys.stderr)
    if args.github:
        report_to_github(offenders, args.label)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
