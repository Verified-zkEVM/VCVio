#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Require a module docstring in every Lean module of VCVio's libraries.

A module docstring is a `/-! ... -/` comment directly after the `module` command and the imports,
as the prologue in `AGENTS.md` lays out. The test for that position is PolyFun's
(`has_module_docstring` in its `scripts/check-docs-integrity.py`), loaded from the revision that
`lake-manifest.json` pins; `polyfun.py` explains where that copy comes from.

The check covers the tracked `.lean` files of the proof and test libraries. It leaves out the
generated umbrella modules at the repository root and the `Interop/` sub-projects, whose
extracted code keeps the form its tools emit.

Exit codes: `0` when every module has a docstring, `1` when one does not, `2` when PolyFun's copy
is not at the pinned revision.
"""

from __future__ import annotations

from collections.abc import Callable
from pathlib import Path
import subprocess
import sys

from polyfun import ROOT, polyfun_scripts

LIBRARIES = (
    "ToMathlib", "VCVio", "LatticeCrypto", "Extern", "HashSig", "Examples",
    "VCVioTest", "LatticeCryptoTest", "HashSigTest",
)


def library_modules(root: Path) -> list[str]:
    """The tracked `.lean` files of the checked libraries, relative to `root`."""
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", *(f"{lib}/*.lean" for lib in LIBRARIES)],
        capture_output=True, text=True, check=True,
    )
    return sorted(path for path in result.stdout.split("\0") if path)


def missing_docstrings(root: Path, has_docstring: Callable[[str], bool]) -> tuple[list[str], int]:
    """The modules without a module docstring, and the number of modules checked."""
    modules = library_modules(root)
    missing = [path for path in modules
               if not has_docstring((root / path).read_text(encoding="utf-8"))]
    return missing, len(modules)


def main() -> int:
    checker = polyfun_scripts.load(ROOT, "check_docs_integrity", "check-docs-integrity.py")[0]
    missing, checked = missing_docstrings(ROOT, checker.has_module_docstring)
    if not missing:
        print(f"Module docstrings: OK ({checked} modules).")
        return 0
    for path in missing:
        print(f"{path}: missing module docstring after the imports", file=sys.stderr)
    print(f"Module docstrings: {len(missing)} of {checked} modules have none. Add a `/-! ... -/` "
          "comment after the imports.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    polyfun_scripts.run(main)
