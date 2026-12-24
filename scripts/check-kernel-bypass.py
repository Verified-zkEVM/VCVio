#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject Lean code in VCVio that adds declarations without the kernel checking them.

This runs PolyFun's `check-kernel-bypass.py` on every `.lean` file that VCVio tracks, from the
PolyFun revision that `lake-manifest.json` pins (see `polyfun.py`). A declaration added with
`debug.skipKernelTC` set, or through the kernel's unchecked entry points, depends on no axiom,
so `lake exe axiomsweep --check` reports it as clean. Run with `--help` for the options.
"""

import sys

from polyfun import ROOT, polyfun_scripts

if __name__ == "__main__":
    polyfun_scripts.run(lambda: polyfun_scripts.kernel_bypass_checker(ROOT).main(sys.argv, ROOT))
