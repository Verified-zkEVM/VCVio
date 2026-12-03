#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Report optional wording suggestions for VCVio prose.

This runs PolyFun's writing checker, at the revision that `lake-manifest.json` pins, with
VCVio's settings in `scripts/check-writing.toml`. `polyfun.py` explains where the checker comes
from. Run `check-writing.py --help` for the options.
"""

import sys

from polyfun import ROOT, polyfun_scripts

if __name__ == "__main__":
    polyfun_scripts.run(lambda: polyfun_scripts.writing_checker(ROOT).main(sys.argv))
