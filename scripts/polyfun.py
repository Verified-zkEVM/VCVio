"""Put the scripts directory of VCVio's copy of PolyFun on `sys.path`.

PolyFun keeps the writing checker and the Lean comment scanner, which `check-writing.py`,
`extract-doc-fragments.py` and `check-comment-fences.py` use. Lake checks PolyFun out under
`.lake/packages/PolyFun` at the revision that `lake-manifest.json` pins, and CI checks out
PolyFun's scripts there. PolyFun's `scripts/polyfun_scripts.py` checks that revision and loads
the checker with VCVio's settings in `scripts/check-writing.toml`.
"""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
_manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
SCRIPTS = ROOT / _manifest.get("packagesDir", ".lake/packages") / "PolyFun" / "scripts"
if not (SCRIPTS / "polyfun_scripts.py").is_file():
    sys.exit(f"{Path(sys.argv[0]).name}: {SCRIPTS / 'polyfun_scripts.py'} does not exist. Run "
             "`lake env true` to fetch the PolyFun revision that lake-manifest.json pins.")
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import polyfun_scripts  # noqa: E402

__all__ = ["ROOT", "SCRIPTS", "polyfun_scripts"]
