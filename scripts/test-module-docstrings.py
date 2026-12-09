#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check which files the module-docstring check covers, and the verdict PolyFun's test gives."""

import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

SCRIPT = Path(__file__).with_name("check-module-docstrings.py")
spec = importlib.util.spec_from_file_location("check_module_docstrings", SCRIPT)
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)

DOCUMENTED = "module\n\npublic import Mathlib.Logic.Basic\n\n/-! # Title -/\n\npublic section\n"
UNDOCUMENTED = "module\n\npublic import Mathlib.Logic.Basic\n\npublic section\n"


class ModuleDocstringTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="vcvio-module-docstrings-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)

    def write(self, name, text, track=True):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        if track:
            subprocess.run(["git", "-C", str(self.root), "add", name], check=True)

    def test_covers_tracked_library_modules_only(self):
        self.write("VCVio/Documented.lean", DOCUMENTED)
        self.write("HashSigTest/Deep/Bare.lean", UNDOCUMENTED)
        self.write("VCVio.lean", UNDOCUMENTED)
        self.write("Interop/Aeneas/Extracted.lean", UNDOCUMENTED)
        self.write("VCVio/Untracked.lean", UNDOCUMENTED, track=False)
        missing, checked = check.missing_docstrings(self.root, lambda text: "/-!" in text)
        self.assertEqual(missing, ["HashSigTest/Deep/Bare.lean"])
        self.assertEqual(checked, 2)

    def test_polyfun_predicate(self):
        checker = check.polyfun_scripts.load(
            check.ROOT, "check_docs_integrity", "check-docs-integrity.py")[0]
        self.assertTrue(checker.has_module_docstring(DOCUMENTED))
        self.assertFalse(checker.has_module_docstring(UNDOCUMENTED))
        self.assertFalse(checker.has_module_docstring(
            "module\n\npublic section\n\n/-! # Too late -/\n"))


if __name__ == "__main__":
    unittest.main()
