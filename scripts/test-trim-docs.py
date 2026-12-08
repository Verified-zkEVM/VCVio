#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Exercise `trim-docs.py` on a small doc-gen4 site built in a temporary directory."""

from pathlib import Path
import importlib.util
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout

SCRIPT = Path(__file__).with_name("trim-docs.py")
SPEC = importlib.util.spec_from_file_location("trim_docs", SCRIPT)
trim_docs = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(trim_docs)

ROOT = "https://published.example/docs/"


def index(declarations, modules):
    return {
        "declarations": {name: {"docLink": f"./{page}#{name}", "kind": "def"}
                         for name, page in declarations.items()},
        "instances": {},
        "instancesFor": {},
        "modules": {module: {"importedBy": []} for module in modules},
    }


LOCAL = index(
    {
        "Mathlib.A.x": "Mathlib/A.html",
        "Mathlib.B.y": "Mathlib/B.html",
        "Mathlib.C.z": "Mathlib/C.html",
        "VCVio.D.w": "VCVio/D.html",
    },
    ["Mathlib", "Mathlib.A", "Mathlib.B", "Mathlib.C", "Mathlib.E", "Mathlib.F", "VCVio.D"],
)
# `Mathlib.B.y` lives on another page in the published version, and neither `Mathlib.C` nor the
# declaration-free `Mathlib.F` is published.
PUBLISHED = index(
    {"Mathlib.A.x": "Mathlib/A.html", "Mathlib.B.y": "Mathlib/Other.html"},
    ["Mathlib", "Mathlib.A", "Mathlib.B", "Mathlib.E"],
)
PAGES = ["Mathlib.html", "Mathlib/A.html", "Mathlib/B.html", "Mathlib/C.html", "Mathlib/E.html",
         "Mathlib/F.html", "VCVio/D.html"]


class TrimDocsTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="vcvio-trim-docs-test-")
        self.root = Path(self.temporary.name)
        self.site = self.root / "site"
        (self.site / "declarations").mkdir(parents=True)
        (self.site / "declarations" / "declaration-data.bmp").write_text(json.dumps(LOCAL))
        for page in PAGES:
            path = self.site / page
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"<html>generated {page}</html>")
        self.published = self.root / "published.json"
        self.published.write_text(json.dumps(PUBLISHED))

    def tearDown(self):
        self.temporary.cleanup()

    def run_script(self, *extra):
        with redirect_stdout(io.StringIO()) as output:
            code = trim_docs.main([str(self.site), "--published-index", str(self.published),
                                   "--published-root", ROOT, *extra])
        return code, output.getvalue()

    def text(self, page):
        return (self.site / page).read_text()

    def test_redirects_only_pages_that_match_the_published_site(self):
        code, output = self.run_script()
        self.assertEqual(code, 0)
        for page in ["Mathlib.html", "Mathlib/A.html", "Mathlib/E.html"]:
            self.assertIn(json.dumps(ROOT + page) + " + location.hash", self.text(page))
        # A declaration that moved, modules that are not published, and VCVio's own page stay.
        for page in ["Mathlib/B.html", "Mathlib/C.html", "Mathlib/F.html", "VCVio/D.html"]:
            self.assertEqual(self.text(page), f"<html>generated {page}</html>")
        self.assertIn("Redirected 3 dependency pages", output)
        self.assertIn("kept 3", output)

    def test_dry_run_writes_nothing(self):
        code, output = self.run_script("--dry-run")
        self.assertEqual(code, 0)
        self.assertIn("Would redirect 3", output)
        for page in PAGES:
            self.assertEqual(self.text(page), f"<html>generated {page}</html>")

    def test_unreadable_published_index_leaves_the_site_unchanged(self):
        self.published.unlink()
        code, output = self.run_script()
        self.assertEqual(code, 0)
        self.assertIn("::warning::", output)
        for page in PAGES:
            self.assertEqual(self.text(page), f"<html>generated {page}</html>")


if __name__ == "__main__":
    unittest.main()
