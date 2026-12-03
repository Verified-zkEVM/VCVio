"""Check the breaking-title and migration-entry combinations."""
from pathlib import Path
import runpy
import tempfile
import unittest

check = runpy.run_path(str(Path(__file__).with_name("check-upgrade-entry.py")))["check"]


class UpgradeEntryTest(unittest.TestCase):
    def test_title_and_entry_agree(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / "module-move.md"
            entry.write_text("Import Bar in place of Foo.")
            self.assertIsNone(check("refactor(core)!: move Foo", [entry]))
            self.assertIsNone(check("docs: clarify a proof", []))
            self.assertTrue(check("refactor(core): move Foo", [entry]))
            self.assertTrue(check("refactor!: move Foo", []))
            entry.write_text("   ")
            self.assertTrue(check("refactor!: move Foo", [entry]))


if __name__ == "__main__":
    unittest.main()
