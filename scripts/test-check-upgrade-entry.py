"""Check the breaking-title and migration-entry combinations."""
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check-upgrade-entry.py")
check = runpy.run_path(str(SCRIPT))["check"]
PENDING = "docs/upgrades/pending"
BREAKING = "refactor(core)!: move Foo"


class UpgradeEntryTest(unittest.TestCase):
    def test_title_and_entry_agree(self):
        self.assertIsNone(check(BREAKING, ["Import Bar in place of Foo."]))
        self.assertIsNone(check("docs: clarify a proof", []))
        self.assertTrue(check("refactor(core): move Foo", ["Import Bar in place of Foo."]))
        self.assertTrue(check("refactor!: move Foo", []))
        self.assertTrue(check("refactor!: move Foo", ["   "]))
        self.assertTrue(check("refactor!: move Foo", [None]))


class CommandLineTest(unittest.TestCase):
    """Run the script on commits of a temporary repository."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Path(directory.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.git("config", "commit.gpgsign", "false")
        (self.repo / "README.md").write_text("A readme.\n")
        (self.repo / PENDING).mkdir(parents=True)
        (self.repo / PENDING / "old.md").write_text("Import Bar in place of Foo.\n")
        self.commit("base")

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.repo, check=True, capture_output=True)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def run_check(self, title):
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "HEAD^", "HEAD", "--", title],
            cwd=self.repo, capture_output=True, text=True,
        )
        return result.returncode

    def test_title_starting_with_a_hyphen(self):
        (self.repo / PENDING / "new.md").write_text("Use Baz.\n")
        self.commit("add an entry")
        self.assertEqual(self.run_check("--help"), 1)
        self.git("reset", "-q", "--hard", "HEAD^")
        (self.repo / "other.txt").write_text("x\n")
        self.commit("no entry")
        self.assertEqual(self.run_check("-draft"), 0)

    def test_symlink_is_not_an_entry(self):
        (self.repo / PENDING / "link.md").symlink_to("../../../README.md")
        self.commit("add a symlink")
        self.assertEqual(self.run_check(BREAKING), 1)

    def test_committed_entry_is_checked_not_the_worktree(self):
        (self.repo / PENDING / "new.md").write_text("   \n")
        self.commit("add a blank entry")
        (self.repo / PENDING / "new.md").write_text("Use Baz.\n")
        self.assertEqual(self.run_check(BREAKING), 1)
        (self.repo / PENDING / "new.md").unlink()
        self.assertEqual(self.run_check(BREAKING), 1)

    def test_filename_only_rename_is_not_a_new_entry(self):
        self.git("mv", f"{PENDING}/old.md", f"{PENDING}/renamed.md")
        self.commit("rename the entry")
        self.assertEqual(self.run_check("chore: rename a note"), 0)
        self.assertEqual(self.run_check(BREAKING), 1)

    def test_entry_moved_in_from_elsewhere_is_new(self):
        (self.repo / "note.md").write_text("Use Baz.\n")
        self.commit("add a note")
        self.git("mv", "note.md", f"{PENDING}/note.md")
        self.commit("move the note into pending")
        self.assertEqual(self.run_check("chore: move a note"), 1)
        self.assertEqual(self.run_check(BREAKING), 0)


if __name__ == "__main__":
    unittest.main()
