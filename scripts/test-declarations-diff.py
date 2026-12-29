#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check the declaration report on fixed lines and on a throwaway Git repository."""

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("declarations-diff.py")
spec = importlib.util.spec_from_file_location("declarations_diff", SCRIPT)
declarations_diff = importlib.util.module_from_spec(spec)
sys.modules["declarations_diff"] = declarations_diff
spec.loader.exec_module(declarations_diff)


class LineTests(unittest.TestCase):
    def assert_line(self, line, expected):
        self.assertEqual(declarations_diff.declarations(line), expected, line)

    def test_keywords_attributes_and_modifiers(self):
        self.assert_line("theorem foo_bar : True := trivial", [("theorem", "foo_bar")])
        self.assert_line("@[simp, grind =] lemma Foo.bar {α} : x = x := rfl",
                         [("lemma", "Foo.bar")])
        self.assert_line("@[to_additive (attr := simp) foo] theorem baz : P",
                         [("theorem", "baz")])
        self.assert_line("private noncomputable def helper: Nat := 0", [("def", "helper")])
        self.assert_line("protected abbrev Spec := Nat", [("abbrev", "Spec")])
        self.assert_line("class inductive Good : Prop", [("class", "Good")])
        self.assert_line("structure Pair (α : Type) where", [("structure", "Pair")])
        self.assert_line("irreducible_def secret : Nat := 1", [("irreducible_def", "secret")])

    def test_instances_with_and_without_names(self):
        self.assert_line("instance instFoo : Foo Nat := ⟨⟩", [("instance", "instFoo")])
        self.assert_line("instance (priority := low) named : Foo := ⟨⟩", [("instance", "named")])
        self.assert_line("instance [Foo α] : Bar  α where",
                         [("instance", "instance [Foo α] : Bar α")])
        self.assert_line("scoped instance : Foo Nat := ⟨⟩", [("instance", "instance : Foo Nat")])

    def test_universe_parameters(self):
        self.assert_line("theorem Foo.bar.{u, v} : True", [("theorem", "Foo.bar")])
        self.assert_line("instance instFoo.{u} : Foo := ⟨⟩", [("instance", "instFoo")])

    def test_aliases(self):
        self.assert_line("alias ⟨mp, mpr⟩ := foo_iff", [("alias", "mp"), ("alias", "mpr")])
        self.assert_line("alias ⟨_, of_bar⟩ := foo_iff", [("alias", "of_bar")])
        self.assert_line("alias old := new", [("alias", "old")])

    def test_lines_that_start_no_declaration(self):
        for line in ("  theorem indented : True", "-- theorem in_comment", "example : True",
                     "attribute [simp] foo", "public meta section", "@[simp", "theorem",
                     "open Foo in", "/-- theorem in a docstring -/", ""):
            self.assert_line(line, [])


DIFF = """\
diff --git a/A.lean b/A.lean
--- a/A.lean
+++ b/A.lean
@@ -1,2 +1,2 @@
--- a/not-a-header.lean
-theorem gone : True
+theorem fresh : True
+@[simp] theorem map_zero : f 0 = 0
diff --git a/B.lean b/B.lean
--- a/B.lean
+++ /dev/null
@@ -1,3 +0,0 @@
-theorem moved : True
-theorem map_zero : g 0 = 0
-theorem map_zero : h 0 = 0
diff --git a/C.lean b/C.lean
--- /dev/null
+++ b/C.lean
@@ -0,0 +1 @@
+theorem moved : True
"""

class ClassifyTests(unittest.TestCase):
    def test_pairs_and_lists(self):
        occurrences = declarations_diff.parse_diff(DIFF, lambda _sign, _path: "")
        # The removed comment `-- a/not-a-header.lean` must not be read as a file header.
        self.assertIn(declarations_diff.Occurrence("-", "A.lean", "theorem", "gone"), occurrences)
        self.assertIn(declarations_diff.Occurrence("+", "C.lean", "theorem", "moved"), occurrences)
        report = declarations_diff.classify(occurrences)
        self.assertEqual([(item.path, item.key) for item in report.added], [("A.lean", "fresh")])
        self.assertEqual([(item.path, item.key) for item in report.removed], [("A.lean", "gone")])
        self.assertEqual(report.uneven, [("map_zero", 1, 2)])
        self.assertEqual(report.matched, 1)

    def test_render_limits_rows(self):
        occurrences = [declarations_diff.Occurrence("+", "X.lean", "def", f"d{i}")
                       for i in range(5)]
        text = declarations_diff.render(declarations_diff.classify(occurrences), limit=2)
        self.assertIn("**5** added, **0** removed, **0** edited or moved.", text)
        self.assertIn("`def d1`", text)
        self.assertNotIn("`def d2`", text)
        self.assertIn("…and 3 more.", text)

    def test_render_escapes_table_cells(self):
        occurrences = [declarations_diff.Occurrence("+", "X.lean", "instance",
                                                    "instance : Foo (a | b) `c`")]
        text = declarations_diff.render(declarations_diff.classify(occurrences))
        self.assertIn("`instance : Foo (a \\| b) 'c'`", text)

    def test_render_without_changes(self):
        empty = declarations_diff.Report([], [], [], 0)
        self.assertIn("No declarations added or removed.\n", declarations_diff.render(empty))
        moved = declarations_diff.Report([], [], [], 3)
        self.assertIn("No declarations added or removed. 3 edited or moved.",
                      declarations_diff.render(moved))


class RepositoryTests(unittest.TestCase):
    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True,
                       env=os.environ | {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
                                         "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"})

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="vcvio-declarations-diff-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q")
        (self.root / "third_party").mkdir()
        (self.root / "Lib").mkdir()
        (self.root / "Lib/Old.lean").write_text("theorem kept : True := trivial\n"
                                                "theorem renamed : True := trivial\n")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "base")
        (self.root / "Lib/Old.lean").write_text("theorem kept : True := trivial\n"
                                                "theorem renamed' : True := trivial\n")
        (self.root / "Lib/New.lean").write_text("def added : Nat := 0\n")
        (self.root / "third_party/Vendored.lean").write_text("def vendored : Nat := 0\n")
        (self.root / "notes.md").write_text("theorem not_lean : True\n")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "head")

    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args], cwd=self.root, text=True,
                              capture_output=True, check=False)

    def test_reports_lean_changes_outside_third_party(self):
        result = self.run_script("HEAD~1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("**2** added, **1** removed, **0** edited or moved.", result.stdout)
        self.assertIn("| `def added` | `Lib/New.lean` |", result.stdout)
        self.assertIn("| `theorem renamed'` | `Lib/Old.lean` |", result.stdout)
        self.assertIn("| `theorem renamed` | `Lib/Old.lean` |", result.stdout)
        self.assertNotIn("vendored", result.stdout)
        self.assertNotIn("not_lean", result.stdout)

    def test_bad_revision_exits_with_two(self):
        result = self.run_script("no-such-revision")
        self.assertEqual(result.returncode, 2)
        self.assertIn("git diff failed", result.stderr)

    def test_negative_row_limit_is_rejected(self):
        result = self.run_script("HEAD~1", "--limit", "-1")
        self.assertEqual(result.returncode, 2)
        self.assertIn("--limit: expected a non-negative row limit", result.stderr)

    def test_comment_lines_in_zero_context_hunks(self):
        path = self.root / "Lib/Comments.lean"
        source = '''\
/-- Documentation for `documented`.
lemma oldDocProse
-/
theorem documented : True := trivial

/-! Module documentation.
theorem oldModuleProse
-/

/- Outer block comment.
/- Nested block comment.
def oldNestedProse
-/
lemma oldOuterProse
-/

def delimiter := "/-"
def quote := '"'
def rawDelimiter := r#"a quote: " and a delimiter: /-"#
-- /-
theorem oldDeclaration : True := trivial
'''
        path.write_text(source)
        self.git("add", ".")
        self.git("commit", "-q", "-m", "comments")
        # Git omits the unchanged opening delimiters from the zero-context hunks.
        path.write_text("\n" + source.replace("old", "new"))
        self.git("add", ".")
        self.git("commit", "-q", "-m", "edit comments and declaration")

        result = self.run_script("HEAD~1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("**1** added, **1** removed, **0** edited or moved.", result.stdout)
        self.assertIn("`theorem newDeclaration`", result.stdout)
        self.assertIn("`theorem oldDeclaration`", result.stdout)
        self.assertNotIn("Prose", result.stdout)

    def test_adding_universe_parameters_counts_as_editing(self):
        path = self.root / "Lib/Old.lean"
        path.write_text(path.read_text().replace("theorem kept", "theorem kept.{u}"))
        self.git("add", ".")
        self.git("commit", "-q", "-m", "add universe parameters")

        result = self.run_script("HEAD~1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("No declarations added or removed. 1 edited or moved.", result.stdout)

    def test_paths_with_spaces_and_git_quoted_characters(self):
        self.git("config", "diff.noprefix", "true")
        (self.root / "Lib/With space.lean").write_text("def space : Nat := 0\n")
        (self.root / "Lib/With\tλ.lean").write_text("def quoted : Nat := 0\n")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "add files with special characters in their paths")

        result = self.run_script("HEAD~1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("| `def space` | `Lib/With space.lean` |", result.stdout)
        self.assertIn(r"| `def quoted` | `Lib/With\tλ.lean` |", result.stdout)


if __name__ == "__main__":
    unittest.main()
