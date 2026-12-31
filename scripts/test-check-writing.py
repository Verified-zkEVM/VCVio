#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Tests for VCVio's use of PolyFun's writing checker.

PolyFun's `scripts/test-writing.py` tests the checker and the loader in `polyfun_scripts.py`.
These tests cover what VCVio adds: `polyfun.py`, which finds VCVio's copy of PolyFun, VCVio's
settings in `check-writing.toml`, and `extract-doc-fragments.py`, which finds generated sections
with the checker's Markdown parser.
"""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

from polyfun import ROOT, polyfun_scripts  # noqa: E402

WRITING = polyfun_scripts.writing_checker(ROOT)
spec = importlib.util.spec_from_file_location("extract_doc_fragments",
                                              SCRIPTS / "extract-doc-fragments.py")
assert spec and spec.loader
EXTRACTOR = importlib.util.module_from_spec(spec)
spec.loader.exec_module(EXTRACTOR)
# Tests that print GitHub output must not append to the job summary of the CI step that runs them.
os.environ.pop("GITHUB_STEP_SUMMARY", None)


def findings(text: str, path: str = "doc.md") -> list[str]:
    blocks = WRITING.file_blocks(path, text)
    return sorted({item.rule for item in WRITING.check_blocks(blocks)})


def located(text: str, path: str = "doc.md") -> list[tuple[int, str]]:
    """The line and rule of every finding, in order."""
    return [(item.line, item.rule)
            for item in WRITING.check_blocks(WRITING.file_blocks(path, text))]


class PolyFunTests(unittest.TestCase):
    def test_the_checker_comes_from_the_pinned_copy_of_polyfun(self) -> None:
        self.assertEqual(Path(WRITING.__file__).resolve(),
                         (SCRIPTS.parent / ".lake" / "packages" / "PolyFun" / "scripts"
                          / "check-writing.py").resolve())
        polyfun_scripts.check_pin(ROOT)

    def test_vcvio_settings(self) -> None:
        self.assertEqual(WRITING.VOCABULARY,
                         SCRIPTS.parent / "docs" / "agents" / "writing-vocabulary.md")
        self.assertFalse(WRITING.checked_path("third_party/lib/README.md"))
        self.assertTrue(WRITING.checked_path("VCVio/A.lean"))
        for path in ["docs/agents/page.md", "AGENTS.md"]:
            self.assertEqual(findings("The lemma is no longer needed.", path), ["C3"], path)
        self.assertEqual(findings("-- The lemma is no longer needed.\n", "VCVio/A.lean"), ["C3"])
        for path in ["body.md", "docs/design/plan.md"]:
            self.assertEqual(findings("The lemma is no longer needed.", path), [], path)
        # VCVio marks no prose as procedural, and reports descriptive sentences over 30 words.
        for words, expected in [(30, []), (31, ["S1"])]:
            self.assertEqual(findings("1. " + " ".join(["word"] * words) + ".", "AGENTS.md"),
                             expected, words)

    def test_the_command_runs_the_checker(self) -> None:
        result = subprocess.run([sys.executable, str(SCRIPTS / "check-writing.py"), "--stdin",
                                 "body"], input="We utilize text.\n", capture_output=True,
                                text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("body:1: [W1]", result.stdout)

    def test_a_missing_copy_of_polyfun_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            for name in ("check-writing.py", "polyfun.py"):
                (root / "scripts" / name).write_bytes((SCRIPTS / name).read_bytes())
            (root / "lake-manifest.json").write_text('{"packages": []}')
            result = subprocess.run([sys.executable, str(root / "scripts" / "check-writing.py"),
                                     "--stdin", "body"], input="Text.\n", capture_output=True,
                                    text=True, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("lake env true", result.stderr)


class ExtractorTests(unittest.TestCase):
    """`extract-doc-fragments.py` finds generated sections with the checker's parser."""

    def test_a_repeated_generated_section_is_an_error(self) -> None:
        current = "<!-- BEGIN AUTO:x -->\nFRESH\n<!-- END AUTO:x -->\n\n"
        for second in ("<!-- BEGIN AUTO:x -->\nSTALE\n<!-- END AUTO:x -->\n",
                       "<!-- BEGIN AUTO:x -->\nSTALE\n"):
            with self.subTest(second=second), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "doc.md"
                path.write_text(current + second)
                with self.assertRaisesRegex(ValueError, "repeats a generated section"):
                    EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})

    def test_an_unclosed_comment_hides_text_past_its_container(self) -> None:
        # cmark-gfm ends the block quote or list item and emits a bare `<!--`, which GitHub's
        # HTML parser reads as a comment up to the next `-->`.
        for text in ("> <!-- open\n\nUtilize hidden.\n", "- <!-- open\n  hidden\n\nUtilize hidden.\n"):
            with self.subTest(text=text):
                self.assertEqual(located(text), [])
        # The begin marker's `-->` closes the comment, so GitHub shows the next line. The
        # extractor rejects the open comment, since the markers after it do not mean what they
        # say.
        text = "> <!-- open\n<!-- BEGIN AUTO:x -->\nWe utilize text.\n<!-- END AUTO:x -->\n"
        self.assertEqual(located(text), [(3, "W1")])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text(text)
            with self.assertRaisesRegex(ValueError, "opens on line 1 is still open"):
                EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})
        # Markdown blocks go on as usual, and only a `-->` in raw HTML ends the comment. A
        # `-->` in a paragraph or a code block is escaped, so it does not.
        cases = [
            ("> <!-- open\n\nHidden. -->\n\nUtilize hidden.\n", []),
            ("> <!-- open\n\n```\n-->\n```\n\nUtilize hidden.\n", []),
            ("> <!-- open\n\n<div>\nhidden --> We utilize text.\n</div>\n", [(4, "W1")]),
            ("> <!-- open\n\nHidden <!-- x --> We utilize text.\n", [(3, "W1")]),
            ("> <!-- open\n\n<!-- x -->\nWe utilize text.\n", [(4, "W1")]),
            ("> <!-- open\n\n<pre>\n-->\n</pre>\nWe utilize text.\n", [(6, "W1")]),
            ("> <!-- open\n\n| A |\n| - |\n| Utilize hidden. |\n", []),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_overlapping_and_stray_generated_markers_are_errors(self) -> None:
        cases = [
            ("<!-- BEGIN AUTO:x -->\n<!-- BEGIN AUTO:y -->\n<!-- END AUTO:x -->\n"
             "<!-- END AUTO:y -->\n", "opens inside the generated section that begins on line 1"),
            ("<!-- BEGIN AUTO:x -->\n<!-- BEGIN AUTO:x -->\n<!-- END AUTO:x -->\n",
             "repeats a generated section"),
            ("<!-- END AUTO:x -->\n", "closes no open generated section"),
        ]
        for text, message in cases:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "doc.md"
                path.write_text(text)
                with self.assertRaisesRegex(ValueError, message):
                    EXTRACTOR.splice_auto_sections(path, {"x": "FRESH", "y": "FRESH"})
        # The checker hides both regions of crossed markers.
        text = ("<!-- BEGIN AUTO:x -->\n<!-- BEGIN AUTO:y -->\n<!-- END AUTO:x -->\n"
                "Utilize text.\n<!-- END AUTO:y -->\n\nWe utilize prose.\n")
        self.assertEqual(located(text), [(7, "W1")])

    def test_a_comment_inside_escaped_backticks_hides_its_marker(self) -> None:
        text = ("Escaped \\` and ` tick.\n\n<!--\n<!-- BEGIN AUTO:x -->\n-->\n\n"
                "<!-- BEGIN AUTO:x -->\nFRESH\n<!-- END AUTO:x -->\n\nLone ` tick.\n")
        self.assertEqual(EXTRACTOR.auto_markers(text), [("begin", "x", 6), ("end", "x", 8)])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text(text)
            self.assertIsNone(EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"}))

    def test_markers_inside_declarations_do_not_count(self) -> None:
        text = ("<![CDATA[\n<!-- END AUTO:x -->\n]]>\n\n"
                "<!-- BEGIN AUTO:x -->\nFRESH\n<!-- END AUTO:x -->\n")
        self.assertEqual(EXTRACTOR.auto_markers(text), [("begin", "x", 4), ("end", "x", 6)])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text(text)
            self.assertIsNone(EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"}))

    def test_an_open_comment_over_a_fence_fails_the_extractor(self) -> None:
        # The fenced `-->` is escaped, so GitHub's comment ends at the raw comment's `-->` and
        # shows the markers after it. The extractor cannot tell, so it rejects the file.
        for opener in ("> <!-- open", "- <!-- open"):
            text = (f"{opener}\n\n~~~\n-->\n~~~\n\n<!-- raw close -->\n"
                    "<!-- BEGIN AUTO:x -->\nUtilize stale.\n<!-- END AUTO:x -->\n")
            with self.subTest(opener=opener):
                self.assertEqual(located(text), [])
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "doc.md"
                    path.write_text(text)
                    with self.assertRaisesRegex(ValueError, "opens on line 1 is still open"):
                        EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})

    def test_the_extractor_reports_the_last_open_comment(self) -> None:
        section = "<!-- BEGIN AUTO:x -->\nFRESH\n<!-- END AUTO:x -->\n"
        cases = [
            (section + "\n<!-- open", 5),
            (section + "\n- <!-- open", 5),
            ("<div>\n<!-- first\n--> <!-- open\n\n" + section, 3),
            ("<!-- one --> <!-- open\n~~~\n-->\n~~~\n\n<!-- close -->\n" + section, 1),
            ("<? one ?> <!-- open\n~~~\n-->\n~~~\n\n<!-- close -->\n" + section, 1),
        ]
        for text, line in cases:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "doc.md"
                path.write_text(text)
                with self.assertRaisesRegex(ValueError, f"comment that opens on line {line} "):
                    EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})

    def test_an_attribute_value_does_not_fail_the_extractor(self) -> None:
        text = "<details title='<!--'>\nVisible.\n</details>\n\nOrdinary prose.\n"
        self.assertEqual(EXTRACTOR.auto_markers(text), [])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text(text)
            self.assertIsNone(EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"}))

    def test_an_end_marker_in_a_fence_does_not_end_a_generated_region(self) -> None:
        text = ("<!-- BEGIN AUTO:x -->\n~~~\n<!-- END AUTO:x -->\nUtilize code.\n~~~\n"
                "Utilize text.\n<!-- END AUTO:x -->\n\nWe utilize prose.\n")
        self.assertEqual(located(text), [(9, "W1")])
        # The fragment extractor ends the region at the same marker.
        begin, end = EXTRACTOR.auto_region(text, "x")
        self.assertEqual((text.count("\n", 0, begin) + 1, text.count("\n", 0, end) + 1), (1, 7))

    def test_markers_in_a_list_item_do_not_end_a_generated_region(self) -> None:
        text = ("<!-- BEGIN AUTO:x -->\n\n- Item.\n  <!-- END AUTO:x -->\n  Utilize text.\n\n"
                "<!-- END AUTO:x -->\n\nWe utilize prose.\n")
        self.assertEqual(located(text), [(9, "W1")])
        begin, end = EXTRACTOR.auto_region(text, "x")
        self.assertEqual(text.count("\n", 0, end) + 1, 7)

    def test_the_extractor_finds_the_markers_that_the_checker_finds(self) -> None:
        stale = "<!-- BEGIN AUTO:x -->\nSTALE\n<!-- END AUTO:x -->\n"
        cases = [
            # A run of backticks with more backticks after it is a code span, not a fence.
            "```sample```\n\n" + stale,
            # Markers inside a fence in a list item are code.
            "- ~~~\n  <!-- BEGIN AUTO:x -->\n  <!-- END AUTO:x -->\n  ~~~\n\n" + stale,
            # A marker line ends a block quote or list item without a blank line.
            "> Quote.\n" + stale,
            "- Item.\n" + stale,
            "<!-- BEGIN AUTO:x -->\n> STALE\n<!-- END AUTO:x -->\n",
            "<!-- BEGIN AUTO:x -->\n- STALE\n<!-- END AUTO:x -->\n",
        ]
        for text in cases:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "doc.md"
                path.write_text(text)
                new = EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})
                self.assertIsNotNone(new)
                begin, end = EXTRACTOR.auto_region(text, "x")
                self.assertEqual(new, f"{text[:begin]}\nFRESH\n{text[end:]}")
                self.assertIn("STALE", text[begin:end])

    def test_a_begin_marker_without_an_end_is_an_error(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text("<!-- BEGIN AUTO:x -->\nSTALE\n~~~\n<!-- END AUTO:x -->\n~~~\n")
            with self.assertRaisesRegex(ValueError, "no matching"):
                EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})
        # The unclosed region hides nothing from the writing checker.
        self.assertEqual(located("<!-- BEGIN AUTO:x -->\nWe utilize prose.\n"), [(2, "W1")])

    def test_a_begin_marker_with_an_unknown_name_is_an_error(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text("<!-- BEGIN AUTO:typo -->\n<!-- BEGIN AUTO:x -->\nSTALE\n"
                            "<!-- END AUTO:x -->\n")
            with self.assertRaisesRegex(ValueError, "names no generated section"):
                EXTRACTOR.splice_auto_sections(path, {"x": "FRESH"})


if __name__ == "__main__":
    unittest.main()
