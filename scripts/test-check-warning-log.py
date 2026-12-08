#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check the warning budget's verdicts, annotations and job summary on fixed build logs."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("check-warning-log.py")
LOG = """\
✔ [10/20] Built VCVio.Good
warning: VCVio/Bad.lean:12:4: unused variable `x`, 50% of the time
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: VCVio/Start.lean:1:0: warning at the start of a line
warning: VCVio/Sorry.lean:3:8: declaration uses `sorry`
warning: Mathlib/Dep.lean:1:0: a dependency's warning
warning: VCVio/NoPosition: a warning without a position
"""


class WarningLogTests(unittest.TestCase):
    def run_check(self, *extra, log=LOG):
        with tempfile.TemporaryDirectory(prefix="vcvio-warning-log-") as temporary:
            directory = Path(temporary)
            (directory / "build.log").write_text(log, encoding="utf-8")
            summary = directory / "summary.md"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(directory / "build.log"),
                 "--path-prefix", "VCVio/", "--exclude-substring", "declaration uses `sorry`",
                 "--label", "repository warnings", *extra],
                env=os.environ | {"GITHUB_STEP_SUMMARY": str(summary)},
                text=True, capture_output=True, check=False,
            )
            return result, summary.read_text(encoding="utf-8") if summary.exists() else ""

    def test_counts_only_scoped_unexcluded_warnings(self):
        result, summary = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Found 3 repository warnings", result.stderr)
        self.assertNotIn("Mathlib/Dep.lean", result.stderr)
        self.assertNotIn("Sorry.lean", result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(summary, "")

    def test_github_annotations_and_summary(self):
        result, summary = self.run_check("--github")
        self.assertEqual(result.returncode, 1)
        self.assertIn(
            "::error file=VCVio/Bad.lean,line=12,col=5,title=repository warnings::"
            "unused variable `x`, 50%25 of the time",
            result.stdout,
        )
        self.assertIn(
            "::error file=VCVio/Start.lean,line=1,col=1,title=repository warnings::"
            "warning at the start of a line",
            result.stdout,
        )
        self.assertIn("::error title=repository warnings::warning: VCVio/NoPosition", result.stdout)
        self.assertIn("### 3 repository warnings", summary)
        self.assertIn("warning: VCVio/Bad.lean:12:4: unused variable", summary)
        self.assertIn("warning: VCVio/Start.lean:1:0: warning at the start of a line", summary)

    def test_github_summary_caps_utf8_bytes(self):
        message = "界" * 80_000
        warnings = [f"warning: VCVio/Long.lean:{line}:0: {message}\n" for line in range(1, 6)]
        result, summary = self.run_check("--github", log="".join(warnings))
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout.count("::error file="), 5)
        self.assertLessEqual(len(summary.encode("utf-8")), 512 * 1024)
        self.assertEqual(
            summary,
            "### 5 repository warnings\n\n```text\n" + "".join(warnings[:2])
            + "```\n\n…and 3 more in the log.\n\n",
        )

    def test_github_summary_caps_rows(self):
        warning = "warning: VCVio/Short.lean:1:0: a short warning\n"
        result, summary = self.run_check("--github", log=warning * 51)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(summary.count(warning), 50)
        self.assertIn("```\n\n…and 1 more in the log.\n", summary)

    def test_clean_log_passes_without_output_to_github(self):
        result, summary = self.run_check("--github", log="✔ [1/1] Built VCVio.Good\n")
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "No repository warnings found.\n")
        self.assertEqual(summary, "")


if __name__ == "__main__":
    unittest.main()
