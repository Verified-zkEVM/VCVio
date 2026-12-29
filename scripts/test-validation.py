#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Exercise validation failure propagation with lightweight command substitutes."""

import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest


class ValidationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="vcvio-validation-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        source = Path(__file__).parent
        for name in ("validate.sh", "build-project.sh", "check-warning-log.py"):
            shutil.copy2(source / name, scripts / name)
        for name in ("check-imports", "test-polyfun-boundary", "check-polyfun-boundary",
                     "test-expose-boundary",
                     "check-expose-boundary", "check-extern-isolation",
                     "check-interop-isolation", "test-axiomsweep",
                     "test-comment-fences", "test-initsweep", "test-docnames"):
            self.script(scripts / f"{name}.sh", 'exit 0\n')
        for name in ("test-agent-docs.py", "test-interop-isolation.py",
                     "test-interop-subprojects.py", "test-check-imports.py", "test-validation.py",
                     "test-lint.py", "check-agent-docs.py",
                     "extract-doc-fragments.py", "test-migrate-native-probability.py",
                     "test-classify-migration-errors.py", "test-slh-dsa-byte-vectors.py",
                     "check-doc-names.py", "test-check-writing.py",
                     "test-module-docstrings.py", "check-module-docstrings.py"):
            (scripts / name).write_text("pass\n")
        # Not a no-op stub: the default pass has to be shown to reach it.
        (scripts / "check-comment-fences.py").write_text(
            'print("comment fences: stub")\n')
        (scripts / "check-kernel-bypass.py").write_text(
            'print("kernel bypass: stub")\n')
        # The NIST-corpus pass downloads, so it must run only on request.
        for name in ("fetch-slh-dsa-acvp-corpus.py", "check-slh-dsa-byte-vectors.py"):
            (scripts / name).write_text(
                f'import sys\nprint("{name}", *sys.argv[1:])\n')
        frontier = self.root / "VCVioFrontier" / "scripts"
        frontier.mkdir(parents=True)
        (frontier / "check-pins.py").write_text(
            'import sys\nassert sys.argv[1:] == ["--root-only"]\nprint("root pin guard ran")\n')
        (frontier / "test-pins.py").write_text('print("pin fixtures ran")\n')
        binary = self.root / "bin"
        binary.mkdir()
        self.script(binary / "lake", '''
printf '%s\\n' "$*" >> "$VALIDATION_CALLS"
if [ "$1" = test ]; then
  printf '%s\\n' "${VALIDATION_WARNING:-}"
  exit "${VALIDATION_TEST_EXIT:-0}"
fi
if [ "$1" = build ]; then
  printf '%s\\n' "${VALIDATION_BUILD_WARNING:-}"
fi
''')
        self.script(binary / "git", 'exit 0\n')
        self.script(binary / "uv", f'''
if [[ "$1" != run || "$2" != --no-project || "$3" != --python || "$4" != 3.12 || "$5" != python ]]; then
  exit 97
fi
shift 5
exec {shlex.quote(sys.executable)} "$@"
''')
        self.env = dict(os.environ, PATH=f"{binary}{os.pathsep}{os.environ['PATH']}",
                        VALIDATION_CALLS=str(self.root / "calls"))

    @staticmethod
    def script(path, body):
        path.write_text("#!/usr/bin/env bash\nset -eu\n" + body)
        path.chmod(0o755)

    def validate(self, *args, wrapper=False, **env):
        name = "build-project.sh" if wrapper else "validate.sh"
        return subprocess.run(["bash", f"scripts/{name}", *args], cwd=self.root,
                              env=dict(self.env, **env), text=True, capture_output=True,
                              timeout=15)

    def test_clean_tests_pass(self):
        result = self.validate("--test")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("validate: OK.", result.stdout)
        self.assertIn("test", (self.root / "calls").read_text().splitlines())

    def test_lint_selectors_reuse_the_completed_build(self):
        result = self.validate("--lint")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        calls = (self.root / "calls").read_text().splitlines()
        self.assertIn("lint -- --style-only", calls)
        self.assertIn("lint -- --env-only --no-build", calls)
        self.assertEqual(sum(call.startswith("build ") for call in calls), 1)

    def test_each_test_library_warning_fails(self):
        for library in ("VCVioTest", "LatticeCryptoTest", "HashSigTest"):
            with self.subTest(library=library):
                result = self.validate("--test", VALIDATION_WARNING=
                                       f"warning: {library}/Canary.lean:1:1: unused tactic")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("non-sorry warnings in lake test", result.stdout + result.stderr)

    def test_test_warning_outside_the_test_libraries_fails(self):
        for warning in ("warning: Aeneas/Std/WP.lean:1:1: unused tactic",
                        "warning: building from source; failed to fetch GitHub release"):
            with self.subTest(warning=warning):
                result = self.validate("--test", VALIDATION_WARNING=warning)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("non-sorry warnings in lake test", result.stdout + result.stderr)

    def test_dependency_sorry_does_not_spend_test_budget(self):
        result = self.validate("--test", VALIDATION_WARNING=
                               "warning: VCVio/Existing.lean:1:1: declaration uses `sorry`")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_test_library_sorry_fails(self):
        result = self.validate("--test", VALIDATION_WARNING=
                               "warning: VCVioTest/Canary.lean:1:1: declaration uses `sorry`")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("test-library warnings", result.stdout + result.stderr)

    def test_build_warning_anywhere_fails(self):
        for warning in ("warning: VCVio/Canary.lean:1:1: unused variable",
                        "warning: lakefile.lean:1:1: unused variable",
                        "warning: native backend stub"):
            with self.subTest(warning=warning):
                result = self.validate(VALIDATION_BUILD_WARNING=warning)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("non-sorry warnings", result.stdout + result.stderr)

    def test_build_sorry_does_not_spend_build_budget(self):
        result = self.validate(VALIDATION_BUILD_WARNING=
                               "warning: VCVio/Existing.lean:1:1: declaration uses `sorry`")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_test_failure_survives_tee(self):
        for flags in (("--test",), ("--test", "--ffi")):
            with self.subTest(flags=flags):
                result = self.validate(*flags, VALIDATION_TEST_EXIT="7")
                self.assertEqual(result.returncode, 7, result.stdout + result.stderr)

    def test_ffi_wrapper_preserves_other_flags(self):
        result = self.validate("--ffi", "--axioms", wrapper=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        calls = (self.root / "calls").read_text().splitlines()
        self.assertIn("test -- --ffi", calls)
        self.assertIn("exe axiomsweep --check", calls)

    def test_comment_fences_run_in_the_default_pass(self):
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("comment fences: stub", result.stdout)

    def test_module_docstring_failure_propagates_in_the_default_pass(self):
        (self.root / "scripts" / "check-module-docstrings.py").write_text("raise SystemExit(23)\n")
        result = self.validate()
        self.assertEqual(result.returncode, 23, result.stdout + result.stderr)

    def test_kernel_bypass_check_runs_in_the_default_pass(self):
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("kernel bypass: stub", result.stdout)

    def test_acvp_corpus_pass_runs_only_on_request(self):
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("slh-dsa-acvp", result.stdout)
        result = self.validate("--acvp")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        fetch = "fetch-slh-dsa-acvp-corpus.py .lake/slh-dsa-acvp"
        check = "check-slh-dsa-byte-vectors.py .lake/slh-dsa-acvp"
        self.assertIn(fetch, result.stdout)
        self.assertIn(check, result.stdout)
        self.assertLess(result.stdout.index(fetch), result.stdout.index(check))

    def test_frontier_isolation_runs_in_the_default_pass(self):
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("root pin guard ran", result.stdout)
        self.assertIn("pin fixtures ran", result.stdout)

    def test_init_sweep_runs_in_the_default_pass(self):
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        calls = (self.root / "calls").read_text().splitlines()
        self.assertIn("exe initsweep --check", calls)
        # The test libraries cannot be swept before `lake test` has built their oleans.
        self.assertNotIn("exe initsweep --check --root VCVioTest --root LatticeCryptoTest",
                         calls)

    def test_init_sweep_covers_the_umbrella_test_libraries_after_lake_test(self):
        result = self.validate("--test")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        calls = (self.root / "calls").read_text().splitlines()
        self.assertIn("exe initsweep --check --root VCVioTest --root LatticeCryptoTest",
                      calls)
        self.assertLess(calls.index("test"),
                        calls.index("exe initsweep --check --root VCVioTest "
                                    "--root LatticeCryptoTest"))


if __name__ == "__main__":
    unittest.main()
