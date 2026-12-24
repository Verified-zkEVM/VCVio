#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Fixtures for `check-slh-dsa-byte-vectors.py` that need no NIST corpus.

A fixture is checked against an upstream stand-in built from its own records, so every check
except the comparison with the pinned corpus applies. Every committed fixture passes, with the
committed NOTICE and driver tables. Malformed variants of one fixture must fail: a wrong JSON type,
an unsupported schema version or parameter set, an unknown or missing field, malformed hexadecimal
bytes, a byte-order mark or another encoding, duplicate keys and non-standard constants. So must
NOTICE and driver tables whose case IDs use non-ASCII digits. The driver-table tests check that an
entry in a comment or outside the `acvpFixtures` definition is not read. The download tests of
`fetch-slh-dsa-acvp-corpus.py` replace the network: an HTTP client error fails at the first try,
and network and HTTP server errors are retried.
"""

import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("byte_vectors",
                                              HERE / "check-slh-dsa-byte-vectors.py")
checker = importlib.util.module_from_spec(spec)
sys.modules["byte_vectors"] = checker
spec.loader.exec_module(checker)
fetch_spec = importlib.util.spec_from_file_location("fetch_corpus",
                                                    HERE / "fetch-slh-dsa-acvp-corpus.py")
fetcher = importlib.util.module_from_spec(fetch_spec)
fetch_spec.loader.exec_module(fetcher)

FIXTURE_DIR = HERE.parent / "HashSigTest/SLHDSA/ByteModelVectors"
DRIVER = HERE.parent / "HashSigTest/SLHDSA/ByteModel.lean"
FIXTURE = "vectors-sha2-128f.json"
FIXTURE_TEXT = (FIXTURE_DIR / FIXTURE).read_text()
# The fields an upstream prompt test does not carry: group fields and expected results.
GROUP_FIELDS = {"vsId", "tgId", "deterministic", "signatureInterface"}
EXPECTED_FIELDS = {"keyGen": {"pk", "sk"}, "sigGen": {"signature"}, "sigVer": {"testPassed"}}


def upstream_modes(fixture: dict) -> dict:
    """Upstream prompt and expected-result files holding exactly the fixture's records."""
    modes = {}
    for mode_name, expected_fields in EXPECTED_FIELDS.items():
        prompt_groups, result_groups = {}, {}
        for record in fixture[mode_name]:
            group_id = record["tgId"]
            group = prompt_groups.setdefault(group_id, {
                "tgId": group_id, "parameterSet": fixture["parameterSet"], "tests": [],
            })
            if mode_name != "keyGen":
                group["signatureInterface"] = "internal"
            if mode_name == "sigGen":
                group["deterministic"] = record["deterministic"]
            group["tests"].append({key: value for key, value in record.items()
                                   if key not in GROUP_FIELDS | expected_fields})
            result_groups.setdefault(group_id, {"tgId": group_id, "tests": []})["tests"].append(
                {"tcId": record["tcId"]} | {key: record[key] for key in expected_fields})
        prefix = f"{checker.SOURCE_PREFIX}SLH-DSA-{mode_name}-FIPS205/"
        vs_id = fixture[mode_name][0]["vsId"]
        modes[mode_name] = checker.Mode({
            prefix + "prompt.json": {"vsId": vs_id, "testGroups": list(prompt_groups.values())},
            prefix + "expectedResults.json": {
                "vsId": vs_id, "testGroups": list(result_groups.values())},
        }, mode_name)
    return modes


class FixtureTypeTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="vcvio-byte-vectors-")
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / FIXTURE
        self.genuine = json.loads(FIXTURE_TEXT)
        self.modes = upstream_modes(self.genuine)

    def check_text(self, text: str) -> dict:
        self.path.write_text(text)
        return checker.check_fixture(self.path, self.modes)

    def check_variant(self, change) -> dict:
        fixture = copy.deepcopy(self.genuine)
        change(fixture)
        return self.check_text(json.dumps(fixture))

    def assert_rejected(self, change, message: str) -> None:
        with self.assertRaises(checker.FixtureError) as caught:
            self.check_variant(change)
        self.assertIn(message, str(caught.exception))

    def test_genuine_fixture_passes(self):
        self.assertEqual(self.check_text(FIXTURE_TEXT)["ids"], [21, 115, 433, 174, 169])

    def test_rejects_integer_verdict(self):
        self.assert_rejected(lambda f: f["sigVer"][0].update(testPassed=1),
                             "field testPassed is int, not bool")

    def test_rejects_integer_signing_mode(self):
        self.assert_rejected(lambda f: f["sigGen"][1].update(deterministic=0),
                             "field deterministic is int, not bool")

    def test_rejects_float_case_id(self):
        self.assert_rejected(lambda f: f["keyGen"][0].update(tcId=21.0),
                             "field tcId is float, not int")

    def test_rejects_boolean_group_id(self):
        self.assert_rejected(lambda f: f["sigVer"][1].update(vsId=True),
                             "field vsId is bool, not int")

    def test_rejects_unsupported_schema_versions(self):
        for version in ("future-wire-format", "1", 2, 1.0, True, None):
            with self.subTest(version=version):
                self.assert_rejected(lambda f: f.update(schema_version=version),
                                     "schema_version")

    def test_rejects_unknown_parameter_set(self):
        self.assert_rejected(lambda f: f.update(parameterSet="SLH-DSA-SHA2-128x"),
                             "unknown parameterSet")

    def test_rejects_unknown_and_missing_fields(self):
        self.assert_rejected(lambda f: f["keyGen"][0].update(context=""), "unknown fields")
        self.assert_rejected(lambda f: f["sigVer"][0].pop("testPassed"), "missing fields")

    def test_rejects_malformed_hex(self):
        self.assert_rejected(lambda f: f["keyGen"][0].update(skSeed=f["keyGen"][0]["skSeed"] + "f"),
                             "field skSeed has an odd number of characters")
        signature = self.genuine["sigGen"][0]["signature"]
        self.assert_rejected(
            lambda f: f["sigGen"][0].update(signature=signature[:100] + "Z" + signature[101:]),
            "field signature has a character that is not an upper-case hexadecimal digit")
        self.assert_rejected(lambda f: f["keyGen"][0].update(pk=f["keyGen"][0]["pk"].lower()),
                             "field pk has a character that is not an upper-case")

    def test_rejects_non_string_bytes(self):
        self.assert_rejected(lambda f: f["sigVer"][0].update(message=[0]),
                             "field message is list, not str")

    def test_rejects_duplicate_keys(self):
        text = FIXTURE_TEXT.replace('"parameterSet":', '"parameterSet": "SLH-DSA-SHA2-128f",\n'
                                    '  "parameterSet":', 1)
        with self.assertRaises(checker.FixtureError) as caught:
            self.check_text(text)
        self.assertIn("duplicate keys ['parameterSet']", str(caught.exception))

    def test_rejects_byte_order_mark_and_other_encodings(self):
        for raw in (b"\xef\xbb\xbf" + FIXTURE_TEXT.encode(), FIXTURE_TEXT.encode("utf-16")):
            with self.subTest(prefix=raw[:3]):
                self.path.write_bytes(raw)
                with self.assertRaises(checker.FixtureError) as caught:
                    checker.check_fixture(self.path, self.modes)
                self.assertIn("not JSON", str(caught.exception))

    def test_rejects_non_standard_constants(self):
        text = FIXTURE_TEXT.replace('"vsId": 53', '"vsId": NaN', 1)
        self.assertNotEqual(text, FIXTURE_TEXT)
        with self.assertRaises(checker.FixtureError) as caught:
            self.check_text(text)
        self.assertIn("non-standard JSON constant NaN", str(caught.exception))


class CommittedFixtureTests(unittest.TestCase):
    """Every committed fixture, with the committed NOTICE and driver tables."""

    def setUp(self):
        fixtures = sorted(FIXTURE_DIR.glob("*.json"))
        self.assertGreater(len(fixtures), 0)
        self.checked = {
            path.name: checker.check_fixture(path, upstream_modes(json.loads(path.read_text())))
            for path in fixtures
        }
        self.notice = (FIXTURE_DIR / "NOTICE.md").read_text()
        self.driver = DRIVER.read_text()

    def test_notice_and_driver_tables_cover_every_fixture(self):
        self.assertEqual(checker.check_notice(self.notice, self.checked), 5 * len(self.checked))
        checker.check_driver(self.driver, self.checked)

    def test_notice_rejects_non_ascii_digits(self):
        for digits in ("\u0662\u0661", "\uff12\uff11"):
            with self.subTest(digits=digits):
                notice = self.notice.replace("| 21 |", f"| {digits} |", 1)
                self.assertNotEqual(notice, self.notice)
                with self.assertRaises(checker.FixtureError):
                    checker.check_notice(notice, self.checked)
        notice = self.notice.replace("contain 25 ", "contain \uff12\uff15 ", 1)
        self.assertNotEqual(notice, self.notice)
        with self.assertRaises(checker.FixtureError):
            checker.check_notice(notice, self.checked)

    def assert_table_rejected(self, check, text, old, new, message):
        changed = text.replace(old, new, 1)
        self.assertNotEqual(changed, text)
        with self.assertRaises(checker.FixtureError) as caught:
            check(changed, self.checked)
        self.assertIn(message, str(caught.exception))

    def test_notice_rejects_wrong_labels_and_ids(self):
        row = "| [SHA2-128f](vectors-sha2-128f.json) | 21 | 115 | 433 | 174 | 169 |"
        for wrong, message in (
                (row.replace("[SHA2-128f]", "[SHA2-192f]"),
                 "NOTICE row vectors-sha2-128f.json: label"),
                (row.replace("| 21 |", "| 22 |"), "NOTICE row vectors-sha2-128f.json: case IDs"),
                (row.replace("174 | 169", "169 | 174"),
                 "NOTICE row vectors-sha2-128f.json: case IDs")):
            with self.subTest(row=wrong):
                self.assert_table_rejected(checker.check_notice, self.notice, row, wrong, message)

    def test_driver_rejects_wrong_parameter_sets_and_ids(self):
        entry = '(.SLHDSA_SHA2_128f, "vectors-sha2-128f.json", #[21], #[115, 433], #[174, 169])'
        for wrong, message in (
                (entry.replace("SHA2_128f", "SHA2_192f"),
                 "driver entry vectors-sha2-128f.json: parameter set"),
                (entry.replace("#[21]", "#[22]"), "driver entry vectors-sha2-128f.json: case IDs"),
                (entry.replace("#[174, 169]", "#[169, 174]"),
                 "driver entry vectors-sha2-128f.json: case IDs")):
            with self.subTest(entry=wrong):
                self.assert_table_rejected(checker.check_driver, self.driver, entry, wrong,
                                           message)

    def test_driver_rejects_non_ascii_digits(self):
        driver = self.driver.replace("#[21]", "#[\uff12\uff11]", 1)
        self.assertNotEqual(driver, self.driver)
        with self.assertRaises(checker.FixtureError):
            checker.check_driver(driver, self.checked)


class DriverTableTests(unittest.TestCase):
    ENTRY = '(.SLHDSA_SHA2_128f, "vectors-sha2-128f.json", #[21], #[115, 433], #[174, 169])'

    def entries(self, source: str) -> list:
        driver = checker.strip_lean_comments(source)
        return checker.DRIVER_ENTRY.findall(checker.fixture_table(driver))

    def test_reads_the_table(self):
        source = f"def acvpFixtures : List T := [\n  {self.ENTRY}]\n"
        self.assertEqual([entry[1] for entry in self.entries(source)], [FIXTURE])

    def test_ignores_an_entry_between_character_literals(self):
        source = ("def acvpFixtures : List T := [\n"
                  f"  ('\"', 0), -- {self.ENTRY}\n  ('\"', 1)]\n")
        self.assertEqual(self.entries(source), [])

    def test_ignores_an_entry_outside_the_definition(self):
        source = f"def acvpFixtures : List T := []\n\ndef unused : List T := [\n  {self.ENTRY}]\n"
        self.assertEqual(self.entries(source), [])


class DownloadTests(unittest.TestCase):
    URL = "https://example.invalid/prompt.json"

    def download(self, *outcomes):
        """Run `download` against `urlopen` stand-ins that raise or return `outcomes` in turn."""
        with mock.patch.object(fetcher.urllib.request, "urlopen",
                               side_effect=list(outcomes)) as urlopen, \
                mock.patch.object(fetcher.time, "sleep") as sleep, \
                contextlib.redirect_stderr(io.StringIO()):
            try:
                return fetcher.download(self.URL)
            finally:
                self.calls, self.sleeps = urlopen.call_count, sleep.call_count

    def http_error(self, code: int) -> urllib.error.HTTPError:
        return urllib.error.HTTPError(self.URL, code, "status", {}, None)

    def test_client_error_fails_at_the_first_try(self):
        with self.assertRaises(SystemExit) as raised:
            self.download(self.http_error(404), io.BytesIO(b"body"))
        self.assertIn("404", str(raised.exception.code))
        self.assertIn(self.URL, str(raised.exception.code))
        self.assertEqual((self.calls, self.sleeps), (1, 0))

    def test_timeout_and_rate_limit_are_retried(self):
        body = self.download(self.http_error(429), self.http_error(408), io.BytesIO(b"body"))
        self.assertEqual(body, b"body")
        self.assertEqual((self.calls, self.sleeps), (3, 2))

    def test_network_and_server_errors_are_retried(self):
        body = self.download(urllib.error.URLError("unreachable"), self.http_error(503),
                             io.BytesIO(b"body"))
        self.assertEqual(body, b"body")
        self.assertEqual((self.calls, self.sleeps), (3, 2))

    def test_repeated_server_errors_fail_after_the_last_try(self):
        with self.assertRaises(SystemExit):
            self.download(*(self.http_error(502) for _ in range(fetcher.ATTEMPTS)))
        self.assertEqual((self.calls, self.sleeps), (fetcher.ATTEMPTS, fetcher.ATTEMPTS - 1))


if __name__ == "__main__":
    unittest.main()
