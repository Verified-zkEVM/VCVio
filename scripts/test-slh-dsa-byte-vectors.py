#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Fixtures for `check-slh-dsa-byte-vectors.py` that need no NIST corpus.

Each test checks one committed fixture against an upstream stand-in built from that fixture's own
records, so the genuine fixture passes and every malformed variant must fail: a wrong JSON type, an
unsupported schema version or parameter set, an unknown or missing field, malformed hexadecimal
bytes, duplicate keys and non-standard constants. The driver-table tests check that an entry in a
comment or outside the `acvpFixtures` definition is not read.
"""

import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("byte_vectors",
                                              HERE / "check-slh-dsa-byte-vectors.py")
checker = importlib.util.module_from_spec(spec)
sys.modules["byte_vectors"] = checker
spec.loader.exec_module(checker)

FIXTURE = "vectors-sha2-128f.json"
FIXTURE_TEXT = (HERE.parent / "HashSigTest/SLHDSA/ByteModelVectors" / FIXTURE).read_text()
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
            "field signature has a character that is not a hexadecimal digit")

    def test_rejects_non_string_bytes(self):
        self.assert_rejected(lambda f: f["sigVer"][0].update(message=[0]),
                             "field message is list, not str")

    def test_rejects_duplicate_keys(self):
        text = FIXTURE_TEXT.replace('"parameterSet":', '"parameterSet": "SLH-DSA-SHA2-128f",\n'
                                    '  "parameterSet":', 1)
        with self.assertRaises(checker.FixtureError) as caught:
            self.check_text(text)
        self.assertIn("duplicate keys ['parameterSet']", str(caught.exception))

    def test_rejects_non_standard_constants(self):
        text = FIXTURE_TEXT.replace('"vsId": 53', '"vsId": NaN', 1)
        self.assertNotEqual(text, FIXTURE_TEXT)
        with self.assertRaises(checker.FixtureError) as caught:
            self.check_text(text)
        self.assertIn("non-standard JSON constant NaN", str(caught.exception))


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


if __name__ == "__main__":
    unittest.main()
