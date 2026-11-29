#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check every byte-model fixture against a local copy of the pinned NIST ACVP corpus.

Pass the corpus's gen-val/json-files directory as the only argument. The check uses no network.

Coverage. The fixture set is every `.json` file in `HashSigTest/SLHDSA/ByteModelVectors`. That
directory holds only fixtures and `NOTICE.md`. Each fixture must have exactly one row in the
NOTICE table and exactly one `checkAcvp` call in `HashSigTest/SLHDSA/ByteModel.lean`, with the
same parameter set and test-case IDs. The NOTICE's fixture and record counts must match.

Records. Each source file's SHA-256 digest must equal the pinned digest. Each fixture must cite
the pinned revision and exactly the pinned digests. Each record must equal the upstream test
case it names, with prompt and expected-result fields merged:
`vsId`, `tgId`, the test's fields, `deterministic` for signing, and optionally the group's
`signatureInterface`. An internal-interface test may carry only an empty `context`, which the
record omits. Groups must match the fixture's parameter set, and signing and verification groups
must use the internal interface without prehashing.

Selection. Key generation is the first case of its group. The deterministic and hedged signing
cases each have a shortest message in their group. Verification is an accepted case followed by
a rejected case whose signature has the full FIPS 205 length; except in `vectors.json`, whose
selection names its two verification cases, these are the first such cases of their group.
"""

import hashlib
import json
from pathlib import Path
import re
import sys

REPOSITORY = "https://github.com/usnistgov/ACVP-Server"
COMMIT = "975de31eb83d87039ec88934fdc47d8c312b892d"
RELEASE = "v1.1.0.43"
SOURCE_PREFIX = "gen-val/json-files/"
SOURCES = {
    "gen-val/json-files/SLH-DSA-keyGen-FIPS205/prompt.json":
        "bce170976f257ee3dfc8c54ea46722ccb553539847daa6d8048f0216cc28b51c",
    "gen-val/json-files/SLH-DSA-keyGen-FIPS205/expectedResults.json":
        "f35f74b6676d6b369c87e88c36698f28c14d5929d31e507d910288c69258afee",
    "gen-val/json-files/SLH-DSA-sigGen-FIPS205/prompt.json":
        "afa673eacdf0aec53512a159159b7632684adfcd0d88f8640a7f6f5796aacdc8",
    "gen-val/json-files/SLH-DSA-sigGen-FIPS205/expectedResults.json":
        "71e8e0f7e4b0cfd1747314299204d9d4d50968d200a4ae873921eaa7aabeaad1",
    "gen-val/json-files/SLH-DSA-sigVer-FIPS205/prompt.json":
        "4e7beb1233e47baa0acdd36417c66c45811aa40a4e32ffdb1a35d93b13b289fb",
    "gen-val/json-files/SLH-DSA-sigVer-FIPS205/expectedResults.json":
        "259f5e2a0665de0adc0fefa45b5db3a2a6ed13c3c44d14bdaf64a80aee12c687",
}
# FIPS 205 Table 2 signature lengths in bytes, by security level and variant.
SIGNATURE_BYTES = {
    "128s": 7856, "128f": 17088, "192s": 16224, "192f": 35664, "256s": 29792, "256f": 49856,
}
ROOT_KEYS = {
    "schema_version", "classification", "source", "selection", "parameterSet",
    "keyGen", "sigGen", "sigVer",
}
# Fixtures whose verification cases are named individually rather than chosen as the first
# accepted and first full-length rejected case of their group.
NAMED_VERIFICATION_CASES = {"vectors.json"}
COUNT_WORDS = {
    1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight",
    9: "nine", 10: "ten", 11: "eleven", 12: "twelve",
}
NOTICE_ROW = re.compile(
    r"^\| \[([^\]]+)\]\(([^)]+)\) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", re.M)
NOTICE_COUNT = re.compile(r"The (\w+) fixtures contain (\d+) SLH-DSA test records")
DRIVER_CALL = re.compile(
    r'checkAcvp \.(SLHDSA_\w+) "([^"]+)" #\[([\d, ]*)\] #\[([\d, ]*)\] #\[([\d, ]*)\]')


class FixtureError(ValueError):
    """A fixture, its NOTICE row or its driver call disagrees with the pinned corpus."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise FixtureError(message)


def ids(text: str) -> list[int]:
    return [int(part) for part in text.split(",") if part.strip()]


def load_sources(source_dir: Path) -> dict[str, dict]:
    sources = {}
    for relative, expected_hash in SOURCES.items():
        raw = (source_dir / relative.removeprefix(SOURCE_PREFIX)).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected_hash,
                f"source hash mismatch: {relative}")
        sources[relative] = json.loads(raw)
    return sources


class Mode:
    """The prompt and expected results of one ACVP mode, indexed by group and case."""

    def __init__(self, sources: dict[str, dict], mode: str) -> None:
        prefix = f"{SOURCE_PREFIX}SLH-DSA-{mode}-FIPS205/"
        self.prompt = sources[prefix + "prompt.json"]
        self.expected = sources[prefix + "expectedResults.json"]
        require(self.prompt["vsId"] == self.expected["vsId"], f"{mode}: vector-set mismatch")
        self.groups = {group["tgId"]: group for group in self.prompt["testGroups"]}
        self.results = {
            (group["tgId"], test["tcId"]): test
            for group in self.expected["testGroups"] for test in group["tests"]
        }

    def upstream(self, label: str, record: dict) -> tuple[dict, dict, dict]:
        """The group, test and merged upstream record that a fixture record names."""
        group_id, case_id = record["tgId"], record["tcId"]
        require(group_id in self.groups, f"{label}: unknown test group {group_id}")
        group = self.groups[group_id]
        tests = [test for test in group["tests"] if test["tcId"] == case_id]
        require(len(tests) == 1 and (group_id, case_id) in self.results,
                f"{label}: test case {case_id} is not in group {group_id}")
        merged = {"vsId": self.prompt["vsId"], "tgId": group_id}
        merged.update(tests[0])
        merged.update(self.results[group_id, case_id])
        return group, tests[0], merged


def check_fixture(path: Path, modes: dict[str, Mode]) -> dict:
    """Check one fixture and return its parameter set and test-case IDs by role."""
    root = json.loads(path.read_text())
    name = path.name
    require(set(root) == ROOT_KEYS, f"{name}: top-level fields {sorted(root)}")
    require(root["source"] == {
        "repository": REPOSITORY, "commit": COMMIT, "release": RELEASE, "files": SOURCES,
    }, f"{name}: source block differs from the pinned revision and digests")
    parameter_set = root["parameterSet"]
    full_length = 2 * SIGNATURE_BYTES[parameter_set[-4:]]
    for mode_name, mode in modes.items():
        for record in root[mode_name]:
            label = f"{name}: {mode_name} {record.get('tcId')}"
            group, test, merged = mode.upstream(label, record)
            require(group["parameterSet"] == parameter_set, f"{label}: parameter set")
            if mode_name != "keyGen":
                require(group["signatureInterface"] == "internal" and "preHash" not in group,
                        f"{label}: not the internal interface")
                require(merged.pop("context", "") == "", f"{label}: nonempty context")
                if "signatureInterface" in record:
                    merged["signatureInterface"] = group["signatureInterface"]
            if mode_name == "sigGen":
                merged["deterministic"] = group["deterministic"]
            differing = sorted(key for key in set(record) | set(merged)
                               if key not in record or key not in merged
                               or record[key] != merged[key])
            require(differing == [], f"{label}: differs from the upstream record in {differing}")
            if mode_name == "keyGen":
                require(test is group["tests"][0], f"{label}: not the first case of its group")
            if mode_name == "sigGen":
                shortest = min(len(other["message"]) for other in group["tests"])
                require(len(test["message"]) == shortest, f"{label}: not a shortest message")
    key_gen, sig_gen, sig_ver = root["keyGen"], root["sigGen"], root["sigVer"]
    require(len(key_gen) == 1, f"{name}: one keyGen record")
    require([r["deterministic"] for r in sig_gen] == [True, False],
            f"{name}: sigGen is one deterministic then one hedged record")
    require([r["testPassed"] for r in sig_ver] == [True, False],
            f"{name}: sigVer is one accepted then one rejected record")
    require(len(sig_ver[1]["signature"]) == full_length,
            f"{name}: rejected signature is not of full length")
    if name not in NAMED_VERIFICATION_CASES:
        mode = modes["sigVer"]
        group_id = sig_ver[0]["tgId"]
        require(sig_ver[1]["tgId"] == group_id, f"{name}: sigVer cases from different groups")
        cases = [(test, mode.results[group_id, test["tcId"]]["testPassed"])
                 for test in mode.groups[group_id]["tests"]]
        first_accepted = next(test["tcId"] for test, passed in cases if passed)
        first_rejected = next(test["tcId"] for test, passed in cases
                              if not passed and len(test["signature"]) == full_length)
        require([r["tcId"] for r in sig_ver] == [first_accepted, first_rejected],
                f"{name}: sigVer cases are not the first accepted and full-length rejected")
    return {
        "parameterSet": parameter_set,
        "ids": [r["tcId"] for r in key_gen + sig_gen + sig_ver],
        "records": len(key_gen) + len(sig_gen) + len(sig_ver),
    }


def check(source_dir: Path) -> None:
    repo = Path(__file__).resolve().parents[1]
    fixture_dir = repo / "HashSigTest/SLHDSA/ByteModelVectors"
    entries = {entry.name for entry in fixture_dir.iterdir()}
    fixtures = sorted(name for name in entries if name.endswith(".json"))
    require(fixtures != [], "no fixtures found")
    require(entries == set(fixtures) | {"NOTICE.md"},
            f"unexpected files: {sorted(entries - set(fixtures) - {'NOTICE.md'})}")

    sources = load_sources(source_dir)
    modes = {mode: Mode(sources, mode) for mode in ("keyGen", "sigGen", "sigVer")}
    checked = {name: check_fixture(fixture_dir / name, modes) for name in fixtures}

    notice = (fixture_dir / "NOTICE.md").read_text()
    rows = NOTICE_ROW.findall(notice)
    require(sorted(row[1] for row in rows) == fixtures,
            f"NOTICE table lists {sorted(row[1] for row in rows)}, directory has {fixtures}")
    for label, name, *row_ids in rows:
        fixture = checked[name]
        require(f"SLH-DSA-{label}" == fixture["parameterSet"], f"NOTICE row {name}: label")
        require([int(i) for i in row_ids] == fixture["ids"], f"NOTICE row {name}: case IDs")
    total = sum(fixture["records"] for fixture in checked.values())
    counts = NOTICE_COUNT.findall(notice)
    require(counts == [(COUNT_WORDS.get(len(fixtures), str(len(fixtures))), str(total))],
            f"NOTICE counts {counts}, expected {len(fixtures)} fixtures and {total} records")

    driver = (repo / "HashSigTest/SLHDSA/ByteModel.lean").read_text()
    calls = DRIVER_CALL.findall(driver)
    require(sorted(call[1] for call in calls) == fixtures,
            f"driver runs {sorted(call[1] for call in calls)}, directory has {fixtures}")
    for constructor, name, key_ids, sign_ids, verify_ids in calls:
        fixture = checked[name]
        require(constructor.replace("_", "-").replace("SLHDSA", "SLH-DSA")
                == fixture["parameterSet"], f"driver call {name}: parameter set")
        require(ids(key_ids) + ids(sign_ids) + ids(verify_ids) == fixture["ids"],
                f"driver call {name}: case IDs")

    for name in fixtures:
        print(f"{name}: {checked[name]['parameterSet']}, {checked[name]['records']} records "
              "match the pinned source")
    print(f"{len(fixtures)} fixtures, {total} records: NOTICE table and driver calls cover each "
          "fixture PASS")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check-slh-dsa-byte-vectors.py CORPUS_JSON_DIRECTORY")
    try:
        check(Path(sys.argv[1]))
    except FixtureError as error:
        raise SystemExit(f"FAIL: {error}")
