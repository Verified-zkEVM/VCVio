#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check every byte-model fixture against a local copy of the pinned NIST ACVP corpus.

Pass the corpus's gen-val/json-files directory as the only argument. The check uses no network.

Coverage. The fixture set is every `.json` file in `HashSigTest/SLHDSA/ByteModelVectors`. That
directory holds only fixtures and `NOTICE.md`. Each fixture must have exactly one row in the NOTICE
table and exactly one entry in the `acvpFixtures` table of `HashSigTest/SLHDSA/ByteModel.lean`,
read inside that definition with Lean comments removed, with the same parameter set and test-case
IDs, written in ASCII digits. The NOTICE's fixture and record counts must match. The executable
itself also fails unless `acvpFixtures` lists each `.json` file of the directory exactly once.

Types. Fixtures are strict JSON in UTF-8: a byte-order mark, another encoding, duplicate object
keys and the non-standard constants `NaN`, `Infinity` and `-Infinity` are errors. `schema_version`
must be the integer `SCHEMA_VERSION`, and `parameterSet` one of the twelve FIPS 205 parameter sets.
Each record may carry only the fields of its mode, each of its exact JSON type: IDs are integers
(not booleans or floats), `deterministic` and `testPassed` are booleans, and byte fields are
strings of an even number of upper-case hexadecimal digits, as upstream writes them. Every
comparison with the pinned source and with the expected constants also compares JSON types, so `1`
does not equal `true` and `21.0` does not equal `21`.

Records. Each source file's SHA-256 digest must equal the pinned digest. Each fixture must cite
the pinned revision and exactly the pinned digests. Each record must equal the upstream test
case it names, with prompt and expected-result fields merged:
`vsId`, `tgId`, the test's fields, `deterministic` for signing, and optionally the group's
`signatureInterface`. An internal-interface test may carry only an empty `context`, which the
record omits. Groups must match the fixture's parameter set, and signing and verification groups
must use the internal interface without prehashing.

Each fixture's `classification` must equal `CLASSIFICATION`. Its `selection` must state the rule
below with its parameter set or, for a fixture whose verification cases are named, the case IDs it
holds.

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
SCHEMA_VERSION = 1
PARAMETER_SETS = {
    f"SLH-DSA-{family}-{level}{variant}"
    for family in ("SHA2", "SHAKE") for level in (128, 192, 256) for variant in "sf"
}
ROOT_KEYS = {
    "schema_version", "classification", "source", "selection", "parameterSet",
    "keyGen", "sigGen", "sigVer",
}
# The fields each record of a mode may carry, with their JSON types. `HEX` marks a byte string.
HEX = "hex"
COMMON_FIELDS = {"vsId": int, "tgId": int, "tcId": int}
RECORD_FIELDS = {
    "keyGen": COMMON_FIELDS | {
        "skSeed": HEX, "skPrf": HEX, "pkSeed": HEX, "pk": HEX, "sk": HEX,
    },
    "sigGen": COMMON_FIELDS | {
        "deterministic": bool, "sk": HEX, "message": HEX, "additionalRandomness": HEX,
        "signature": HEX, "signatureInterface": str,
    },
    "sigVer": COMMON_FIELDS | {
        "testPassed": bool, "pk": HEX, "message": HEX, "signature": HEX,
        "signatureInterface": str,
    },
}
OPTIONAL_FIELDS = {"additionalRandomness", "signatureInterface"}
HEX_DIGITS = re.compile(r"[0-9A-F]*")
# Fixtures whose verification cases are named individually rather than chosen as the first
# accepted and first full-length rejected case of their group.
NAMED_VERIFICATION_CASES = {"vectors.json"}
COUNT_WORDS = {
    1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight",
    9: "nine", 10: "ten", 11: "eleven", 12: "twelve",
}
NOTICE_ROW = re.compile(
    r"^\| \[([^\]]+)\]\(([^)]+)\) \| ([0-9]+) \| ([0-9]+) \| ([0-9]+) \| ([0-9]+) \| ([0-9]+) \|$",
    re.M)
NOTICE_COUNT = re.compile(r"The ([a-z]+|[0-9]+) fixtures contain ([0-9]+) SLH-DSA test records")
DRIVER_ENTRY = re.compile(
    r'\(\.(SLHDSA_[A-Za-z0-9_]+), "([^"]+)", #\[([0-9, ]*)\], #\[([0-9, ]*)\], #\[([0-9, ]*)\]\)')
CLASSIFICATION = ("exact projection of selected NIST ACVP-Server SLH-DSA sample records; "
                  "conformance evidence only, not a validation certificate")


def rule_selection(parameter_set: str) -> str:
    """The `selection` string of a fixture chosen by the selection rule."""
    return (f"{parameter_set}; internal signature interface; first keyGen; shortest "
            "deterministic and hedged sigGen; first valid and full-length invalid sigVer")


def named_selection(parameter_set: str, case_ids: list[int], signature_bytes: int) -> str:
    """The `selection` string of a fixture whose case IDs are named."""
    key, deterministic, hedged, accepted, rejected = case_ids
    return (f"parameter set {parameter_set}; signatureInterface internal; keyGen tcId {key}; "
            f"sigGen tcId {deterministic} (deterministic) and {hedged} (hedged), the shortest "
            f"message of each group; sigVer tcId {accepted} (testPassed true) and {rejected} "
            f"(testPassed false, signature of the full {signature_bytes}-byte length)")


LEAN_CHAR = re.compile(r"'(?:\\.|[^\\'\n])'")


def strip_lean_comments(text: str) -> str:
    """Lean source with `--` line comments and nested `/- ... -/` block comments removed.

    String and character literals are kept whole, so comment markers or quotes inside them do not
    start a comment or a string. A quote that follows an identifier character is a prime, not a
    character literal.
    """
    out, i, depth, in_string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        char = None if depth or in_string else LEAN_CHAR.match(text, i)
        if char and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            out.append(char.group())
            i = char.end()
        elif depth:
            if pair == "/-":
                depth, i = depth + 1, i + 2
            elif pair == "-/":
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif in_string:
            out.append(text[i:i + 2] if text[i] == "\\" else text[i])
            in_string = text[i] != '"'
            i += 2 if text[i] == "\\" else 1
        elif pair == "/-":
            depth, i = 1, i + 2
        elif pair == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            in_string = text[i] == '"'
            out.append(text[i])
            i += 1
    require(depth == 0 and not in_string, "driver: unterminated comment or string")
    return "".join(out)


class FixtureError(ValueError):
    """A fixture, its NOTICE row or its `acvpFixtures` entry disagrees with the pinned corpus."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise FixtureError(message)


def same_json(left: object, right: object) -> bool:
    """JSON equality that also compares types: `true` is not `1`, and `21.0` is not `21`."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(same_json(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(map(same_json, left, right))
    return left == right


def reject_constant(name: str) -> None:
    raise FixtureError(f"non-standard JSON constant {name}")


def load_json(raw: bytes, label: str) -> object:
    """Strict JSON in UTF-8: a byte-order mark, another encoding, a duplicate object key or
    `NaN`/`Infinity` is an error."""
    def unique_object(pairs: list[tuple[str, object]]) -> dict:
        keys = [key for key, _ in pairs]
        duplicates = sorted({key for key in keys if keys.count(key) > 1})
        require(duplicates == [], f"duplicate keys {duplicates}")
        return dict(pairs)
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_constant=reject_constant)
    except FixtureError as error:
        raise FixtureError(f"{label}: {error}") from None
    except ValueError as error:
        raise FixtureError(f"{label}: not JSON: {error}") from None


def check_record_types(label: str, mode_name: str, record: object) -> None:
    """A record carries only its mode's fields, each of its exact JSON type."""
    require(type(record) is dict, f"{label}: not a JSON object")
    fields = RECORD_FIELDS[mode_name]
    unknown = sorted(set(record) - set(fields))
    require(unknown == [], f"{label}: unknown fields {unknown}")
    missing = sorted(set(fields) - OPTIONAL_FIELDS - set(record))
    require(missing == [], f"{label}: missing fields {missing}")
    for key, value in record.items():
        expected = str if fields[key] == HEX else fields[key]
        require(type(value) is expected,
                f"{label}: field {key} is {type(value).__name__}, not {expected.__name__}")
        if fields[key] == HEX:
            require(len(value) % 2 == 0, f"{label}: field {key} has an odd number of characters")
            require(HEX_DIGITS.fullmatch(value) is not None,
                    f"{label}: field {key} has a character that is not an upper-case "
                    "hexadecimal digit")


def check_root_types(name: str, root: object) -> None:
    """The fixture's top level has exactly the supported fields, version and parameter set."""
    require(type(root) is dict, f"{name}: not a JSON object")
    require(set(root) == ROOT_KEYS, f"{name}: top-level fields {sorted(root)}")
    require(same_json(root["schema_version"], SCHEMA_VERSION),
            f"{name}: schema_version {root['schema_version']!r}, supported {SCHEMA_VERSION}")
    require(type(root["parameterSet"]) is str and root["parameterSet"] in PARAMETER_SETS,
            f"{name}: unknown parameterSet {root['parameterSet']!r}")
    for mode_name in RECORD_FIELDS:
        require(type(root[mode_name]) is list, f"{name}: {mode_name} is not a JSON array")
        for index, record in enumerate(root[mode_name]):
            case = record.get("tcId") if type(record) is dict else None
            check_record_types(f"{name}: {mode_name} record {index} (tcId {case!r})", mode_name,
                               record)


def ids(text: str) -> list[int]:
    return [int(part) for part in text.split(",") if part.strip()]


def load_sources(source_dir: Path) -> dict[str, dict]:
    sources = {}
    for relative, expected_hash in SOURCES.items():
        raw = (source_dir / relative.removeprefix(SOURCE_PREFIX)).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected_hash,
                f"source hash mismatch: {relative}")
        sources[relative] = load_json(raw, relative)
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
    name = path.name
    root = load_json(path.read_bytes(), name)
    check_root_types(name, root)
    require(same_json(root["classification"], CLASSIFICATION), f"{name}: classification")
    require(same_json(root["source"], {
        "repository": REPOSITORY, "commit": COMMIT, "release": RELEASE, "files": SOURCES,
    }), f"{name}: source block differs from the pinned revision and digests")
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
                               or not same_json(record[key], merged[key]))
            require(differing == [], f"{label}: differs from the upstream record in {differing}")
            if mode_name == "keyGen":
                require(test is group["tests"][0], f"{label}: not the first case of its group")
            if mode_name == "sigGen":
                shortest = min(len(other["message"]) for other in group["tests"])
                require(len(test["message"]) == shortest, f"{label}: not a shortest message")
    key_gen, sig_gen, sig_ver = root["keyGen"], root["sigGen"], root["sigVer"]
    require(len(key_gen) == 1, f"{name}: one keyGen record")
    require(same_json([r["deterministic"] for r in sig_gen], [True, False]),
            f"{name}: sigGen is one deterministic then one hedged record")
    require(same_json([r["testPassed"] for r in sig_ver], [True, False]),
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
    case_ids = [r["tcId"] for r in key_gen + sig_gen + sig_ver]
    expected_selection = (
        named_selection(parameter_set, case_ids, full_length // 2)
        if name in NAMED_VERIFICATION_CASES else rule_selection(parameter_set))
    require(same_json(root["selection"], expected_selection), f"{name}: selection")
    return {
        "parameterSet": parameter_set,
        "ids": [r["tcId"] for r in key_gen + sig_gen + sig_ver],
        "records": len(key_gen) + len(sig_gen) + len(sig_ver),
    }


def fixture_table(driver: str) -> str:
    """The `acvpFixtures` definition of comment-free driver source: its first line and the
    indented lines after it, up to the next line that starts in the first column."""
    starts = [m.start() for m in re.finditer(r"^def acvpFixtures\b", driver, re.M)]
    require(len(starts) == 1, f"driver: {len(starts)} definitions of acvpFixtures")
    lines = driver[starts[0]:].split("\n")
    body = [lines[0]]
    for line in lines[1:]:
        if line[:1] and not line[:1].isspace():
            break
        body.append(line)
    return "\n".join(body)


def check_notice(notice: str, checked: dict[str, dict]) -> int:
    """The NOTICE table has one row per checked fixture with its parameter set and case IDs, and
    states the fixture and record counts. Returns the record count."""
    fixtures = sorted(checked)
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
    return total


def check_driver(source: str, checked: dict[str, dict]) -> None:
    """The driver's `acvpFixtures` table has one entry per checked fixture with its parameter set
    and case IDs."""
    fixtures = sorted(checked)
    entries = DRIVER_ENTRY.findall(fixture_table(strip_lean_comments(source)))
    require(sorted(entry[1] for entry in entries) == fixtures,
            f"driver table lists {sorted(entry[1] for entry in entries)}, directory has {fixtures}")
    for constructor, name, key_ids, sign_ids, verify_ids in entries:
        fixture = checked[name]
        require(constructor.replace("_", "-").replace("SLHDSA", "SLH-DSA")
                == fixture["parameterSet"], f"driver entry {name}: parameter set")
        require(ids(key_ids) + ids(sign_ids) + ids(verify_ids) == fixture["ids"],
                f"driver entry {name}: case IDs")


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

    total = check_notice((fixture_dir / "NOTICE.md").read_text(), checked)
    check_driver((repo / "HashSigTest/SLHDSA/ByteModel.lean").read_text(), checked)

    for name in fixtures:
        print(f"{name}: {checked[name]['parameterSet']}, {checked[name]['records']} records "
              "match the pinned source")
    print(f"{len(fixtures)} fixtures, {total} records: NOTICE table and driver table cover each "
          "fixture PASS")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check-slh-dsa-byte-vectors.py CORPUS_JSON_DIRECTORY")
    try:
        check(Path(sys.argv[1]))
    except FixtureError as error:
        raise SystemExit(f"FAIL: {error}")
