#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Replay the pinned SLH-DSA corpus with the compiled Lean byte-model tests.

Build slhdsa_byte_model_tests first. The source directory is the output of
fetch-slh-dsa-acvp-corpus.py. Split slow parameter sets across workers.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("byte_vectors", HERE / "check-slh-dsa-byte-vectors.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


def records(directory: Path) -> dict[str, list[dict]]:
    sources = checker.load_sources(directory)
    sets = {name: [] for name in checker.PARAMETER_SETS}
    for name in ("keyGen", "sigGen", "sigVer"):
        mode = checker.Mode(sources, name)
        seen = set()
        for group in mode.prompt["testGroups"]:
            interface = group.get("signatureInterface", "internal")
            if interface == "external":
                interface = group["preHash"]
            for test in group["tests"]:
                case = group["tgId"], test["tcId"]
                checker.require(case not in seen, f"duplicate {name} case {case}")
                seen.add(case)
                _, _, record = mode.upstream(name, {"tgId": case[0], "tcId": case[1]})
                if name == "sigGen":
                    record["deterministic"] = group["deterministic"]
                sets[group["parameterSet"]].append(dict(record, mode=name, interface=interface))
        checker.require(seen == mode.results.keys(), f"{name} case mismatch")
    for name, rows in sets.items():
        checker.require(len(rows) == 104, f"{name} expected 104 records, got {len(rows)}")
    return sets


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--set", choices=sorted(checker.PARAMETER_SETS), action="append")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    sets = records(args.directory)
    names = args.set or sorted(sets)

    def run(batch: tuple[str, list[dict]]) -> int:
        name, rows = batch
        executable = HERE.parent / ".lake/build/bin/slhdsa_byte_model_tests"
        subprocess.run([executable, "--corpus", name, str(len(rows))],
                       input="".join(json.dumps(row) + "\n" for row in rows),
                       text=True, check=True)
        return len(rows)

    if args.jobs < 1:
        parser.error("--jobs must be positive")
    batches = []
    for name in names:
        # Striding distributes the contiguous (expensive) signing cases across workers.
        parts = min(args.jobs, 52) if name.endswith("s") else 1
        batches.extend((name, sets[name][i::parts]) for i in range(parts))
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        count = sum(workers.map(run, batches))
    print(f"PASS {count} NIST ACVP records across {len(names)} parameter sets")


if __name__ == "__main__":
    main()
