#!/usr/bin/env python3
"""Check that the nested lockfile agrees with the root package's pins (Python 3.11+)."""

import json
from pathlib import Path
import re
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[1]
FOXGLOVE = "https://github.com/NethermindEth/Foxglove"
FIELDS = ("type", "url", "subDir", "rev")


def packages(manifest):
    return {p["name"].strip("«»"): p for p in json.loads(manifest.read_text())["packages"]}


def check(root=ROOT):
    """Read only tracked files, so no package needs fetching."""
    core, ours = packages(root.parent / "lake-manifest.json"), packages(root / "lake-manifest.json")
    declared = {r["name"]: r for r in tomllib.loads((root / "lakefile.toml").read_text())["require"]}
    errors = []
    toolchain = (root / "lean-toolchain").read_text().strip()
    if toolchain != (root.parent / "lean-toolchain").read_text().strip():
        errors.append("lean-toolchain differs from the root package")

    foxglove, rev = ours.get("foxglove", {}), declared.get("foxglove", {}).get("rev", "")
    if not re.fullmatch("[0-9a-f]{40}", rev) or rev != foxglove.get("rev"):
        errors.append("foxglove requires one full revision shared by lakefile and manifest")
    if (declared.get("foxglove", {}).get("git") != FOXGLOVE or foxglove.get("type") != "git"
            or foxglove.get("url") != FOXGLOVE or foxglove.get("subDir") is not None):
        errors.append("foxglove must resolve from the canonical Foxglove repository")
    vcvio = ours.get("VCVio", {})
    if declared.get("VCVio", {}).get("path") != ".." or (vcvio.get("type"), vcvio.get("dir")) != ("path", ".."):
        errors.append("VCVio must resolve from the enclosing checkout")

    # VCVio comes by path, so every package it resolves is shared with this lockfile.
    for name, package in core.items():
        if name not in ours:
            errors.append(f"{name} is missing from the nested lockfile")
        elif any(package.get(k) != ours[name].get(k) for k in FIELDS):
            errors.append(f"{name} must match the root lockfile at {package.get('rev')}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"VCVioFoxglove agrees with the root lockfile on {len(core)} packages and {toolchain}, "
          f"with Foxglove {rev[:12]}")


if __name__ == "__main__":
    check()
