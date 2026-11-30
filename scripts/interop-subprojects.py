#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""List the `Interop/` sub-projects and the roots of their axiom sweeps.

A sub-project is a directory `Interop/<Sub>/` holding its own Lake package, `lakefile.toml`. Its
axiom-sweep roots are the `roots` of the libraries its package builds by default
(`defaultTargets`), so they are written once, in the lakefile. CI's `Interop Sub-projects` job
builds and sweeps each sub-project this lists.

  interop-subprojects.py list        the sub-project directory names, as a JSON array
  interop-subprojects.py roots DIR   the sweep roots of the package in DIR, one per line

Run from the repository root (`list`) or from anywhere (`roots`).
"""

import json
import subprocess
import sys
import tomllib
from pathlib import Path


def subprojects(interop: Path) -> list[str]:
    return sorted(path.parent.name for path in interop.glob("*/lakefile.toml"))


def sibling_imports(interop: Path) -> list[str]:
    packages = {}
    for name in subprojects(interop):
        path = (interop / name).resolve()
        packages[path] = tomllib.loads((path / "lakefile.toml").read_text())
    edges = []
    for path, config in packages.items():
        for dep in config.get("require", []):
            directory = dep.get("path")
            source = dep.get("source", {})
            if directory is None and "git" not in dep and source.get("type") == "path":
                directory = source["dir"]
            if directory is not None:
                target = (path / directory).resolve()
                if target in packages and packages[target]["name"] == dep["name"]:
                    edges.append(f"{path.name}/{target.name}")
    return edges


def shares_root_cache(package: Path) -> bool:
    root = package.resolve().parents[1]
    config = tomllib.loads((package / "lakefile.toml").read_text())
    directory = (package / config.get("packagesDir", ".lake/packages")).resolve()
    if directory != root / ".lake/packages":
        return False

    def pins(directory):
        entries = json.loads((directory / "lake-manifest.json").read_text())["packages"]
        return {p["name"]: (p["type"], p.get("url"), p.get("subDir"), p.get("rev"))
                for p in entries}

    inherited = pins(package)
    if ((package / "lean-toolchain").read_text().strip() !=
            (root / "lean-toolchain").read_text().strip() or
            any(inherited.get(name) != pin for name, pin in pins(root).items())):
        raise SystemExit(f"{package}: toolchain or dependencies differ from the shared root cache")
    return True


def sweep_roots(package: Path) -> list[str]:
    config = tomllib.loads((package / "lakefile.toml").read_text())
    libraries = {lib["name"]: lib for lib in config.get("lean_lib", [])}
    defaults = [name for name in config.get("defaultTargets", []) if name in libraries]
    if not defaults:
        raise SystemExit(f"{package}/lakefile.toml: no default `lean_lib` to sweep")
    roots = []
    for name in defaults:
        lib = libraries[name]
        declared = lib.get("roots", [name])
        if not declared or any(glob not in declared for glob in lib.get("globs", [])):
            raise SystemExit(f"{package}/lakefile.toml: list every default proof module "
                             f"of {name} as a sweep root")
        roots.extend(declared)
    return roots


def main(args: list[str]) -> int:
    if args == ["list"]:
        print(json.dumps(subprojects(Path("Interop"))))
    elif args == ["check-imports"]:
        return subprocess.run(["lean", "--run", "scripts/CheckImports.lean", "--interop",
                               *sibling_imports(Path("Interop"))]).returncode
    elif len(args) == 2 and args[0] == "shared-cache":
        print(str(shares_root_cache(Path(args[1]))).lower())
    elif len(args) == 2 and args[0] == "roots":
        print("\n".join(sweep_roots(Path(args[1]))))
    else:
        print("usage: interop-subprojects.py list | roots DIR | shared-cache DIR | check-imports", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
