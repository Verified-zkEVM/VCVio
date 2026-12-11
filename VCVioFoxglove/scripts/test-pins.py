"""Run the lockfile-agreement fixtures without downloading Lake packages."""

import json
from pathlib import Path
import runpy
import tempfile
import unittest


PINS = runpy.run_path(str(Path(__file__).with_name("check-pins.py")))


class FoxglovePins(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.package = self.root / "VCVioFoxglove"
        self.package.mkdir()
        source = PINS["ROOT"]
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            (self.package / name).write_bytes((source / name).read_bytes())
        for name in ("lake-manifest.json", "lean-toolchain"):
            (self.root / name).write_bytes((source.parent / name).read_bytes())

    def fails(self, message):
        with self.assertRaisesRegex(SystemExit, message):
            PINS["check"](self.package)

    def edit(self, manifest, name, **fields):
        contents = json.loads(manifest.read_text())
        entry = next(p for p in contents["packages"] if p["name"].strip("«»") == name)
        for field, value in fields.items():
            if value is None:
                entry.pop(field, None)
            else:
                entry[field] = value
        manifest.write_text(json.dumps(contents))

    def test_tracked_files_agree(self):
        PINS["check"](self.package)

    def test_toolchain(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
        self.fails("lean-toolchain differs")

    def test_shared_packages(self):
        locks = [self.root / "lake-manifest.json", self.package / "lake-manifest.json"]
        originals = [lock.read_text() for lock in locks]

        def restore():
            for lock, original in zip(locks, originals):
                lock.write_text(original)

        shared = PINS["packages"](locks[0])
        self.assertLessEqual({"PolyFun", "mathlib", "cslib", "batteries", "aesop", "Qq"},
                             set(shared))
        for name in shared:
            for lock in locks:
                with self.subTest(name=name, lock=lock.parent.name):
                    restore()
                    self.edit(lock, name, rev="1" * 40)
                    self.fails(f"{name} must match the root lockfile")
        for field, value in (("url", "https://example.org/PolyFun"), ("subDir", "PolyFun")):
            with self.subTest(field=field):
                restore()
                self.edit(locks[1], "PolyFun", **{field: value})
                self.fails("PolyFun must match the root lockfile")

    def test_package_missing_from_nested_lockfile(self):
        manifest = json.loads((self.root / "lake-manifest.json").read_text())
        manifest["packages"].append({"name": "newcomer", "type": "git", "rev": "2" * 40})
        (self.root / "lake-manifest.json").write_text(json.dumps(manifest))
        self.fails("newcomer is missing from the nested lockfile")

    def test_foxglove_revision(self):
        config = self.package / "lakefile.toml"
        original = config.read_text()
        rev = PINS["packages"](self.package / "lake-manifest.json")["foxglove"]["rev"]
        self.assertIn(f'rev = "{rev}"', original)
        for requirement in ("main", rev[:12], "1" * 40):
            with self.subTest(requirement=requirement):
                config.write_text(original.replace(rev, requirement))
                self.fails("foxglove requires one full revision")
        config.write_text(original)
        self.edit(self.package / "lake-manifest.json", "foxglove", rev="1" * 40)
        self.fails("foxglove requires one full revision")

    def test_foxglove_and_vcvio_locations(self):
        config, lock = self.package / "lakefile.toml", self.package / "lake-manifest.json"
        upstream, other = PINS["FOXGLOVE"], "https://example.org/Foxglove"
        config.write_text(config.read_text().replace(upstream, other))
        lock.write_text(lock.read_text().replace(upstream, other))
        self.fails("canonical Foxglove repository")
        self.edit(lock, "VCVio", dir="../../VCVio")
        self.fails("VCVio must resolve from the enclosing checkout")


if __name__ == "__main__":
    unittest.main()
