#!/usr/bin/env bash

# Execute falsifiable fixtures for the kernel-level axiom sweep.
#
# Ported from PolyFun's `scripts/test-axiomsweep.sh`; both repositories hold the same
# zero-debt policy: any `sorryAx` or non-standard axiom fails `--check`, with no baseline or
# allowlist.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

FIXTURE_TMP="$(mktemp -d "${TMPDIR:-/tmp}/vcvio-axiomsweep.XXXXXX")"
trap 'rm -rf -- "$FIXTURE_TMP"' EXIT

expect_status() {
  local expected="$1"
  local label="$2"
  shift 2
  local log="$FIXTURE_TMP/${label}.log"
  local actual=0
  "$@" >"$log" 2>&1 || actual=$?
  if [[ "$actual" -ne "$expected" ]]; then
    echo "ERROR: $label returned $actual; expected $expected" >&2
    sed -n '1,160p' "$log" >&2
    return 1
  fi
}

# expect_warnings LABEL WARNING...: the log of `expect_status` run LABEL holds exactly these
# warnings, once each. The fixtures' deliberate `sorry` warnings are checked here rather than
# printed, so a warning in the output of this script is always a regression.
expect_warnings() {
  local log="$FIXTURE_TMP/${1}.log"
  shift
  local expected="" actual
  if (($#)); then
    expected="$(printf 'warning: %s\n' "$@" | LC_ALL=C sort)"
  fi
  actual="$(grep '^warning: ' "$log" | LC_ALL=C sort || true)"
  if [[ "$actual" != "$expected" ]]; then
    echo "ERROR: the warnings in $(basename "$log") differ from the expected ones" >&2
    diff <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || true
    return 1
  fi
}

CLEAN_REPORT="$FIXTURE_TMP/clean.json"
TAINTED_REPORT="$FIXTURE_TMP/tainted.json"
TAINTED_REPORT_2="$FIXTURE_TMP/tainted-2.json"
UNIMPORTED_REPORT="$FIXTURE_TMP/unimported.json"

expect_status 0 fixture-build lake build VCVioAxiomSweepTestFixtures
expect_warnings fixture-build \
  'scripts/VCVioAxiomSweepTestFixtures/Tainted/DirectSorry.lean:14:7: declaration uses `sorry`' \
  'scripts/VCVioAxiomSweepTestFixtures/Unimported.lean:14:7: declaration uses `sorry`'
lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Clean --out "$CLEAN_REPORT"
lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT"
lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT_2"
lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Unimported --out "$UNIMPORTED_REPORT"

# The sweep must be deterministic: same build, byte-identical report.
cmp "$TAINTED_REPORT" "$TAINTED_REPORT_2"

uv run --no-project --python 3.12 python - "$CLEAN_REPORT" "$TAINTED_REPORT" "$UNIMPORTED_REPORT" <<'PY'
import json
import sys

clean_path, tainted_path, unimported_path = sys.argv[1:]

with open(clean_path, encoding="utf-8") as stream:
    clean = json.load(stream)
with open(tainted_path, encoding="utf-8") as stream:
    tainted = json.load(stream)
with open(unimported_path, encoding="utf-8") as stream:
    unimported = json.load(stream)

clean_entries = {entry["name"]: entry for entry in clean["declarations"]}
tainted_entries = {entry["name"]: entry for entry in tainted["declarations"]}
unimported_entries = {entry["name"]: entry for entry in unimported["declarations"]}

assert clean_entries
assert all(not entry["axioms"] for entry in clean_entries.values())

prefix = "VCVioAxiomSweepTestFixtures.Tainted."

# `sorryAx` reached directly, and through an intervening definition.
assert "sorryAx" in tainted_entries[prefix + "directSorry"]["axioms"]
assert "sorryAx" in tainted_entries[prefix + "transitiveSorry"]["axioms"]

# An axiom occurring only in a *type* still counts, matching Lean's `CollectAxioms`.
assert prefix + "typeIndex" in tainted_entries[prefix + "axiomInType"]["axioms"]

# The fixpoint repair pass: `MutualRight` never mentions the axiom itself, and inherits it
# only across the mutual-inductive cycle. This is the witness for the `repair` phase.
assert prefix + "mutualAxiom" in tainted_entries[prefix + "MutualRight"]["axioms"]

all_axioms = {axiom for entry in tainted_entries.values() for axiom in entry["axioms"]}

# A well-formed generated suffix collapses to its owning declaration...
generated = prefix + "Generated._native.native_decide"
assert generated in all_axioms
assert generated + ".ax_12_34" not in all_axioms

# ...and nothing else does. Collapsing these would report distinct axioms under one name.
assert prefix + "Collision._native.native_decide.ax_12_extra" in all_axioms
assert prefix + "Collision._native.native_decide.ax_x_34" in all_axioms
assert prefix + "Collision._native.native_decide.ax_12_34.extra" in all_axioms

# A file no root transitively imports is invisible to any environment-walking census.
hidden = "VCVioAxiomSweepTestFixtures.Unimported.hiddenSorry"
assert hidden not in tainted_entries
assert hidden in unimported_entries
assert "sorryAx" in unimported_entries[hidden]["axioms"]

PY

# --- gate directions -------------------------------------------------------------------

expect_status 0 clean-check \
  lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Clean --check
expect_status 1 taint \
  lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Tainted --check
grep -q "depend on sorryAx" "$FIXTURE_TMP/taint.log"
grep -q "depend on non-standard axioms" "$FIXTURE_TMP/taint.log"

# --- infrastructure failures must never read as a taint verdict ------------------------

expect_status 2 unknown-flag \
  lake exe axiomsweep --bogus
# The baseline flags are gone: no file can allowlist taint.
expect_status 2 retired-baseline-flag \
  lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Clean --check --baseline x.json
expect_status 2 retired-update-flag \
  lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Clean --update-baseline
expect_status 2 bad-root \
  lake exe axiomsweep --root NoSuchModule --check
expect_status 2 unwritable-out \
  lake exe axiomsweep --root VCVioAxiomSweepTestFixtures.Clean \
    --out "$FIXTURE_TMP/no-such-dir/report.json"

echo "✓ Axiom sweep executable fixture matrix passed."
