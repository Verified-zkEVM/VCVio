#!/usr/bin/env bash
# scripts/validate.sh
#
# Routine local validation: the fast checks shared with CI, in CI order, from one command. Flags
# add the slower test, environment-lint, axiom, native-FFI and NIST-corpus passes. Nothing here builds
# the native FFI test executables unless `--ffi` is given (that path compiles the vendored C
# backends), and nothing downloads the NIST ACVP corpus unless `--acvp` is given.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

run_lint=0
run_test=0
run_ffi=0
run_axioms=0
run_acvp=0

usage() {
  cat <<'EOF'
Usage: ./scripts/validate.sh [--lint] [--test] [--ffi] [--axioms] [--acvp]

Default fast checks (shared with per-PR CI):
  - lake build of the six default proof libraries, with the non-sorry warning budget
  - ./scripts/check-imports.sh (generated umbrella modules are current)
  - the boundary checks: PolyFun, broad expose, Extern and Interop isolation, and the
    listing of the Interop sub-projects and their axiom-sweep roots
  - the fixture tests of the downstream probability codemod
  - the malformed-fixture tests of the SLH-DSA vector checker (no NIST corpus needed)
  - the comment-fence rule over every Lean source the repository tracks or would
    track, `third_party/` excluded and the lakefile included

  - the eager-initialisation ratchet (needs the oleans the build above produced)
  - with --test, the same ratchet over the two test libraries that have umbrella
    modules, once lake test has built them
  - lake lint -- --style-only on every library and test module
  - uv run --no-project --python 3.12 python ./scripts/check-agent-docs.py and extract-doc-fragments.py --check
  - uv run --no-project --python 3.12 python ./scripts/check-module-docstrings.py, after its tests
    The checker requires docstrings in tracked Lean modules of the root package's six proof and
    three test libraries it lists. It excludes generated umbrella modules at the repository root,
    VCVioFrontier/, and Interop/.
  - scripts/test-docnames.sh, then uv run --no-project --python 3.12 python ./scripts/check-doc-names.py --resolve
    (the declaration names the guides cite, against the oleans the build produced)
  - uv run --no-project --python 3.12 python ./scripts/test-check-writing.py (the tests of how
    VCVio loads PolyFun's advisory writing checker; the Writing workflow runs the checker itself
    on pull requests)

Optional checks:
  --lint    Batteries environment linters, one process per proof library as in CI
  --test    lake test (test libraries, SLH-DSA executables, smoke and oracle-cost tests)
  --ffi     with --test: also the native ML-KEM / ML-DSA / Falcon executables
            (initialises the third_party/ submodules; slow)
  --axioms  ./scripts/test-axiomsweep.sh, then lake exe axiomsweep --check
  --acvp    the SLH-DSA byte-model fixtures against the pinned NIST ACVP-Server corpus
            (downloads its six files, about 70 MB, into .lake/slh-dsa-acvp once)
EOF
}

for arg in "$@"; do
  case "$arg" in
    --lint) run_lint=1 ;;
    --test) run_test=1 ;;
    --ffi) run_ffi=1 ;;
    --axioms) run_axioms=1 ;;
    --acvp) run_acvp=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown flag: $arg" >&2; usage >&2; exit 1 ;;
  esac
done

if (( run_ffi )) && ! (( run_test )); then
  echo "ERROR: --ffi needs --test." >&2
  exit 1
fi

PROOF_LIBS=(ToMathlib VCVio LatticeCrypto Extern HashSig Examples)
BUILD_LOG="$(mktemp "${TMPDIR:-/tmp}/vcvio-validate-build.XXXXXX")"
TEST_LOG="$(mktemp "${TMPDIR:-/tmp}/vcvio-validate-test.XXXXXX")"
trap 'rm -f "$BUILD_LOG" "$TEST_LOG"' EXIT

echo "# Building the proof libraries"
lake build "${PROOF_LIBS[@]}" 2>&1 | tee "$BUILD_LOG"

echo ""
echo "# Checking the warning budget"
# Every warning in the log counts, wherever it comes from: the libraries, the lakefile, a script
# or a dependency. A `sorry` is left to the axiom sweep, so that a working branch can validate.
uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$BUILD_LOG" \
  --exclude-substring 'declaration uses `sorry`' \
  --label 'non-sorry warnings'

echo ""
echo "# Checking generated umbrella modules"
uv run --no-project --python 3.12 python ./scripts/test-check-imports.py
uv run --no-project --python 3.12 python ./scripts/test-validation.py
uv run --no-project --python 3.12 python ./scripts/test-lint.py
./scripts/check-imports.sh

echo ""
echo "# Checking boundaries"
bash scripts/test-polyfun-boundary.sh
bash scripts/check-polyfun-boundary.sh
if [[ -f scripts/check-expose-boundary.sh ]]; then
  bash scripts/test-expose-boundary.sh
  bash scripts/check-expose-boundary.sh
fi
uv run --no-project --python 3.12 python ./scripts/test-migrate-native-probability.py
uv run --no-project --python 3.12 python ./scripts/test-classify-migration-errors.py
uv run --no-project --python 3.12 python ./scripts/test-slh-dsa-byte-vectors.py
bash scripts/check-extern-isolation.sh
uv run --no-project --python 3.12 python scripts/test-interop-isolation.py
bash scripts/check-interop-isolation.sh
uv run --no-project --python 3.12 python VCVioFrontier/scripts/check-pins.py --root-only
uv run --no-project --python 3.12 python VCVioFrontier/scripts/test-pins.py
uv run --no-project --python 3.12 python scripts/test-interop-subprojects.py
bash scripts/test-comment-fences.sh
uv run --no-project --python 3.12 python ./scripts/check-comment-fences.py
uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py

echo ""
echo "# Checking eagerly-initialised constants"
./scripts/test-initsweep.sh
lake exe initsweep --check

echo ""
echo "# Running the text-based style linters"
lake lint -- --style-only

echo ""
echo "# Checking the agent documentation"
uv run --no-project --python 3.12 python ./scripts/test-agent-docs.py
uv run --no-project --python 3.12 python ./scripts/check-agent-docs.py
uv run --no-project --python 3.12 python ./scripts/extract-doc-fragments.py --check
uv run --no-project --python 3.12 python ./scripts/test-module-docstrings.py
uv run --no-project --python 3.12 python ./scripts/check-module-docstrings.py
bash scripts/test-docnames.sh
uv run --no-project --python 3.12 python ./scripts/check-doc-names.py --resolve
uv run --no-project --python 3.12 python ./scripts/test-check-writing.py

if (( run_lint )); then
  echo ""
  echo "# Running the environment linters"
  lake lint -- --env-only --no-build
fi

if (( run_test )); then
  echo ""
  echo "# Running lake test"
  if (( run_ffi )); then
    git submodule update --init --recursive
    lake test -- --ffi 2>&1 | tee "$TEST_LOG"
  else
    lake test 2>&1 | tee "$TEST_LOG"
  fi
  uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$TEST_LOG" \
    --exclude-substring 'declaration uses `sorry`' \
    --label 'non-sorry warnings in lake test'
  # The axiom sweep does not read the test libraries, so a `sorry` there counts.
  uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$TEST_LOG" \
    --path-prefix VCVioTest/ --path-prefix VCVioTest.lean \
    --path-prefix LatticeCryptoTest/ --path-prefix LatticeCryptoTest.lean \
    --path-prefix HashSigTest/ \
    --label 'test-library warnings'


  # The eager-initialisation ratchet over the test libraries that can be swept: it needs
  # the oleans `lake test` has just built, which is why it is here and not in the default
  # pass. `HashSigTest` has no umbrella module and multiple root-level `main` declarations,
  # so it is not covered; `scripts/InitSweep.lean` records exactly what that leaves open.
  echo ""
  echo "# Checking eagerly-initialised constants in the test libraries"
  lake exe initsweep --check --root VCVioTest --root LatticeCryptoTest
fi

if (( run_axioms )); then
  echo ""
  echo "# Checking axiom and sorry debt"
  ./scripts/test-axiomsweep.sh
  lake exe axiomsweep --check
fi

if (( run_acvp )); then
  echo ""
  echo "# Checking the SLH-DSA vectors against the pinned NIST corpus"
  uv run --no-project --python 3.12 python ./scripts/fetch-slh-dsa-acvp-corpus.py .lake/slh-dsa-acvp
  uv run --no-project --python 3.12 python ./scripts/check-slh-dsa-byte-vectors.py .lake/slh-dsa-acvp
fi

echo ""
echo "validate: OK."
