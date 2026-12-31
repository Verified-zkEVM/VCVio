#!/usr/bin/env bash

# Falsifiable fixtures for the documentation name checker (`scripts/check-doc-names.py` and
# `lake exe docnames`): a document whose names all resolve (a declaration, a namespace, a module,
# an option, a simp set, a suffix, a field, a tactic keyword and a sort), one citing a
# retired name, one citing a dead declaration, the allowlist accepting that dead name, and an
# obsolete allowlist entry; a Lean source whose docstring cites a dead declaration next to
# local names the check skips, the Lean baseline accepting it, and the pruning of a stale
# baseline entry. Needs the proof libraries' oleans (run after `lake build`).

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

FIXTURE_TMP="$(mktemp -d "${TMPDIR:-/tmp}/vcvio-docnames.XXXXXX")"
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
    sed -n '1,60p' "$log" >&2
    return 1
  fi
}

expect_line() {
  local label="$1"
  local pattern="$2"
  if ! grep -q -- "$pattern" "$FIXTURE_TMP/${label}.log"; then
    echo "ERROR: $label did not report '$pattern'" >&2
    sed -n '1,60p' "$FIXTURE_TMP/${label}.log" >&2
    return 1
  fi
}

CHECK=(uv run --no-project --python 3.12 python scripts/check-doc-names.py)
EMPTY_ALLOWLIST="$FIXTURE_TMP/empty.txt"
: > "$EMPTY_ALLOWLIST"

cat > "$FIXTURE_TMP/good.md" <<'DOC'
`OracleComp.prEvent_bind_eq_tsum` is a declaration, `OracleComp.Lower` a namespace,
`VCVio.ProgramLogic.Tactics` a module, `linter.style.whitespace` and `weak.linter.style.longFile`
options, `prEvent_norm` a simp set, `gcongr` an attribute, `HasUnpredictableSample.uniformSample` a suffix,
`Tracing.Core` a module segment, `spec.toPFunctor` a field access, `.run'` a field, `by_dist` a
tactic keyword, `Necessary` a namespace suffix and `Prop` a sort; `lake build`, `extern_lib` and
`Pr{let x ← oa}[p x]` are not checked.
DOC

cat > "$FIXTURE_TMP/retired.md" <<'DOC'
`IsUniformMeasureSpec` was renamed; `OracleComp.support` is current.
`IsUniformMeasureSpec` and `IsProbabilitySpec`
`test.tvDist_abc`
DOC

cat > "$FIXTURE_TMP/dead.md" <<'DOC'
`OracleComp.Lower.Spec.noSuchRule` is not a declaration.
DOC

printf 'OracleComp.Lower.Spec.noSuchRule # fixture\n' > "$FIXTURE_TMP/allow.txt"
printf 'OracleComp.Lower.Spec.noSuchRule\nOracleComp.prEvent_bind_eq_tsum\nOracleComp.gone\n' \
  > "$FIXTURE_TMP/stale.txt"

expect_status 1 retired "${CHECK[@]}" --allowlist "$EMPTY_ALLOWLIST" "$FIXTURE_TMP/retired.md"
expect_line retired 'retired.md:1: retired name `IsUniformMeasureSpec`'
# Keep rule priority even when the matching names occur in the opposite order.
expect_line retired 'retired.md:2: retired name `IsProbabilitySpec`'
# A family pattern need not contain the spelling of the reference.
expect_line retired 'retired.md:3: retired name .*tvDist_'
expect_status 0 retired-clean "${CHECK[@]}" --allowlist "$EMPTY_ALLOWLIST" "$FIXTURE_TMP/dead.md"

cat > "$FIXTURE_TMP/living.md" <<'DOC'
> Status: living ledger.

`IsUniformMeasureSpec` appears in a document that describes the present.
The structural reading of `oa` describes the present too.
PolyFun's angelic reading is PolyFun's own name.
DOC

cat > "$FIXTURE_TMP/historical.md" <<'DOC'
> Status: historical record, 2026-08-21.

`IsUniformMeasureSpec` and the structural reading were current when this was written.
DOC

cat > "$FIXTURE_TMP/Prose.lean" <<'DOC'
/-- The angelic reading of a computation. -/
def fixtureAngelic : Nat := 1

-- `IsUniformMeasureSpec` in a comment.
/-- PolyFun's demonic weakest precondition, and `structural reading` inside a code span. -/
def fixtureClean : Nat := "-- structural reading in a string is not prose".length
DOC

expect_status 1 living "${CHECK[@]}" --allowlist "$EMPTY_ALLOWLIST" "$FIXTURE_TMP/living.md"
expect_line living 'living.md:3: retired name `IsUniformMeasureSpec`'
expect_line living 'living.md:4: retired reading label "structural reading"'
if grep -q 'living.md:5:' "$FIXTURE_TMP/living.log"; then
  echo "ERROR: living flagged a line that names PolyFun's own reading" >&2
  exit 1
fi
expect_status 0 historical "${CHECK[@]}" --allowlist "$EMPTY_ALLOWLIST" \
  "$FIXTURE_TMP/historical.md"
expect_status 1 prose "${CHECK[@]}" --allowlist "$EMPTY_ALLOWLIST" "$FIXTURE_TMP/Prose.lean"
expect_line prose 'Prose.lean:1: retired reading label "angelic reading"'
expect_line prose 'Prose.lean:4: retired name `IsUniformMeasureSpec`'
if grep -q 'Prose.lean:[56]:' "$FIXTURE_TMP/prose.log"; then
  echo "ERROR: prose flagged a PolyFun label, a code span or a string" >&2
  exit 1
fi

expect_status 0 good "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" "$FIXTURE_TMP/good.md"
expect_line good 'Documentation names: OK'
expect_status 1 dead "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" \
  "$FIXTURE_TMP/dead.md" "$FIXTURE_TMP/retired.md"
expect_line dead 'dead.md:1: `OracleComp.Lower.Spec.noSuchRule` does not resolve'
expect_line dead 'retired name `IsUniformMeasureSpec`'
expect_status 0 allowlisted "${CHECK[@]}" --resolve --allowlist "$FIXTURE_TMP/allow.txt" \
  "$FIXTURE_TMP/dead.md"
expect_status 1 stale "${CHECK[@]}" --resolve --allowlist "$FIXTURE_TMP/stale.txt" \
  "$FIXTURE_TMP/dead.md" "$FIXTURE_TMP/good.md"
expect_line stale 'obsolete allowlist entry `OracleComp.prEvent_bind_eq_tsum` (resolves)'
expect_line stale 'obsolete allowlist entry `OracleComp.gone` (no longer cited)'

cat > "$FIXTURE_TMP/Names.lean" <<'DOC'
/-- `OracleComp.prEvent_bind_eq_tsum` resolves, `fixtureLocal` occurs in the code, `x_i` is a
subscripted variable, `hBound` a hypothesis, `EUF_CMA` a paper's name, `R.State` a variable's
field and `Game.eca` an EasyCrypt file. -/
def fixtureLocal : Nat := 1

/-- `OracleComp.noSuchLemma` is not a declaration.
```lean
`OracleComp.insideFence` is not checked.
```
-/
def fixtureDead : Nat := 2
DOC

EMPTY_BASELINE="$FIXTURE_TMP/empty-baseline.txt"
: > "$EMPTY_BASELINE"
expect_status 1 lean-dead "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" \
  --lean-baseline "$EMPTY_BASELINE" "$FIXTURE_TMP/Names.lean"
expect_line lean-dead 'Names.lean:6: `OracleComp.noSuchLemma` does not resolve'
if grep -q 'Names.lean:[1-38]:' "$FIXTURE_TMP/lean-dead.log"; then
  echo "ERROR: lean-dead flagged a local name or a span inside a fence" >&2
  exit 1
fi
printf '%s OracleComp.noSuchLemma\n' "$FIXTURE_TMP/Names.lean" > "$FIXTURE_TMP/baseline.txt"
expect_status 0 lean-baselined "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" \
  --lean-baseline "$FIXTURE_TMP/baseline.txt" "$FIXTURE_TMP/Names.lean"
printf '%s OracleComp.noSuchLemma\n%s OracleComp.gone\n' "$FIXTURE_TMP/Names.lean" \
  "$FIXTURE_TMP/Names.lean" > "$FIXTURE_TMP/stale-baseline.txt"
expect_status 0 lean-stale "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" \
  --lean-baseline "$FIXTURE_TMP/stale-baseline.txt" "$FIXTURE_TMP/Names.lean"
expect_line lean-stale '1 entries of .*stale-baseline.txt resolve or are no longer cited'
expect_status 0 lean-prune "${CHECK[@]}" --resolve --allowlist "$EMPTY_ALLOWLIST" \
  --lean-baseline "$FIXTURE_TMP/stale-baseline.txt" --prune-lean-baseline \
  "$FIXTURE_TMP/Names.lean"
if grep -q 'OracleComp.gone' "$FIXTURE_TMP/stale-baseline.txt"; then
  echo "ERROR: lean-prune kept a stale baseline entry" >&2
  exit 1
fi
grep -q 'OracleComp.noSuchLemma' "$FIXTURE_TMP/stale-baseline.txt" || {
  echo "ERROR: lean-prune deleted a live baseline entry" >&2
  exit 1
}

echo "docnames fixtures: OK"
