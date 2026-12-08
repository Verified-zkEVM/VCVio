<!-- Use the title format in CONTRIBUTING.md, *Title*. -->

## Summary

<!-- What changes and why. When a Mathlib, core, or Batteries lemma or idiom replaces a local
one, cite the row in docs/reading/upstream-alignment.md. -->

## Verification

<!-- The commands run locally, e.g. `lake build <libs> VCVioTest`, `lake exe axiomsweep --check`,
`./scripts/update-lib.sh`, `lake lint -- --env-only`, `lake exe lint-style <libs>`,
`uv run --no-project --python 3.12 python scripts/check-agent-docs.py`. -->

## Checklist

- [ ] New files carry the standard header and module docstring (`CONTRIBUTING.md`, *Attribution
      And File Headers*); docstrings are intrinsic, with no change history or "renamed from" wording.
- [ ] New files use plain `public section` with per-declaration `@[expose]` (*Module Scopes*), and
      the expose-boundary baseline was lowered in this PR if a file was converted.
- [ ] `./scripts/update-lib.sh` leaves the umbrella files unchanged, and
      `lake exe axiomsweep --check` passes: no `sorry` and no non-standard axiom.
- [ ] No `set_option linter.* false`, no deprecated aliases (`docs/agents/gotchas.md` §18, §23),
      and no native FFI test executables on the PR path.
- [ ] Documentation touched by the change is updated and `uv run --no-project --python 3.12 python scripts/check-agent-docs.py`
      passes.
- [ ] If a simp/grind/gcongr set changed: the gate files under `VCVioTest/` gained one-call
      entries, no proof gained a second tactic call outside a dated gap pair, and the before/after
      line counts of the touched proofs are listed above.
- [ ] Public API changes have been checked against the module diff and declaration report.
      A breaking change has a `!` title and a downstream migration entry (*Title* in `CONTRIBUTING.md`).
- [ ] The description matches the code and the validation evidence.
