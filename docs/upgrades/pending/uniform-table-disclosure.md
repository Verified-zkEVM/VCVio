# Finite-table disclosure lemmas

Import `ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure`. These four declarations
moved from `SLHDSA.SHAKE128s.HiddenRelease` to `ProbabilityTheory.UniformTable`
with their short names unchanged.

- `UnopenedMatch` still means that a claim gives the correct value at an unopened coordinate.
- `expect_unopenedClaim_le` needs the claim to stay fixed and its weight not to decrease
  when redrawing the coordinate of a correct unopened claim.
- `expect_unopenedMatch_le_of_mask` and `expect_unopenedMatch_le` need the same weight
  inequality for the located guess. The set of opened coordinates may change.

For `expect_unopenedClaim_le`, drop the old ledger argument. If `claim_stable` and
`weight_stable` use `Function.update`, convert the new table `t` to an update at `i`.

```lean
apply ProbabilityTheory.UniformTable.expect_unopenedClaim_le opened claim weight nonneg
· intro s i t _ hi off
  rw [show t = Function.update s i (t i) from Function.eq_update_iff.mpr ⟨rfl, off⟩]
  exact claim_stable s i (t i) hi
· intro s i t _ hi off
  rw [show t = Function.update s i (t i) from Function.eq_update_iff.mpr ⟨rfl, off⟩]
  exact (weight_stable s i (t i) hi).ge
```

For the weighted family, use `intro s h x i _ hi t off`, rewrite `t` as above and
close with `exact (congrFun (redraw s h i (t i) hi) x).ge`. For the sample-dependent
theorem, also drop the ledger argument.

`SLHDSA.SHAKE128s.HiddenRelease.expect_trace_unopenedMatch_le_of_mask` stays in place.
Replace `expect_trace_unopenedMatch_le_of_mask opened locate state mask redraw` with
`expect_trace_unopenedMatch_le_of_mask opened locate state redraw`.

For list-valued guesses, open `ProbabilityTheory.UniformTable` and use
`apply card_mul_card_any_guess_le record`. The theorem uses the
decidability instance of the caller's hit predicate. Prove membership equivalence
for tables that agree away from the guessed coordinate. Repetitions count toward the
list length.
