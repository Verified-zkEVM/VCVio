# Finite-table disclosure lemmas

Import `ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure` and open
`ProbabilityTheory.UniformTable` where callers previously used
`SLHDSA.SHAKE128s.HiddenRelease` for the unopened-match bounds.

For an adaptive claim, replace the old application with the following when the
existing proofs establish stability at every unopened coordinate:

```lean
apply expect_unopenedClaim_le opened claim weight nonneg claim_stable
intro s i v t hclaim hi off
exact weight_stable s i t hi off
```

Here `hclaim : claim s = some (i, v)` permits weights that depend on other unopened
coordinates. The ledger may change on redraw. For the weighted family theorem
`expect_unopenedMatch_le_of_mask`, omit the ledger-invariance argument and prove
weight stability for the located member. The trace specialization takes its substate
redraw law directly.

For list-valued guesses, `apply card_mul_card_any_guess_le record` uses the
decidability instance of the caller's hit predicate. Prove membership equivalence
for tables that agree away from the guessed coordinate. Repetitions count toward the
list length.
