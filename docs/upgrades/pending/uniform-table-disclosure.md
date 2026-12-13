# Finite-table disclosure lemmas

Import `ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure` and open
`ProbabilityTheory.UniformTable` for `UnopenedMatch`, `expect_unopenedClaim_le`,
`expect_unopenedMatch_le_of_mask`, and `expect_unopenedMatch_le`. Replace the
`SLHDSA.SHAKE128s.HiddenRelease` prefix on these declarations with
`ProbabilityTheory.UniformTable`. For the sample-dependent ledger, omit the proof that a redraw preserves
the ledger. For each located claim, prove that tables agreeing away from its unopened
coordinate give that claim the same weight. The adaptive single-claim bound also asks
that the two tables give the same claim. The trace specialization takes its substate
redraw law directly.

For list-valued guesses, `card_mul_card_any_guess_le` takes equivalence of membership
at the redrawn coordinate. Lists may differ in order and multiplicity.
