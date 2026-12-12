# Finite-table disclosure lemmas

Import `ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure` to use
`ProbabilityTheory.UniformTable.UnopenedMatch`, `expect_unopenedClaim_le`,
`expect_unopenedMatch_le_of_mask`, and `expect_unopenedMatch_le`.
Their statements are unchanged. The former `SLHDSA.SHAKE128s.HiddenRelease`
namespace exports these names for source compatibility. Code that looks up
declarations by their fully qualified environment names should use
`ProbabilityTheory.UniformTable`.
