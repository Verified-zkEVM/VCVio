# Resumption measures

The imports `VCVio.EvalDist.ResumptionMeasure` and `ToMathlib.MeasureTheory.Measure.Monotone`
still work. PolyFun defines their declarations under the same names. Code that needs only
the generic results can import `PolyFun.PFunctor.Resumption.Measure` or
`ToCslib.MeasureTheory.Measure.Monotone` directly.

The body of `PFunctor.Resumption.returnedMeasure` is opaque to callers. For a measurable
event `s` with proof `hs`, replace unfolding the definition with
`rw [Resumption.returnedMeasure_apply c s hs]`. For an inequality between measures, use
`Resumption.outputMeasure_le_returnedMeasure k c`. For a bounded free program, use
`Resumption.returnedMeasure_toResumption c h` with a total query bound `h`.

The result universe is independent of the answer universe. Let Lean infer the universes in
explicitly specialized calls. In calls with `@`, omit the discrete-answer instance argument of
`returnedMeasure`, `returnedMeasure_pure` and `outputMeasure_le_returnedMeasure`.
The pointwise limit and total mass theorems still require discrete answers.
