# GXMSS PRF sampling laws

`GXMSS.PRFDerived.Unforgeability.PublicSeedSamplingLaw`, `ChainStartSamplingLaw` and
`RetrySamplingLaw`, and `GXMSS.Interval.PRFDerived.Unforgeability.FillerSamplingLaw`, state
equality in distribution (`=ᵈ`). They no longer state equality of output measures in the discrete
measurable space. The interval `PublicSeedSamplingLaw`, `ChainStartSamplingLaw` and
`RetrySamplingLaw` still unfold to the complete-tree laws.

To prove a law from an equality `h` of output measures in the discrete space, use
`evalDistEq_iff_evalDist_eq.mpr h` or `EvalDistEq.of_evalDist_eq h`. To use a law `hstart` as an
equality of output measures, write `EvalDistEq.evalDist_eq hstart` with the measurable space you
need. Pass a law directly where a lemma takes an `=ᵈ` hypothesis, instead of
`EvalDistEq.of_evalDist_eq hstart`.
