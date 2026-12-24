# Event bounds after a draw

Import `VCVio.EvalDist.ProbabilityBounds` and drop the `PointerChainPuzzle.` prefix from
`PointerChainPuzzle.prEvent_bind_le` and `PointerChainPuzzle.prEvent_bind_le_of_support`.
For example, write `refine prEvent_bind_le_of_support fun x hx => ?_`.
Both lemmas apply to any lawful measure semantics. The support version also needs weakly
lawful attachment.
