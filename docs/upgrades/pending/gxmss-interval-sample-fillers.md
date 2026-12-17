# GXMSS interval filler sampling

`GXMSS.IntervalMerkle.sampleFillers` is `FinEnum.mPi` at
`GXMSS.IntervalMerkle.Subtree.FrontierNode.finEnum`, the order of the list
`GXMSS.IntervalMerkle.Subtree.frontierNodes`, not `Fintype.mPi`. It is computable, and so are
`GXMSS.Interval.keygen` and `GXMSS.Interval.scheme`. Its distribution is unchanged
(`GXMSS.IntervalMerkle.evalDist_sampleFillers`). Unfolding `sampleFillers` gives `FinEnum.mPi`,
not `Fintype.mPi`.

Where a proof unfolds `sampleFillers` and then needs `Fintype.mPi`, rewrite with
`GXMSS.IntervalMerkle.evalDist_sampleFillers_eq_pi` instead: for example, replace
`rw [evalDist_mPi, sampleFillers, evalDist_mPi]` with
`rw [evalDist_mPi, evalDist_sampleFillers_eq_pi]`.
