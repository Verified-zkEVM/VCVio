# GXMSS executable reductions

`GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries` is `PRFScheme.responseQueriesOfEquiv` at
`FinEnum.equiv` of `GXMSS.IntervalMerkle.Subtree.FrontierNode.finEnum`, the order of the list
`GXMSS.IntervalMerkle.Subtree.frontierNodes`, not at `Fintype.equivFin`. It queries the frontier in
the order in which `GXMSS.IntervalMerkle.sampleFillers` draws the fillers. It is computable, and so
are:

- `keyMaterialQueries`, `oracleScheme`, `oracleInteraction` and `prfReduction` of
  `GXMSS.Interval.PRFDerived.Unforgeability`;
- `adaptiveInteraction` and `randgenPRFReduction` of `GXMSS.PRFDerived.Unforgeability`;
- `activeMatchingEvent`, `merkleTargetCollisionAdversaryAtCapacity` and
  `merkleTargetCollisionAdversary` of `GXMSS.Interval.Unforgeability`;
- `GXMSS.Interval.Reductions.intervalChainRemainderObservation`;
- `encodingTargetCollisionReduction` and `encodingHashTargetCollisionReduction` of
  `GXMSS.Interval.Reductions`;
- `sameMessageRandomizerChainTargetCollisionReduction`, `chainCutTargetCollisionReduction`,
  `combinedChainTargetCollisionReduction`, `chainUndetectabilityReduction` and
  `chainPreimageReduction` of `GXMSS.Interval.Reductions.Chain`;
- every public view, event and experiment of the interval proof, such as `GXMSS.Interval.view`,
  `GXMSS.Interval.Filler.openingEvent` and
  `GXMSS.Interval.Unforgeability.activeRemainderExperiment`.

The filler strategies `udAdversary` and `preAdversary` of `GXMSS.Interval.Filler` and
`GXMSS.Interval.Reductions.Chain.selectedChainPreimageReduction` are still `noncomputable`.

The statements of `fillerQueries_bound`, `fillerQueries_full` and `fillerQueries_real` are
unchanged.

Where a proof unfolds `fillerQueries` and then needs `Fintype.equivFin`, use the frontier
enumeration instead. A program compared with the ideal run of `fillerQueries` sequences its draws
with `@FinEnum.mPi _ _ _ _ (Subtree.FrontierNode.finEnum I)` in place of reindexing
`Fin.mOfFn (Fintype.card (Subtree.FrontierNode I))` by `Fintype.equivFin`.
`PRFScheme.run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh` states the ideal run
as `(fun f i => f (FinEnum.equiv i)) <$> Fin.mOfFn (FinEnum.card _) …`. A
freshness hypothesis over `i : Fin (Fintype.card (Subtree.FrontierNode I))` at
`(Fintype.equivFin _).symm i` becomes
`∀ node : Subtree.FrontierNode I, cache (.filler pp node.val.1 node.val.2) = none`, which
`PRFScheme.run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh` takes as it is.
