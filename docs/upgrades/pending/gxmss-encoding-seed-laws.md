# GXMSS encoding-hash reductions

Change `encodingHashTargetCollisionReduction hash bridge hseed qs K I adv` to
`encodingHashTargetCollisionReduction hash bridge qs K I adv`.

`encodingTargetCollisionAdvantage_le_hash` and the complete-tree Winternitz and Target Sum
bounds take a proof of equality in distribution at the seed hypothesis. For identical samplers,
pass `EvalDistEq.rfl`. Given a proof `hseed` that the sampler programs are equal, pass
`(by simp [hseed])`.
