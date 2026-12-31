/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters
-/

module
public import Examples.CommitmentScheme.Hiding.Defs
public import Examples.CommitmentScheme.Hiding.CountBounds
public import Examples.CommitmentScheme.Hiding.LoggingBounds
public import Examples.CommitmentScheme.Hiding.Main
public import Examples.CommitmentScheme.Hiding.Independent

/-!
# Hiding for random-oracle commitments

`hiding_bound_independent` compares the real challenge
`H(m, s)` with an independent uniform value. The real experiment samples
the salt internally. The client retains the same table across both phases.
`HidingAdversary.mixed_real_eq_cached` and `HidingAdversary.ideal_eq_independent`
connect both cached programs to their uniform-table representations.

The sharper bound `HidingAdversary.cached_distance_le_marks` counts distinct
salts in the independent execution. A table permutation preserves the outcome
when the chosen salt is absent. The same permutation controls the cache-miss
event in `sum_prEvent_hidingBad_le`.

The redirected game `hidingSim` retains the real cache keys. Its output law
agrees with the real game for each salt by `hidingReal_eq_redirect`.
-/

@[expose] public section
