/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMRules
public import VCVioFoxglove.OracleComp.UnifSpec

/-! # Regression: private randomness next to a random oracle

A program over `unifSpec + hashSpec k` that draws a fresh uniform value and then makes the
same hash query twice, run through `sumStateImpl`: `unifSpec` is answered by coin flips with
no state, and `hashSpec k` by `hashImpl k` with the cache.

`lowerState_mixed` computes the run: one `split`, one `sampleBits`, and the second hash query
is a hit in the cache the first one filled, so both answers are the same value.
`wp_mixed` gives the run its law. -/

public section

namespace Foxglove.Test

open Iris BI Interp OracleSpec OracleComp ProbSpace

variable {k n : ℕ}

/-- Fresh private randomness, then the same hash query twice. -/
@[expose] def mixed (k n : ℕ) (q : List Bool) :
    OracleComp (unifSpec + hashSpec k) (Fin (n + 1) × BitVec k × BitVec k) := do
  let r ← (liftM ((unifSpec + hashSpec k).query (.inl n)) :
    OracleComp (unifSpec + hashSpec k) (Fin (n + 1)))
  let h₁ ← (liftM ((unifSpec + hashSpec k).query (.inr q)) :
    OracleComp (unifSpec + hashSpec k) (BitVec k))
  let h₂ ← (liftM ((unifSpec + hashSpec k).query (.inr q)) :
    OracleComp (unifSpec + hashSpec k) (BitVec k))
  pure (r, h₁, h₂)

/-- Coin flips for `unifSpec`, with no state, next to the cached random oracle. -/
@[expose] def mixedImpl (k : ℕ) :
    QueryImpl (unifSpec + hashSpec k) (StateT (Unit × (hashSpec k).QueryCache) BernoulliM) :=
  sumStateImpl ((bernoulliImpl unifSpec).liftTarget (StateT Unit BernoulliM)) (hashImpl k)

/-- The run of `mixed` from the empty cache: the second hash query hits the cache. -/
theorem lowerState_mixed (q : List Bool) :
    lowerState ((), ∅) (simulateQ (mixedImpl k) (mixed k n q))
      = split n >>= fun r ↦ sampleBits k >>= fun u ↦
          pure ((r, u, u), ((), (∅ : (hashSpec k).QueryCache).cacheQuery q u)) := by
  simp only [mixedImpl, sumStateImpl, QueryImpl.liftTarget_apply, mixed, bind_pure_comp,
    simulateQ_bind, simulateQ_query, OracleQuery.input_query, add_apply_inl,
    OracleQuery.cont_query, QueryImpl.add_apply_inl, id_map, add_apply_inr,
    QueryImpl.add_apply_inr, simulateQ_map, lowerState_bind, lowerState_onFst,
    lowerState_monadLift, interp_bernoulliM, Functor.map_map, lowerState_onSnd,
    lowerState_hashImpl, bind_map_left, QueryCache.empty_apply]
  refine bind_congr fun r ↦ ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun u ↦ ?_
  rw [map_eq_bind_pure_comp, lowerState_bind, lowerState_onSnd, lowerState_hashImpl]
  simp [QueryCache.cacheQuery_self]

/-- The law of the run: a uniform value, and one uniform hash answer reported twice. -/
theorem wp_mixed (q : List Bool) :
    ⊢ wp (lowerState ((), ∅) (simulateQ (mixedImpl k) (mixed k n q)))
        ⦃X, X ~ (PMF.unifFintype (Fin (n + 1))).bind fun r ↦
          PMF.map (fun u ↦ ((r, u, u), ((), (∅ : (hashSpec k).QueryCache).cacheQuery q u)))
            (PMF.unifFintype (BitVec k))⦄ := by
  rw [lowerState_mixed]
  exact wp_bind_law (m := BernoulliM) (wp_split n) fun r ↦
    wp_bind_pure (m := BernoulliM) _ (wp_sampleBits k)

end Foxglove.Test
