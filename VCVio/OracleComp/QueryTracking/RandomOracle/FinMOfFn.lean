/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ.FinMOfFn

/-!
# Finite fresh-query families

Distinct, initially uncached random-oracle inputs return an ordered family of independent uniform
answers. The equality keeps the finite monadic program, rather than identifying only its measure.
-/

public section

open OracleComp OracleSpec

namespace OracleComp

/-- A finite family of distinct fresh inputs draws one independent uniform response per input.
Only the final cache is discarded; the response order is the index order of `queries`. -/
theorem run'_fin_mOfFn_randomOracle_of_fresh {D R : Type} [DecidableEq D] [SampleableType R]
    (n : ℕ) (queries : Fin n → D) (hinj : Function.Injective queries)
    (cache : (D →ₒ R).QueryCache) (hfresh : ∀ i, cache (queries i) = none) :
    (simulateQ (randomOracle (spec := D →ₒ R))
      (Fin.mOfFn n fun i => (liftM ((D →ₒ R).query (queries i)) :
        OracleComp (D →ₒ R) R))).run' cache =
      Fin.mOfFn n (fun _ => ($ᵗ R)) := by
  induction n generalizing cache with
  | zero => simp
  | succ n ih =>
    simp only [Fin.mOfFn, simulateQ_bind]
    rw [StateT.run'_bind', simulateQ_spec_query, randomOracle.run_eq, hfresh 0]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun response => ?_
    rw [← ih (fun i => queries i.succ) (hinj.comp (Fin.succ_injective n))
      (cache.cacheQuery (queries 0) response) fun i => by
        rw [QueryCache.cacheQuery_of_ne _ _ (hinj.ne (Fin.succ_ne_zero i)), hfresh]]
    simp [StateT.run'_eq]

end OracleComp
