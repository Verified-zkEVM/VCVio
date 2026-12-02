/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.EvalDist.Monad.UniformTable

/-!
# Lazy Random Oracle Equals Eager Full-Table Sampling

For an oracle `D →ₒ R` with a finite input type `D` and one answer type `R`, this file proves that
the lazy random oracle `OracleSpec.randomOracle` has the output distribution of eager sampling.
The eager side samples a whole answer table `g : D → R` uniformly with `$ᵗ (D → R)` before the
computation starts, and then runs the computation deterministically, answering each query `t`
with `g t` (`evalWithAnswerFn (QueryImpl.ofFn g)`). The lazy side samples the answer at `t` only
when `t` is first queried. Both sides answer repeated queries consistently, and every answer at a
new input is uniform and independent of the earlier answers. This is why the two distributions
agree.

The hypotheses are `[Finite D]`, `[DecidableEq D]`, and `SampleableType` instances for `R` and
`D → R`, whose samplers are uniform. The statements compare output distributions only: the lazy
run uses `StateT.run'`, which discards the final cache. In the general form the lazy oracle starts
from any cache `c`, and the eager side answers from `OracleComp.tableExtending c g`, which takes
the cached answer where `c` has one and `g` elsewhere. These results are the case of a constant
answer type of the results in `RandomOracle/DependentTable.lean`.

## Main definitions

* `OracleComp.tableExtending c g`: the table that answers from the cache `c` where it has an
  entry and from `g` elsewhere.

## Main statements

* `OracleComp.evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable`: from the empty cache,
  the lazy random oracle has the output distribution of a uniformly sampled table. This is the
  lazy-eager equivalence.
* `OracleComp.evalDist_simulateQ_randomOracle_run'_eq_tableExtending`: the same from any cache
  `c`, with the table `tableExtending c g`.
* `OracleComp.evalDist_uniformSample_bind_update_map`: overwriting one entry of a uniform table
  with a fresh uniform value gives a uniform table.
  `OracleComp.evalDist_uniformSample_bind_update_two_map` overwrites two distinct entries.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory


universe u v w

namespace OracleComp

variable {D R : Type}

/-- The total answer table obtained by overlaying a `QueryCache` on top of a full function table:
cached entries take priority, uncached coordinates fall through to `g`. -/
@[reducible] def tableExtending (c : (D →ₒ R).QueryCache) (g : D → R) : D → R :=
  fun t => (c t).getD (g t)

/-- Overlaying the empty cache leaves a full table unchanged. -/
lemma tableExtending_empty (g : D → R) :
    tableExtending (∅ : (D →ₒ R).QueryCache) g = g := by
  funext t; simp [tableExtending]

variable [DecidableEq D]

/-- Overlaying `c.cacheQuery t u` on `g` is the `t`-update of overlaying `c` on `g`. -/
lemma tableExtending_cacheQuery (c : (D →ₒ R).QueryCache) (g : D → R)
    (t : D) (u : R) :
    tableExtending (c.cacheQuery t u) g = Function.update (tableExtending c g) t u := by
  funext t'
  by_cases ht : t' = t <;> simp_all [tableExtending, QueryCache.cacheQuery, Function.update]

/-- When `t` is uncached, updating the overlaid table at `t` equals overlaying the cache on the
updated full table. -/
lemma tableExtending_update_of_none (c : (D →ₒ R).QueryCache) (g : D → R)
    {t : D} (hc : c t = none) (u : R) :
    Function.update (tableExtending c g) t u = tableExtending c (Function.update g t u) := by
  funext t'
  rcases eq_or_ne t' t with rfl | ht <;> simp_all [tableExtending]

variable [SampleableType R] [SampleableType (D → R)]

variable [Finite D]

/-- **Marginalization, post-composed.** For any continuation `ψ : (D → R) → α`, drawing a fresh
uniform `u`, then a full uniform table `g`, and evaluating `ψ` on `Function.update g t u` has the
same distribution as evaluating `ψ` on a directly drawn uniform table. -/
lemma evalDist_uniformSample_bind_update_map {α : Type}
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [MeasurableSpace α] {semantics : EvalDistSemantics ProbComp} [LawfulEvalDistSemantics ProbComp]
    (hValue : 𝒟[$ᵗ R] = ProbabilityTheory.uniformOn Set.univ)
    (hTable : 𝒟[$ᵗ (D → R)] = ProbabilityTheory.uniformOn Set.univ)
    (t : D) (ψ : (D → R) → α) :
    𝒟[do let u ← $ᵗ R; let g ← $ᵗ (D → R); pure (ψ (Function.update g t u))] =
      𝒟[do let g ← $ᵗ (D → R); pure (ψ g)] := by
  exact evalDist_bind_bind_update_map ($ᵗ R) ($ᵗ (D → R))
    hValue hTable t ψ

/-- **Two-cell marginalization, post-composed.** For any continuation `ψ : (D → R) → α` and any
two distinct coordinates `t₁ ≠ t₂`, drawing fresh independent uniforms `u₁, u₂`, then a full
uniform table `g`, and evaluating `ψ` on the table with both coordinates overwritten yields the
same distribution as evaluating `ψ` on a directly drawn uniform table.

This is the joint marginal independence at the coordinate pair `(t₁, t₂)`: those two coordinates
are jointly uniform and independent of the rest, so replacing them with fresh independent uniforms
leaves the joint distribution unchanged. Two-cell analogue of
`evalDist_uniformSample_bind_update_map`. -/
lemma evalDist_uniformSample_bind_update_two_map {α : Type}
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    [MeasurableSpace α] {semantics : EvalDistSemantics ProbComp} [LawfulEvalDistSemantics ProbComp]
    (hValue : 𝒟[$ᵗ R] = ProbabilityTheory.uniformOn Set.univ)
    (hTable : 𝒟[$ᵗ (D → R)] = ProbabilityTheory.uniformOn Set.univ)
    {t₁ t₂ : D} (hne : t₁ ≠ t₂) (ψ : (D → R) → α) :
    𝒟[do let u₁ ← $ᵗ R; let u₂ ← $ᵗ R; let g ← $ᵗ (D → R);
         pure (ψ (Function.update (Function.update g t₁ u₁) t₂ u₂))] =
      𝒟[do let g ← $ᵗ (D → R); pure (ψ g)] := by
  exact evalDist_bind_bind_bind_update_two_map ($ᵗ R) ($ᵗ (D → R))
    hValue hTable hne ψ

/-- **Lazy random oracle equals eager full-table sampling, from any cache.**

Running `oa` under the lazy random oracle from the cache `c` and discarding the final cache gives
the same output distribution as sampling a full table `g : D → R` uniformly and evaluating `oa`
deterministically against `tableExtending c g`, the table that overlays `c` on `g`.

This is `OracleComp.evalDist_simulateQ_randomOracle_run'_eq_completeTable` for a constant answer
type. -/
theorem evalDist_simulateQ_randomOracle_run'_eq_tableExtending
    {α : Type} [MeasurableSpace α] (oa : OracleComp (D →ₒ R) α)
    (c : (D →ₒ R).QueryCache) :
    𝒟[(simulateQ randomOracle oa).run' c] =
      𝒟[do let g ← $ᵗ (D → R);
            pure (evalWithAnswerFn (QueryImpl.ofFn (tableExtending c g)) oa)] := by
  exact evalDist_simulateQ_randomOracle_run'_eq_completeTable oa c

/-- **Lazy random oracle equals eager full-table sampling.**

Running an `OracleComp (D →ₒ R) α` under the lazy random oracle from the empty cache and
discarding the final cache gives the same output distribution as sampling a full answer table
`g : D → R` uniformly and evaluating the computation deterministically against `g`. The input
type `D` is finite.

This is the empty-cache specialization of
`evalDist_simulateQ_randomOracle_run'_eq_tableExtending`: the classic lazy-vs-eager-sampling
equivalence. Lazy caching only affects repeated queries, and since each fresh table entry is
uniform and independent, sampling on demand matches pre-sampling the whole table. -/
theorem evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable
    {α : Type} [MeasurableSpace α] (oa : OracleComp (D →ₒ R) α) :
    𝒟[(simulateQ randomOracle oa).run' ∅] =
      𝒟[do let g ← $ᵗ (D → R); pure (evalWithAnswerFn (QueryImpl.ofFn g) oa)] := by
  rw [evalDist_simulateQ_randomOracle_run'_eq_tableExtending oa ∅]
  simp_rw [tableExtending_empty]

end OracleComp
