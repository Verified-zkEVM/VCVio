/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub, Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.EvalDist.Monad.DependentTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.PiSampling

/-!
# Cached random oracles with dependent answer spaces

For an oracle `OracleSpec.ofFn R` with a finite input type `D`, where the answer type `R d` may
depend on the input `d`, this file proves that the lazy random oracle `OracleSpec.randomOracle`
has the output distribution of eager sampling. The eager side samples a whole table
`g : (d : D) → R d` uniformly with `$ᵗ ((d : D) → R d)` before the computation starts, and then
answers each query `t` with `g t`. When the lazy oracle starts from a cache `c`, the eager side
answers from `OracleComp.completeTable c g`, which keeps every cached answer of `c` and uses `g`
elsewhere. From the empty cache this table is `g` itself (`OracleComp.completeTable_empty`).

The hypotheses are `[Finite D]`, `[DecidableEq D]`, and `SampleableType` instances, whose samplers
are uniform, for each `R d` and for the table type `(d : D) → R d`. The statements compare output
distributions only: the lazy run uses `StateT.run'`, which discards the final cache.

The same holds in the random oracle model, for computations that interleave queries to the random
oracle with uniform-sampling queries. Running under `OracleSpec.romImpl` from a cache `c` has the
output distribution of sampling a full table `g` and running under `unifFwdAnswerImpl`, which
answers every random-oracle query from `completeTable c g` and samples each uniform query when it
is made.

Uniform answers are one case of `QueryImpl.withCaching`, which draws each answer with a given
sampler on first use. Its answers can have any laws, a different one for each input. The eager side
is then a table of independent draws from those laws, `FinEnum.mPi draw`, or any other table whose
law is unchanged when one cell is drawn again.

## Main definitions

* `OracleComp.completeTable c g`: the table that answers from the cache `c` where it has an entry
  and from `g` elsewhere.

## Main statements

* `OracleComp.evalDist_simulateQ_withCaching_run'_eq_table`: caching answers drawn by any sampler
  has the output distribution of a table that is invariant under drawing one cell again.
* `OracleComp.evalDist_simulateQ_withCaching_run'_eq_mPi`: the same for the table that draws every
  answer independently.
* `OracleComp.evalDist_simulateQ_randomOracle_run'_eq_completeTable`: the lazy random oracle
  started from `c` has the output distribution of the uniform table `g` completed by `c`.
* `OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable`: the same for `romImpl`, with
  uniform-sampling queries sampled as they come.
-/

public section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- Complete a cache with a total table, retaining every cached answer. -/
@[expose] def completeTable (c : (OracleSpec.ofFn R).QueryCache) (g : ∀ d, R d) : ∀ d, R d :=
  fun t => (c t).getD (g t)

/-- Completing an empty cache returns the supplied table. -/
theorem completeTable_empty (g : ∀ d, R d) :
    completeTable (∅ : (OracleSpec.ofFn R).QueryCache) g = g := by
  funext t
  simp [completeTable]

/-- Adding a cached answer updates the completed table at that coordinate. -/
theorem completeTable_cacheQuery [DecidableEq D]
    (c : (OracleSpec.ofFn R).QueryCache) (g : ∀ d, R d) (t : D) (u : R t) :
    completeTable (c.cacheQuery t u) g = Function.update (completeTable c g) t u := by
  funext t'
  by_cases ht : t' = t
  · subst t'
    simp [completeTable]
  · simp [completeTable, QueryCache.cacheQuery_of_ne _ _ ht, Function.update_of_ne ht]

/-- Updating an uncached coordinate commutes with cache completion. -/
theorem completeTable_update_of_none [DecidableEq D]
    (c : (OracleSpec.ofFn R).QueryCache) (g : ∀ d, R d)
    {t : D} (hc : c t = none) (u : R t) :
    Function.update (completeTable c g) t u = completeTable c (Function.update g t u) := by
  funext t'
  by_cases ht : t' = t
  · subst t'
    simp [completeTable, hc]
  · simp [completeTable, Function.update_of_ne ht]

/-- Caching the answer already supplied by the completed table changes nothing. -/
theorem completeTable_cacheQuery_value [DecidableEq D]
    (c : (OracleSpec.ofFn R).QueryCache) (g : (d : D) → R d) (t : D) :
    completeTable (c.cacheQuery t (completeTable c g t)) g = completeTable c g := by
  rw [completeTable_cacheQuery, Function.update_eq_self]

/-- A cached answer hides any change to its fallback table cell. -/
theorem completeTable_update_of_some [DecidableEq D]
    (c : (OracleSpec.ofFn R).QueryCache) (g : (d : D) → R d)
    {t : D} {v : R t} (hc : c t = some v) (u : R t) :
    completeTable c (Function.update g t u) = completeTable c g := by
  funext t'
  by_cases ht : t' = t
  · subst t'
    simp [completeTable, hc]
  · simp [completeTable, Function.update_of_ne ht]

/-! ### Lazy caching against a full table -/

section Table

/-- Drawing each answer with `draw` on first use and caching it has the output distribution of
drawing `table` once and answering from it, completed by the initial cache `c`. The table must be
one whose law is unchanged when any one cell is drawn again, so its cells are independent with laws
`draw t`. Uniform-sampling queries are sampled as they come. -/
theorem evalDist_simulateQ_withCaching_run'_eq_table
    {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type} [MeasurableSpace α]
    (draw : QueryImpl spec ProbComp) (table : ProbComp ((t : ι) → spec.Range t))
    (resample : ∀ t, (do let g ← table; let u ← draw t; pure (Function.update g t u)) =ᵈ table)
    (oa : OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    𝒟[(simulateQ (unifFwdImpl spec + draw.withCaching) oa).run' c] =
      𝒟[table >>= fun g =>
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) oa] := by
  classical
  let : ∀ t, MeasurableSpace (spec.Range t) := fun _ => ⊤
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      rw [OracleComp.evalDist_bind_const]
  | query_bind t k ih =>
      rcases t with n | t
      · have hred :
            (simulateQ (unifFwdImpl spec + draw.withCaching)
                (liftM ((unifSpec + spec).query (.inl n)) >>= k)).run' c =
            (unifSpec.query n : ProbComp _) >>= fun u =>
              (simulateQ (unifFwdImpl spec + draw.withCaching) (k u)).run' c := by
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
            roSim.run_apply_inl]
          simp [StateT.run'_eq]
        have heval : ∀ g : (t : ι) → spec.Range t,
            simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g)))
                (liftM ((unifSpec + spec).query (.inl n)) >>= k) =
              (unifSpec.query n : ProbComp _) >>= fun u =>
                simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) (k u) :=
          fun g => by simp [unifFwdAnswerImpl]
        rw [hred]
        simp_rw [heval]
        exact (evalDist_bind_congr_of_support _ _ _ fun u _ => ih u c).trans
          (OracleComp.EvalDistEq.bind_bind_swap _ _ _).evalDist_eq
      · have hred :
            (simulateQ (unifFwdImpl spec + draw.withCaching)
                (liftM ((unifSpec + spec).query (.inr t)) >>= k)).run' c =
            (draw.withCaching t).run c >>= fun p =>
              (simulateQ (unifFwdImpl spec + draw.withCaching) (k p.1)).run' p.2 := by
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
          rfl
        have heval : ∀ g : (t : ι) → spec.Range t,
            simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g)))
                (liftM ((unifSpec + spec).query (.inr t)) >>= k) =
              simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g)))
                (k (completeTable c g t)) :=
          fun g => by simp [unifFwdAnswerImpl]; rfl
        rw [hred]
        simp_rw [heval]
        rcases hc : c t with _ | u
        · rw [QueryImpl.withCaching_run_none _ hc, map_eq_bind_pure_comp]
          simp only [Function.comp, bind_assoc, pure_bind]
          set ψ : ((t : ι) → spec.Range t) → ProbComp α := fun g =>
            simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g)))
              (k (completeTable c g t)) with hψ
          have hfun : ∀ u : spec.Range t, (fun g : (t : ι) → spec.Range t =>
                simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable (c.cacheQuery t u) g)))
                  (k u)) = fun g => ψ (Function.update g t u) := by
            intro u
            funext g
            simp only [hψ]
            rw [completeTable_cacheQuery, ← completeTable_update_of_none c g hc u,
              Function.update_self]
          refine (evalDist_bind_congr_of_support _ _ _ fun u _ =>
            (ih u (c.cacheQuery t u)).trans (by rw [hfun u])).trans ?_
          have h := ((resample t).bind_left ψ).evalDist_eq
          simp only [bind_assoc, pure_bind] at h
          exact (OracleComp.EvalDistEq.bind_bind_swap (draw t) table
            (fun u g => ψ (Function.update g t u))).evalDist_eq.trans h
        · rw [QueryImpl.withCaching_run_some _ hc, pure_bind, ih u c]
          have h : ∀ g : (t : ι) → spec.Range t, completeTable c g t = u :=
            fun g => by simp [completeTable, hc]
          simp_rw [h]

/-- Drawing each answer on first use and caching it has the output distribution of drawing a table
of independent answers first. The laws `draw d` can differ and need not be uniform. The table
supplies only the entries absent from the initial cache `c`. -/
theorem evalDist_simulateQ_withCaching_run'_eq_mPi
    {D R α : Type} [FinEnum D] [DecidableEq D] [MeasurableSpace α]
    (draw : D → ProbComp R) (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (c : (D →ₒ R).QueryCache) :
    𝒟[(simulateQ (unifFwdImpl (D →ₒ R) +
      (⟨draw⟩ : QueryImpl (D →ₒ R) ProbComp).withCaching) oa).run' c] =
      𝒟[FinEnum.mPi draw >>= fun g =>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) oa] :=
  evalDist_simulateQ_withCaching_run'_eq_table ⟨draw⟩ _ (FinEnum.mPi_resample draw) oa c

variable {ι : Type} [DecidableEq ι] [Finite ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (spec.Range t)] [SampleableType ((t : ι) → spec.Range t)]

/-- Running `oa` under `OracleSpec.romImpl` from the cache `c` and discarding the final cache has
the output distribution of sampling a full answer table `g` uniformly and running `oa` under
`unifFwdAnswerImpl`, which answers every random-oracle query from `completeTable c g` and samples
each uniform-sampling query as it comes. -/
theorem evalDist_simulateQ_romImpl_run'_eq_completeTable {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    𝒟[(simulateQ spec.romImpl oa).run' c] =
      𝒟[$ᵗ ((t : ι) → spec.Range t) >>= fun g =>
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) oa] := by
  let : ∀ t, MeasurableSpace (spec.Range t) := fun _ => ⊤
  refine evalDist_simulateQ_withCaching_run'_eq_table _ _ (fun t => ?_) oa c
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.of_evalDist_eq ?_)
  simpa using evalDist_bind_bind_update_dependent t _ _
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample pure

end Table

/-- **Lazy random oracle equals eager full-table sampling, from any cache.**

Running `oa` under the lazy random oracle from the cache `c` and discarding the final cache gives
the same output distribution as sampling a full table `g : (d : D) → R d` uniformly and evaluating
`oa` deterministically against `completeTable c g`, the table that overlays `c` on `g`. -/
theorem evalDist_simulateQ_randomOracle_run'_eq_completeTable
    [DecidableEq D] [Finite D] [∀ d, SampleableType (R d)] [SampleableType (∀ d, R d)]
    {α : Type} [MeasurableSpace α] (oa : OracleComp (OracleSpec.ofFn R) α)
    (c : (OracleSpec.ofFn R).QueryCache) :
    𝒟[(simulateQ randomOracle oa).run' c] =
      𝒟[do let g ← $ᵗ (∀ d, R d);
            pure (evalWithAnswerFn (QueryImpl.ofFn (completeTable c g)) oa)] := by
  have h := evalDist_simulateQ_romImpl_run'_eq_completeTable
    (spec := OracleSpec.ofFn R) (oa.liftComp (unifSpec + OracleSpec.ofFn R)) c
  simp only [romImpl, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftComp_right,
    QueryImpl.passthrough_add] at h
  exact h.trans (congrArg _ (bind_congr fun g =>
    simulateQ_pure_eq_evalWithAnswerFn (QueryImpl.ofFn (completeTable c g)) oa))

end OracleComp
