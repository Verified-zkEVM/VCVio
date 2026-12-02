/-
Copyright (c) 2026 Thomas Coratger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.MapLens
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Random oracles read through an injection of inputs and bijections of answers

`RandomOracleRouting.relabelLens f g` asks each query `t` of the random oracles `hs` to the random
oracles `hs'` at `f t`, and reads the answer back through the bijection `g t`. Uniform-sampling
queries pass through unchanged. `QueryCache.comap f (g ·)` reads a cache of `hs'` as a cache of
`hs` in the same way.

For an injective `f`, the transported run is a random-oracle run. From any cache, the run with its
final cache read back has the joint law of the source run from the read cache
(`RandomOracleRouting.evalDistEq_run_relabel`). From the empty cache, the outputs have the same
law (`RandomOracleRouting.evalDistEq_run'_relabel`).

`RandomOracleRouting.evalDist_route_lazy` states the same law for one answer type, identity
answers, no uniform-sampling queries, finite types and the empty cache. Here the answer types may
depend on the query, and the query types need not be finite. The results of
`RandomOracleAnswerRelabel` without query logs are the case `f = id`.
-/

public section

open OracleSpec

namespace OracleComp.RandomOracleRouting

variable {ι ι' : Type} {hs : OracleSpec.{0, 0} ι} {hs' : OracleSpec.{0, 0} ι'}

/-- The queries to the random oracles `hs`, asked to `hs'` at `f t` and read back through `g t`.
Uniform-sampling queries pass through unchanged. -/
@[expose]
def relabelLens (f : ι → ι') (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) :
    PFunctor.Lens (unifSpec + hs).toPFunctor (unifSpec + hs').toPFunctor :=
  PFunctor.Lens.sumMap (PFunctor.Lens.id unifSpec.toPFunctor)
    (⟨f, (g ·)⟩ : PFunctor.Lens hs.toPFunctor hs'.toPFunctor)

variable [DecidableEq ι] [DecidableEq ι'] [∀ t, SampleableType (hs.Range t)]
  [∀ t, SampleableType (hs'.Range t)]

/-- Reading caches back intertwines the random oracles `hs'`, read through the lens, with `hs`. -/
private theorem comap_intertwinesOn (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) :
    QueryImpl.IntertwinesOn (fun _ => True)
      (fun c => (pure (c.comap f (g ·)) : ProbComp _))
      (hs'.romImpl.comapLens (relabelLens f g)) hs.romImpl := by
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t c _ => ?_
  rcases t with n | t
  · simp only [QueryImpl.comapLens_apply, relabelLens, PFunctor.Lens.sumMap, Sum.map_inl,
      OracleSpec.romImpl, roSim.run_apply_inl, pure_bind, bind_pure_comp]
    exact EvalDistEq.rfl
  · -- Caching an answer at `f t` reads as caching its image at `t`, since `f` is injective.
    have hread : ∀ u, (c.cacheQuery (f t) u).comap f (g ·) =
        (c.comap f (g ·)).cacheQuery t (g t u) := by
      intro u
      ext t'
      by_cases ht : t' = t
      · subst ht
        simp
      · simp [ht, hf.ne ht]
    simp only [QueryImpl.comapLens_apply, relabelLens, PFunctor.Lens.sumMap, Sum.map_inr,
      OracleSpec.romImpl, StateT.run_map, pure_bind, bind_pure_comp, QueryImpl.add_apply_inr,
      randomOracle.run_eq]
    have hrc : (c.comap f (g ·)).toFn t = (c.toFn (f t)).map (g t) := rfl
    rw [hrc]
    cases hc : c.toFn (f t) with
    | some u =>
      simp only [Option.map_some, map_pure, pure_bind]
      exact EvalDistEq.rfl
    | none =>
      -- A fresh answer is uniform, and so is its image under the bijection `g t`.
      have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective (g t).bijective
      simpa [hread, Functor.map_map] using
        hu.map_congr fun a => (a, (c.comap f (g ·)).cacheQuery t a)

/-- **Random oracles read through an injection and bijections are random oracles.**
From any cache, the run with its final cache read back has the law of the run from the read
cache. -/
theorem evalDistEq_run_relabel (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β)
    (c : hs'.QueryCache) :
    (fun z => (z.1, z.2.comap f (g ·))) <$>
        (simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run c =ᵈ
      (simulateQ hs.romImpl oa).run (c.comap f (g ·)) := by
  let : MeasurableSpace (β × hs.QueryCache) := ⊤
  have h := (comap_intertwinesOn f hf g).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa c trivial fun b s => (pure (b, s) : ProbComp _)
  simp only [pure_bind, map_pure, bind_pure_comp, Prod.mk.eta, bind_pure] at h
  rw [OracleComp.simulateQ_mapLens]
  exact EvalDistEq.of_evalDist_eq h

/-- Each run from a cache, with its final cache read back, is a run from the read cache. -/
theorem mem_support_run_relabel (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β)
    (c : hs'.QueryCache) {z : β × hs'.QueryCache}
    (hz : z ∈ support ((simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run c)) :
    (z.1, z.2.comap f (g ·)) ∈ support ((simulateQ hs.romImpl oa).run (c.comap f (g ·))) := by
  rw [← OracleComp.support_eq_of_evalDistEq (evalDistEq_run_relabel f hf g oa c), support_map]
  exact ⟨z, hz, rfl⟩

/-- **Random oracles read through an injection and bijections are random oracles**, from the
empty cache: the outputs have the same law. -/
theorem evalDistEq_run'_relabel (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run' ∅ =ᵈ
      (simulateQ hs.romImpl oa).run' ∅ := by
  -- From the empty cache the read cache is empty, and both runs forget the final cache.
  have h := (evalDistEq_run_relabel f hf g oa ∅).map_congr Prod.fst
  rw [QueryCache.comap_empty, Functor.map_map] at h
  simpa only [StateT.run'_eq] using h

end OracleComp.RandomOracleRouting
