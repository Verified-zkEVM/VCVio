/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Lazy Random Oracle

This file defines the lazily sampled random oracle `OracleSpec.randomOracle`, the handler
`uniformSampleImpl.withCaching`. Its state is a cache of type `spec.QueryCache`, which stores for
each input `t` the answer already given at `t`, or nothing if `t` has not been queried. On a query
at an input `t` that is not cached, the oracle draws a fresh answer with the uniform sampler
`$ᵗ spec.Range t` of the `SampleableType` instance, stores it at `t` and returns it. On a query at
a cached input, it returns the stored answer and leaves the cache unchanged. Within one run, every
query at the same input gets the same answer, and each fresh answer is uniform and independent of
everything sampled before it. Run a computation `oa` as
`(simulateQ spec.randomOracle oa).run cache`, usually from the empty cache `∅`.

`RandomOracle/EagerTable.lean` and `RandomOracle/DependentTable.lean` prove that for a finite
input type this oracle has the output distribution of sampling a whole answer table up front.

Two lazy random oracles for `spec₁` and `spec₂`, run side by side by `QueryImpl.parallelStateT`
on a pair of caches, behave as one lazy random oracle for `spec₁ + spec₂`. The bijection
`OracleSpec.QueryCache.addEquiv` between pairs of caches and caches for the sum maps the state of
one to the state of the other, one step at a time and for whole runs. The same holds with a
further summand in front whose handler is stateless, such as private uniform sampling.

## Main definitions

* `OracleSpec.randomOracle`: the lazy random oracle `uniformSampleImpl.withCaching`, a handler in
  `StateT spec.QueryCache ProbComp`.

## Main statements

* `randomOracle.run_eq`: one query returns the cached answer if there is one, and otherwise
  samples a uniform answer and caches it.
* `QueryImpl.run_parallelStateT_randomOracle_map_eq`: one step of two lazy random oracles on a
  pair of caches is one step of the lazy random oracle for the sum, up to `addEquiv`.
* `OracleComp.map_run_simulateQ_parallelStateT_randomOracle`: the same for a whole run.
* `OracleComp.map_run_simulateQ_add_parallelStateT_randomOracle`: the same for a whole run with a
  stateless handler for a further summand.
-/

@[expose] public section

open OracleComp OracleSpec

/-- The lazy random oracle `uniformSampleImpl.withCaching`, with a cache of answers as its state.
A query at an input `t` that is not cached is answered with a fresh sample of `$ᵗ spec.Range t`,
which is then cached. A query at a cached input returns the cached answer. Run a computation `oa`
as `(simulateQ spec.randomOracle oa).run ∅`. The random oracle model handler
`OracleSpec.romImpl` combines it with uniform sampling. -/
@[inline, reducible] def OracleSpec.randomOracle {ι} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] :
    QueryImpl spec (StateT spec.QueryCache ProbComp) :=
  uniformSampleImpl.withCaching

namespace randomOracle

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]

lemma apply_eq (t : spec₀.Domain) :
    spec₀.randomOracle t = (do match (← get) t with
    | Option.some u => return u
    | Option.none =>
        let u ← $ᵗ spec₀.Range t
        modifyGet fun cache => (u, cache.cacheQuery t u)) := rfl

/-- One query to the lazy random oracle from the cache `cache`. If `cache t = some u`, it returns
`u` and leaves the cache unchanged. Otherwise it samples `u` uniformly from `spec.Range t` and
returns `u` with the cache `cache.cacheQuery t u`. Rewrite with this lemma to unfold one query in a
proof. -/
lemma run_eq (t : spec₀.Domain) (cache : spec₀.QueryCache) :
    (spec₀.randomOracle t).run cache =
      match cache t with
      | some u => pure (u, cache)
      | none => ($ᵗ spec₀.Range t) >>= fun u => pure (u, cache.cacheQuery t u) := by
  cases h : cache t with
  | none =>
    rw [QueryImpl.withCaching_run_none uniformSampleImpl h, map_eq_bind_pure_comp]
    rw [uniformSampleImpl_apply]
    exact bind_congr fun _ => Eq.refl _
  | some u => rw [QueryImpl.withCaching_run_some uniformSampleImpl h]

end randomOracle

namespace QueryImpl

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
  [DecidableEq ι₁] [DecidableEq ι₂]
  [∀ t : spec₁.Domain, SampleableType (spec₁.Range t)]
  [∀ t : spec₂.Domain, SampleableType (spec₂.Range t)]

/-- One step of the two independent lazy random oracles on a product cache is one step of the
lazy random oracle on the sum signature, transported along `OracleSpec.QueryCache.addEquiv`. -/
lemma run_parallelStateT_randomOracle_map_eq (t : (spec₁ + spec₂).Domain)
    (p : spec₁.QueryCache × spec₂.QueryCache) :
    Prod.map id (QueryCache.addEquiv spec₁ spec₂) <$>
        ((QueryImpl.parallelStateT spec₁.randomOracle spec₂.randomOracle) t).run p =
      ((spec₁ + spec₂).randomOracle t).run (QueryCache.addEquiv spec₁ spec₂ p) := by
  obtain ⟨c₁, c₂⟩ := p
  cases t with
  | inl t =>
      rcases h : c₁ t with _ | u <;>
        simp [QueryImpl.parallelStateT_apply, h, QueryCache.addEquiv_cacheQuery_inl, Prod.map]
  | inr t =>
      rcases h : c₂ t with _ | u <;>
        simp [QueryImpl.parallelStateT_apply, h, QueryCache.addEquiv_cacheQuery_inr, Prod.map]

end QueryImpl

namespace OracleComp

variable {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
  {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
  [DecidableEq ι₁] [DecidableEq ι₂]
  [∀ t : spec₁.Domain, SampleableType (spec₁.Range t)]
  [∀ t : spec₂.Domain, SampleableType (spec₂.Range t)]

/-- **Two lazy random oracles with separate caches are one lazy random oracle for the sum.**
Running `oa` against the two oracles side by side from the pair of caches `p`, and then mapping
the final pair by `OracleSpec.QueryCache.addEquiv`, is the same computation as running `oa`
against the lazy random oracle for `spec₁ + spec₂` from the cache `addEquiv p`. -/
theorem map_run_simulateQ_parallelStateT_randomOracle {α : Type}
    (oa : OracleComp (spec₁ + spec₂) α) (p : spec₁.QueryCache × spec₂.QueryCache) :
    Prod.map id (QueryCache.addEquiv spec₁ spec₂) <$>
        (simulateQ (QueryImpl.parallelStateT spec₁.randomOracle spec₂.randomOracle) oa).run p =
      (simulateQ (spec₁ + spec₂).randomOracle oa).run (QueryCache.addEquiv spec₁ spec₂ p) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _
    QueryImpl.run_parallelStateT_randomOracle_map_eq oa p

/-- Version of `OracleComp.map_run_simulateQ_parallelStateT_randomOracle` with a further summand
`spec₀`, answered on both sides by the same stateless handler `implBase`, such as private uniform
sampling. Two lazy random oracles with separate caches behind `implBase` are one lazy random
oracle for `spec₁ + spec₂` behind `implBase`, up to `OracleSpec.QueryCache.addEquiv`. -/
theorem map_run_simulateQ_add_parallelStateT_randomOracle
    (implBase : QueryImpl spec₀ ProbComp) {α : Type}
    (oa : OracleComp (spec₀ + (spec₁ + spec₂)) α)
    (p : spec₁.QueryCache × spec₂.QueryCache) :
    Prod.map id (QueryCache.addEquiv spec₁ spec₂) <$>
        (simulateQ (implBase.liftTarget
              (StateT (spec₁.QueryCache × spec₂.QueryCache) ProbComp) +
            QueryImpl.parallelStateT spec₁.randomOracle spec₂.randomOracle) oa).run p =
      (simulateQ (implBase.liftTarget
            (StateT (spec₁ + spec₂).QueryCache ProbComp) +
          (spec₁ + spec₂).randomOracle) oa).run (QueryCache.addEquiv spec₁ spec₂ p) := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ _ ?_ oa p
  rintro (i | t) s
  · rw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    exact QueryImpl.run_liftTarget_map_eq implBase _ i s
  · rw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    exact QueryImpl.run_parallelStateT_randomOracle_map_eq t s

end OracleComp
