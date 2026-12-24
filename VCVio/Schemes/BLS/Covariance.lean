/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.BLS.Oracle

/-! # Changing the sampled representation of BLS hash answers

Mapping the indexed cache commutes with an adaptive execution whenever the mapped fresh
answer distributions agree. This transports uniform scalar sampling to uniform group
sampling in the Boneh–Lynn–Shacham security game.
-/

public section

open OracleComp OracleSpec

namespace BLS

private theorem map_insert {V W M : Type} [DecidableEq M] (f : V → W)
    (s : OracleState V M) (j : Option ℕ) (msg : M) (v : V) :
    (s.insert j msg v).map f = (s.map f).insert j msg (f v) := by
  refine OracleState.ext (QueryCache.ext fun n => ?_) rfl rfl ?_ rfl
  · obtain rfl | hn := eq_or_ne n msg <;> simp [OracleState.map, OracleState.insert, *]
  · by_cases hj : j = some s.count <;> simp [OracleState.map, OracleState.insert, hj]

/-- Mapping the value in a cache lookup and its post-state changes only the fresh-draw
representation, provided the mapped fresh-draw distributions agree. -/
private theorem indexedEntry_map_evalDistEq {V W M : Type} [DecidableEq M]
    (f : V → W) (draw : ℕ → ProbComp V) (draw' : ℕ → ProbComp W)
    (hdraw : ∀ n, f <$> draw n =ᵈ draw' n)
    (j : Option ℕ) (msg : M) (s : OracleState V M) :
    ((fun z => ((f z.1.1, z.1.2), z.2.map f)) <$>
      (indexedEntry draw j msg).run s) =ᵈ
      (indexedEntry draw' j msg).run (s.map f) := by
  cases hc : s.cache msg with
  | some vi => simp [indexedEntry, StateT.run, OracleState.map, hc, Prod.map]
  | none =>
    have hcache : (s.map f).cache msg = none := by simp [OracleState.map, hc]
    have hcount : (s.map f).count = s.count := rfl
    simpa only [indexedEntry, StateT.run, hc, hcache, hcount, Functor.map_map, map_insert] using
      (hdraw s.count).map fun v => ((v, s.count), (s.map f).insert j msg v)

/-- Changing the cached representation commutes in distribution with one hash or signing query. -/
private theorem indexedOracle_map_evalDistEq {V W M G : Type} [DecidableEq M]
    (f : V → W) (draw : ℕ → ProbComp V) (draw' : ℕ → ProbComp W)
    (hdraw : ∀ n, f <$> draw n =ᵈ draw' n)
    (hash sign : W → G) (j : Option ℕ)
    (t : ((unifSpec + (M →ₒ G)) + (M →ₒ G)).Domain) (s : OracleState V M) :
    (indexedOracle draw' hash sign j t).run (s.map f) =ᵈ
      Prod.map id (OracleState.map f) <$>
        (indexedOracle draw (hash ∘ f) (sign ∘ f) j t).run s := by
  have h msg := indexedEntry_map_evalDistEq f draw draw' hdraw j msg s
  rcases t with (t | msg) | msg
  · rw [indexedOracle_run_unif, indexedOracle_run_unif, Functor.map_map]
    rfl
  · have h := (h msg).map fun z => (hash z.1.1, z.2)
    rw [Functor.map_map] at h
    rw [indexedOracle_run_hash, indexedOracle_run_hash, Functor.map_map]
    exact h.symm
  · have h := (h msg).map fun z => (sign z.1.1, z.2.recordSign j msg z.1.2)
    rw [Functor.map_map] at h
    rw [indexedOracle_run_sign, indexedOracle_run_sign, Functor.map_map]
    exact h.symm

/-- The whole adaptive execution commutes in distribution with changing the cached
representation; no query bound is needed for this transport. -/
theorem simulateQ_indexedOracle_map_evalDistEq {V W M G α : Type} [DecidableEq M]
    (f : V → W) (draw : ℕ → ProbComp V) (draw' : ℕ → ProbComp W)
    (hdraw : ∀ n, f <$> draw n =ᵈ draw' n)
    (hash sign : W → G) (j : Option ℕ)
    (oa : OracleComp ((unifSpec + (M →ₒ G)) + (M →ₒ G)) α) (s : OracleState V M) :
    ((fun z => (z.1, z.2.map f)) <$>
      (simulateQ (indexedOracle draw (hash ∘ f) (sign ∘ f) j) oa).run s) =ᵈ
      (simulateQ (indexedOracle draw' hash sign j) oa).run (s.map f) :=
  (evalDistEq_simulateQ_run_map _ _ _ (indexedOracle_map_evalDistEq f draw draw' hdraw hash sign j)
    oa s).symm

end BLS
