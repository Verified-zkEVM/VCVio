/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROM
public import Foxglove.Example

/-! # The random-oracle query rule

A `wp` rule for one query to the lazily sampled random oracle `hashSpec k` of `ROM.lean`, run
through its handler `hashImpl k`.  From cache `c`, the query `q` returns the cached answer and
leaves the cache alone when `c q` is some `u`.  When `q` is fresh it returns a uniform
`BitVec k` and records it in the cache.  `hashQueryLaw c q` is the law of the answer paired
with the new cache, and `WP_HASH_QUERY` says the query has that law.

A program `oa` run from cache `c` is the `BernoulliM` program
`lowerState c (simulateQ (hashImpl k) oa)`.  For a query this is either `pure (u, c)` or
`sampleBits k` followed by caching the result (`lowerState_hashSpec_query`), and
`sampleBits k` is uniform (`wp_sampleBits`).

From the query rule, `WP_HASH_LAW` gives every program over the random oracle a law: run from
cache `c`, `oa` has law `lawSt oa c`, defined by recursion on `oa`.  It is proved by induction
on `oa` with `wp_lowerState_bind_law`, the stateful counterpart of `wp_bind_law`. -/

public section

namespace Foxglove

open Iris BI Interp OracleSpec OracleComp ProbSpace

open scoped ENNReal NNReal

noncomputable section

/-! ### `sampleBits` is uniform -/

/-- A fair coin has the uniform law on `Bool`. -/
lemma bernoulliWeights_half : bernoulliWeights half = PMF.unifFintype Bool := by
  refine PMF.ext fun b ↦ ?_
  rw [bernoulliWeights_apply, Helper.halfNN_coe, PMF.unifFintype_apply, Fintype.card_bool]
  cases b <;> simp

/-- `BitVec.cons` is a bijection `Bool × BitVec k ≃ BitVec (k + 1)`. -/
lemma bitVec_cons_bijective (k : ℕ) :
    Function.Bijective fun p : Bool × BitVec k ↦ BitVec.cons p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨b, v⟩ ⟨b', v'⟩ h ↦ ?_, by simp [pow_succ, mul_comm]⟩
  have hb : b = b' := by simpa using congrArg BitVec.msb h
  have hv : v = v' := by simpa using congrArg (BitVec.setWidth k) h
  rw [hb, hv]

/-- **`sampleBits k` is uniform** on `BitVec k`: one fair coin per bit, by induction on `k`. -/
theorem wp_sampleBits (k : ℕ) :
    ⊢ wp (sampleBits k) ⦃X, X ~ PMF.unifFintype (BitVec k)⦄ := by
  induction k with
  | zero =>
    rw [uniformOfFintype_eq_dirac (0#0)]
    show ⊢ wp (pure 0#0 : BernoulliM (BitVec 0)) _
    iapply (WP_PURE (m := BernoulliM) (Q := fun X ↦ X ~ δ (0#0)))
    exact DISTR_DIRAC
  | succ k ih =>
    rw [← uniformOfFintype_bind_map_of_bijective (bitVec_cons_bijective k),
      ← bernoulliWeights_half]
    exact wp_bind_law (m := BernoulliM) WP_FLIP fun b ↦
      wp_bind_pure (m := BernoulliM) (BitVec.cons b) ih

/-! ### What a query interprets to -/

variable {k : ℕ}

/-- The answer type of a query is `BitVec k`, so it is inhabited. -/
instance (q : List Bool) : Inhabited ((hashSpec k).Range q) :=
  inferInstanceAs (Inhabited (BitVec k))

/-- One step of the handler from cache `c`: a hit returns the stored answer, a miss samples and
records. -/
lemma lowerState_hashImpl (c : (hashSpec k).QueryCache) (q : List Bool) :
    lowerState c (hashImpl k q)
      = match c q with
        | some u => pure (u, c)
        | none => sampleBits k >>= fun u ↦ pure (u, c.cacheQuery q u) := by
  rw [lowerState_def, interp_bernoulliM]
  unfold hashImpl QueryImpl.withCaching
  cases h : c q with
  | some u => simp [h]
  | none => simp [h, liftM, monadLift, MonadLift.monadLift]

/-- A query run from cache `c`: a hit returns the stored answer, a miss samples and records. -/
lemma lowerState_hashSpec_query (c : (hashSpec k).QueryCache) (q : List Bool) :
    lowerState c (simulateQ (hashImpl k)
        ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k)))
      = match c q with
        | some u => pure (u, c)
        | none => sampleBits k >>= fun u ↦ pure (u, c.cacheQuery q u) := by
  rw [lowerState_def, interp_bernoulliM,
    show ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
      = liftM ((hashSpec k).query q) from rfl, simulateQ_query]
  unfold hashImpl QueryImpl.withCaching
  cases h : c q with
  | some u => simp [h]
  | none => simp [h, liftM, monadLift, MonadLift.monadLift]

/-- The cache of the random oracle `hashSpec k`. -/
abbrev Cache (k : ℕ) := (hashSpec k).QueryCache

/-- The law of a query's answer, paired with the cache after it, from cache `c`. -/
@[expose] def hashQueryLaw (c : (hashSpec k).QueryCache) (q : List Bool) :
    PMF (BitVec k × (hashSpec k).QueryCache) :=
  match c q with
  | some u => δ (u, c)
  | none => PMF.map (fun u ↦ (u, c.cacheQuery q u)) (PMF.unifFintype (BitVec k))

/-! ### The rule -/

/-- **Random-oracle query.**  From cache `c`, the query `q` and the cache after it have the
law `hashQueryLaw c q`. -/
theorem WP_HASH_QUERY (c : (hashSpec k).QueryCache) (q : List Bool) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k)
          ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))))
        ⦃X, X ~ hashQueryLaw c q⦄ := by
  rw [lowerState_hashSpec_query]
  unfold hashQueryLaw
  cases c q with
  | some u =>
    dsimp only
    exact entails_trans DISTR_DIRAC (WP_PURE (m := BernoulliM) (Q := fun X ↦ X ~ δ (u, c)))
  | none =>
    dsimp only
    exact wp_bind_pure (m := BernoulliM) _ (wp_sampleBits k)

/-- A cached query returns the cached answer and leaves the cache unchanged. -/
theorem WP_HASH_QUERY_HIT {c : (hashSpec k).QueryCache} {q : List Bool} {u : BitVec k}
    (h : c q = some u) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k)
          ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))))
        ⦃X, X ~ δ (u, c)⦄ := by
  have := WP_HASH_QUERY c q
  unfold hashQueryLaw at this
  rwa [h] at this

/-- A fresh query returns a uniform answer and records it in the cache. -/
theorem WP_HASH_QUERY_MISS {c : (hashSpec k).QueryCache} {q : List Bool}
    (h : c q = none) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k)
          ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))))
        ⦃X, X ~ PMF.map (fun u ↦ (u, c.cacheQuery q u)) (PMF.unifFintype (BitVec k))⦄ := by
  have := WP_HASH_QUERY c q
  unfold hashQueryLaw at this
  rwa [h] at this

/-! ### Every program has a law -/

/-- **Sequencing two stateful samplers.**  The stateful counterpart of `wp_bind_law`: if `C`
from state `s` has law `ν`, and each continuation `F v.1` from state `v.2` has law `κ v`, then
`C >>= F` from `s` has law `ν.bind κ`. -/
theorem wp_lowerState_bind_law {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m]
    {σ α β : Type} [Inhabited σ] [Inhabited α] [Inhabited β] {s : σ}
    {C : StateT σ m α} {F : α → StateT σ m β}
    {ν : PMF (α × σ)} {κ : α × σ → PMF (β × σ)}
    (hC : ⊢ wp (lowerState s C) ⦃X, X ~ ν⦄)
    (hF : ∀ v, ⊢ wp (lowerState v.2 (F v.1)) ⦃Y, Y ~ κ v⦄) :
    ⊢ wp (lowerState s (C >>= F)) ⦃Y, Y ~ ν.bind κ⦄ := by
  rw [lowerState_bind]
  exact wp_bind_law (m := BernoulliM) hC hF

/-- The law of a program over the random oracle, run from cache `c`: its result paired with
the final cache.  A query draws from `hashQueryLaw` and the continuation runs from the cache
that query leaves. -/
@[expose] def lawSt {α : Type} :
    OracleComp (hashSpec k) α → (hashSpec k).QueryCache → PMF (α × (hashSpec k).QueryCache)
  | .pure a, c => δ (a, c)
  | .liftBind q f, c => (hashQueryLaw c q).bind fun v ↦ lawSt (f v.1) v.2

/-- A query node of a program is the query followed by its continuation. -/
lemma queryBind_hashSpec {α : Type} (q : (hashSpec k).Domain)
    (f : (hashSpec k).Range q → OracleComp (hashSpec k) α) :
    OracleComp.queryBind (spec := hashSpec k) q f
      = ((hashSpec k).query q : OracleComp (hashSpec k) _) >>= f :=
  rfl

lemma lawSt_queryBind {α : Type} (q : (hashSpec k).Domain)
    (f : (hashSpec k).Range q → OracleComp (hashSpec k) α)
    (c : (hashSpec k).QueryCache) :
    lawSt (OracleComp.queryBind (spec := hashSpec k) q f) c
      = (hashQueryLaw c q).bind fun v ↦ lawSt (f v.1) v.2 :=
  rfl

/-- **Every program has a law.**  Any program over the random oracle, run from cache `c`,
has law `lawSt oa c`.  By induction on the program: `WP_PURE` for a value, and `WP_HASH_QUERY`
followed by `wp_lowerState_bind_law` for a query. -/
theorem WP_HASH_LAW {α : Type} [Inhabited α] (oa : OracleComp (hashSpec k) α)
    (c : (hashSpec k).QueryCache) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa)) ⦃X, X ~ lawSt oa c⦄ := by
  induction oa generalizing c with
  | pure a =>
    rw [show simulateQ (hashImpl k) (PFunctor.FreeM.pure a : OracleComp (hashSpec k) α)
      = (pure a : StateT _ BernoulliM α) from rfl, lowerState_pure]
    exact entails_trans DISTR_DIRAC (WP_PURE (m := BernoulliM) (Q := fun X ↦ X ~ δ (a, c)))
  | queryBind q f ih =>
    rw [lawSt_queryBind, queryBind_hashSpec, simulateQ_bind]
    exact wp_lowerState_bind_law (WP_HASH_QUERY c q) fun v ↦ ih v.1 v.2

end

end Foxglove
