/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROM
public import Foxglove.Example

/-! # The random-oracle query rule

A `wpSt` rule for one query to the lazily sampled random oracle `hashSpec k` of `ROM.lean`.
From cache `c`, the query `q` returns the cached answer and leaves the cache alone when `c q`
is some `u`.  When `q` is fresh it returns a uniform `BitVec k` and records it in the cache.
`hashQueryLaw c q` is the law of the answer paired with the new cache, and
`WP_ST_HASH_QUERY` says the query has that law.

The proof goes through the stateless logic: `wpSt c t Q` is `wp` of the interpretation of `t`
at `c` (`Proofs.wpSt_eq_wp`), which for a query is either `pure (u, c)` or `sampleBits k`
followed by caching the result.  `sampleBits k` is uniform (`wp_sampleBits`).

From the query rule, `WP_ST_HASH_LAW` gives every program over the random oracle a law:
run from cache `c`, `t` has law `lawSt t c`, defined by recursion on `t`.  It is proved by
induction on `t` with `wpSt_bind_law`, the stateful counterpart of `wp_bind_law`. -/

@[expose] public section

namespace Foxglove

open Iris BI Interp OracleSpec OracleComp ProbSpace

open scoped ENNReal NNReal

noncomputable section

/-! ### `sampleBits` is uniform -/

/-- A fair coin has the uniform law on `Bool`. -/
lemma bernoulliWeights_half : bernoulliWeights half = PMF.unifFintype Bool := by
  refine PMF.ext fun b ↦ ?_
  cases b <;> simp [bernoulliWeights, half, PMF.ofFintype_apply, PMF.unifFintype_apply,
    unitInterval.symm, unitInterval.toNNReal] <;>
  · rw [← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero]
    exact congrArg _ (NNReal.eq (by norm_num; rfl))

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

/-- The cache `wpSt` starts from by default is the empty one, as in `ROM.lean`.  This takes
precedence over VCVio's instance, whose default answers every query. -/
local instance (priority := high) : Inhabited (hashSpec k).QueryCache := ⟨∅⟩

/-- The answer type of a query is `BitVec k`, so it is inhabited; `wpSt` needs this. -/
instance (q : List Bool) : Inhabited ((hashSpec k).Range q) := inferInstanceAs (Inhabited (BitVec k))

/-- A query, interpreted at cache `c`: the program `wpSt c` runs. -/
lemma interp_hashSpec_query (c : (hashSpec k).QueryCache) (q : List Bool) :
    BernoulliInterpretableState.interp
        ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k)) c
      = match c q with
        | some u => pure (u, c)
        | none => sampleBits k >>= fun u ↦ pure (u, c.cacheQuery q u) := by
  show (simulateQ (hashImpl k) ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))) c = _
  rw [show ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
      = liftM ((hashSpec k).query q) from rfl, simulateQ_query]
  unfold hashImpl QueryImpl.withCaching
  show StateT.run _ c = _
  cases h : c q with
  | some u => simp [h]
  | none => simp [h, liftM, monadLift, MonadLift.monadLift]

/-- The law of a query's answer, paired with the cache after it, from cache `c`. -/
def hashQueryLaw (c : (hashSpec k).QueryCache) (q : List Bool) :
    PMF (BitVec k × (hashSpec k).QueryCache) :=
  match c q with
  | some u => δ (u, c)
  | none => PMF.map (fun u ↦ (u, c.cacheQuery q u)) (PMF.unifFintype (BitVec k))

/-! ### The rule -/

/-- **Random-oracle query.**  From cache `c`, the query `q` and the cache after it have the
law `hashQueryLaw c q`. -/
theorem WP_ST_HASH_QUERY (c : (hashSpec k).QueryCache) (q : List Bool) :
    ⊢ wpSt c ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
        ⦃X, X ~ hashQueryLaw c q⦄ := by
  rw [Proofs.wpSt_eq_wp, interp_hashSpec_query]
  unfold hashQueryLaw
  cases c q with
  | some u =>
    dsimp only
    exact entails_trans DISTR_DIRAC (WP_PURE (m := BernoulliM) (Q := fun X ↦ X ~ δ (u, c)))
  | none =>
    dsimp only
    exact wp_bind_pure (m := BernoulliM) _ (wp_sampleBits k)

/-- A cached query returns the cached answer and leaves the cache unchanged. -/
theorem WP_ST_HASH_QUERY_HIT {c : (hashSpec k).QueryCache} {q : List Bool} {u : BitVec k}
    (h : c q = some u) :
    ⊢ wpSt c ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
        ⦃X, X ~ δ (u, c)⦄ := by
  have := WP_ST_HASH_QUERY c q
  unfold hashQueryLaw at this
  rwa [h] at this

/-- A fresh query returns a uniform answer and records it in the cache. -/
theorem WP_ST_HASH_QUERY_MISS {c : (hashSpec k).QueryCache} {q : List Bool}
    (h : c q = none) :
    ⊢ wpSt c ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
        ⦃X, X ~ PMF.map (fun u ↦ (u, c.cacheQuery q u)) (PMF.unifFintype (BitVec k))⦄ := by
  have := WP_ST_HASH_QUERY c q
  unfold hashQueryLaw at this
  rwa [h] at this

/-! ### Every program has a law -/

/-- **Sequencing two stateful samplers.**  The stateful counterpart of `wp_bind_law`: if `C`
from state `s` has law `ν`, and each continuation `F v.1` from state `v.2` has law `κ v`, then
`C >>= F` from `s` has law `ν.bind κ`.  `WP_ST_BIND_COND` at the law of `C`, then `C_BIND`. -/
theorem wpSt_bind_law {m : Type → Type} [Monad m]
    [inst : LawfulBernoulliInterpretableState m] [Inhabited inst.st]
    {α β : Type} [Inhabited α] [Inhabited β] {s : inst.st} {C : m α} {F : α → m β}
    {ν : PMF (α × inst.st)} {κ : α × inst.st → PMF (β × inst.st)}
    (hC : ⊢ wpSt s C ⦃X, X ~ ν⦄) (hF : ∀ v, ⊢ wpSt v.2 (F v.1) ⦃Y, Y ~ κ v⦄) :
    ⊢ wpSt s (C >>= F) ⦃Y, Y ~ ν.bind κ⦄ := by
  have hfib : ∀ (X : RV (α × inst.st)) (v : α × inst.st), (⌈X = v⌉ : FProp) ⊢
      ⌈X = v⌉ ∗ wpSt v.2 (F v.1) ⦃Y, Y ~ κ v⦄ := by
    intro X v
    iintro H
    isplitl [H]
    · iexact H
    · exact hF v
  iapply (WP_ST_CONS fun Y ↦ C_BIND (μ := ν) (κ := κ) (X := Y))
  iapply (WP_ST_BIND_COND (ν := ν) fun v ↦ aeProper_hasDistribution (κ v))
  iapply (WP_ST_CONS fun X ↦ entails_trans (C_UNIT_R (E := X) (μ := ν)).1 (C_CONS (hfib X)))
  exact hC

/-- The law of a program over the random oracle, run from cache `c`: its result paired with
the final cache.  A query draws from `hashQueryLaw` and the continuation runs from the cache
that query leaves. -/
def lawSt {α : Type} :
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
has law `lawSt t c`.  By induction on the program: `WP_ST_PURE` for a value, and
`WP_ST_HASH_QUERY` followed by `wpSt_bind_law` for a query. -/
theorem WP_ST_HASH_LAW {α : Type} [Inhabited α] (t : OracleComp (hashSpec k) α)
    (c : (hashSpec k).QueryCache) :
    ⊢ wpSt c t ⦃X, X ~ lawSt t c⦄ := by
  induction t generalizing c with
  | pure a =>
    exact entails_trans DISTR_DIRAC
      (WP_ST_PURE (m := OracleComp (hashSpec k)) (Q := fun X ↦ X ~ δ (a, c)))
  | queryBind q f ih =>
    rw [lawSt_queryBind, queryBind_hashSpec]
    exact wpSt_bind_law (WP_ST_HASH_QUERY c q) fun v ↦ ih v.1 v.2

end

end Foxglove
