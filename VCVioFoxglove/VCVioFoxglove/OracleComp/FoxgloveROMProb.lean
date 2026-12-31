/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMProb

/-! # Random-oracle bounds as Foxglove triples

The facts of `ROMProb.lean` about a program over the lazily sampled random oracle `hashSpec k`,
stated as `wp` triples and proved with the rules of the logic.  A triple here does not name the
law of the run.  Its postcondition says that the result and final cache have *some* law `μ`
with the stated property:

`⊢ wp (lowerState c (simulateQ (hashImpl k) oa)) ⦃X, ∃ μ, ⌜φ μ⌝ ∗ X ~ μ⦄`.

* `wp_bind_exists_law`: sequencing for such postconditions.  If `C` has law `ν` and each
  continuation `F v` has some law satisfying `φ v`, then `C >>= F` has a law `ν.bind κ` whose
  fibres `κ v` satisfy `φ v` on the support of `ν`.  The fibres are chosen with `C_SKOLEM` and
  recollected with `C_BIND`.  `wp_lowerState_bind_exists_law` is its stateful form.
* `WP_HASH_IND`: induction on a program over the random oracle.  A property of laws that holds
  for a returned value, passes through a cache hit, and passes through the uniform draw of a
  cache miss holds for some law of every run.
* `WP_HASH_EXTENDS`: a run only adds entries to the cache, as a sure fact about its result.
* `WP_HASH_FRESH_EQ`: an entry absent from the starting cache ends up with a given value with
  probability at most `2⁻ᵏ`.
* `WP_HASH_FRESH_HIT`: a program making at most `n` queries creates a fresh entry with a given
  value with probability at most `n · 2⁻ᵏ`.
* `WP_HASH_COLLISION`: a program making at most `n` queries, from a cache without a collision
  whose keys lie in `D`, ends with a collision with probability at most
  `birthday n |D| · 2⁻ᵏ`.

`prEvent_fresh_eq_le`, `prEvent_fresh_hit_le` and `prEvent_collision_le` read the three bounds
in VCVio's probability semantics, by `prEvent_randomOracle_run_le_of_wp`.

The probability of an event enters a proof as a fact about a `PMF`: each bound has one step for
a cache miss, an average over the fresh answer (`uniform_bind_le`). -/

public section

namespace Foxglove

open Iris BI Interp OracleSpec OracleComp ProbSpace

open scoped ENNReal

noncomputable section

/-! ### Sequencing with a quantified law -/

section Bind

/-- Having some law that satisfies `φ` is `AEProper`. -/
lemma aeProper_exists_hasDistribution {α : Type} (φ : PMF α → Prop) :
    AEProper fun X : RV α ↦ iprop(∃ μ : PMF α, ⌜φ μ⌝ ∗ X ~ μ) :=
  (aeProper_def _).2 fun X X' ↦ by
    iintro ⟨Heq, %μ, %hφ, HX⟩
    iexists μ
    isplitl []
    · ipureintro
      exact hφ
    · iapply ((aeProper_def _).1 (aeProper_hasDistribution μ) X X')
      isplitl [Heq]
      · iexact Heq
      · iexact HX

/-- **Sequencing with a quantified law.**  If `C` has law `ν`, and each continuation `F v` has
some law satisfying `φ v`, then `C >>= F` has a law `ν.bind κ` whose fibre `κ v` satisfies
`φ v` for every `v` in the support of `ν`.  `WP_BIND_COND` runs the continuations in the
fibres of `ν`, `C_SKOLEM` chooses a law in each fibre, `C_PURE` collects the pure facts, and
`C_BIND` recollects the fibres. -/
theorem wp_bind_exists_law {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m]
    {α β : Type} [Inhabited α] [Inhabited β] {C : m α} {F : α → m β} {ν : PMF α}
    {φ : α → PMF β → Prop} (hC : ⊢ wp C ⦃X, X ~ ν⦄)
    (hF : ∀ v, ⊢ wp (F v) ⦃Y, ∃ μ : PMF β, ⌜φ v μ⌝ ∗ Y ~ μ⦄) :
    ⊢ wp (C >>= F)
        ⦃Y, ∃ κ : α → PMF β, ⌜∀ v ∈ ν.support, φ v (κ v)⌝ ∗ Y ~ ν.bind κ⦄ := by
  have hfib : ∀ (X : RV α) (v : α), (⌈X = v⌉ : FProp) ⊢
      ⌈X = v⌉ ∗ wp (F v) ⦃Y, ∃ μ : PMF β, ⌜φ v μ⌝ ∗ Y ~ μ⦄ := by
    intro X v
    iintro H
    isplitl [H]
    · iexact H
    · exact hF v
  have hpost : ∀ Y : RV β, (𝒞⟨ν⟩ v; (∃ μ : PMF β, ⌜φ v μ⌝ ∗ Y ~ μ) : FProp) ⊢
      ∃ κ : α → PMF β, ⌜∀ v ∈ ν.support, φ v (κ v)⌝ ∗ Y ~ ν.bind κ := by
    intro Y
    refine entails_trans
      (C_SKOLEM (μ := ν) (Q := fun p : α × PMF β ↦ iprop(⌜φ p.1 p.2⌝ ∗ Y ~ p.2)))
      (exists_elim fun κ ↦ ?_)
    have hpure : ν.toMeasureWithMs ⊤ {v | φ v (κ v)} = 1 → ∀ v ∈ ν.support, φ v (κ v) := by
      intro h
      rw [PMF.toMeasureWithMs_def] at h
      exact (@PMF.toMeasure_apply_eq_one_iff _ ⊤ ν _ MeasurableSpace.measurableSet_top).1 h
    refine entails_trans
      (C_PURE (μ := ν) (X := {v | φ v (κ v)}) (K := fun v ↦ Y ~ κ v)).mpr ?_
    refine entails_trans (sep_mono (pure_mono hpure) (C_BIND (μ := ν) (κ := κ) (X := Y))) ?_
    exact exists_intro (Ψ := fun κ : α → PMF β ↦
      iprop(⌜∀ v ∈ ν.support, φ v (κ v)⌝ ∗ Y ~ ν.bind κ)) κ
  iapply (WP_CONS hpost)
  iapply (WP_BIND_COND (ν := ν) fun v ↦ aeProper_exists_hasDistribution (φ v))
  iapply (WP_CONS fun X ↦ entails_trans (C_UNIT_R (E := X) (μ := ν)).mp (C_CONS (hfib X)))
  exact hC

/-- **Sequencing two stateful programs with a quantified law.**  The stateful form of
`wp_bind_exists_law`: `C` from state `s` has law `ν`, and each continuation `F v.1` from state
`v.2` has some law satisfying `φ v`. -/
theorem wp_lowerState_bind_exists_law {m : Type → Type} [Monad m]
    [LawfulBernoulliInterpretable m] {σ α β : Type} [Inhabited σ] [Inhabited α] [Inhabited β]
    {s : σ} {C : StateT σ m α} {F : α → StateT σ m β} {ν : PMF (α × σ)}
    {φ : α × σ → PMF (β × σ) → Prop} (hC : ⊢ wp (lowerState s C) ⦃X, X ~ ν⦄)
    (hF : ∀ v, ⊢ wp (lowerState v.2 (F v.1)) ⦃Y, ∃ μ : PMF (β × σ), ⌜φ v μ⌝ ∗ Y ~ μ⦄) :
    ⊢ wp (lowerState s (C >>= F))
        ⦃Y, ∃ κ : α × σ → PMF (β × σ), ⌜∀ v ∈ ν.support, φ v (κ v)⌝ ∗ Y ~ ν.bind κ⦄ := by
  rw [lowerState_bind]
  exact wp_bind_exists_law (m := BernoulliM) hC hF

end Bind

variable {k : ℕ} {α : Type}

/-! ### Induction on a program over the random oracle -/

section Induction

/-- A query followed by continuations makes at most `n` queries only if `n` is positive and
each continuation makes at most `n - 1`. -/
lemma isTotalQueryBound_queryBind {q : List Bool} {f : BitVec k → OracleComp (hashSpec k) α}
    {n : ℕ} (h : IsTotalQueryBound (OracleComp.queryBind (spec := hashSpec k) q f) n) :
    0 < n ∧ ∀ u, IsTotalQueryBound (f u) (n - 1) :=
  (isTotalQueryBound_query_bind_iff (spec := hashSpec k) (t := q) (mx := f) (n := n)).1 h

/-- The pure content of the query step of `WP_HASH_IND`: a property that passes through a cache
hit and through the uniform draw of a cache miss holds for the law of a query followed by its
continuations, and that law only adds entries to the cache. -/
lemma hashQueryLaw_bind_ind
    {φ : OracleComp (hashSpec k) α → Cache k → PMF (α × Cache k) → Prop}
    (hhit : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (u : BitVec k) (μ : PMF (α × Cache k)), c q = some u → φ (f u) c μ →
      (∀ v ∈ μ.support, Extends c v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c μ)
    (hmiss : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (κ : BitVec k → PMF (α × Cache k)), c q = none →
      (∀ u, φ (f u) (c.cacheQuery q u) (κ u)) →
      (∀ u, ∀ v ∈ (κ u).support, Extends (c.cacheQuery q u) v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c
        ((PMF.unifFintype (BitVec k)).bind κ))
    (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
    (κ : BitVec k × Cache k → PMF (α × Cache k))
    (hκ : ∀ v ∈ (hashQueryLaw c q).support,
      φ (f v.1) v.2 (κ v) ∧ ∀ w ∈ (κ v).support, Extends v.2 w.2) :
    φ (OracleComp.queryBind (spec := hashSpec k) q f) c ((hashQueryLaw c q).bind κ) ∧
      ∀ w ∈ ((hashQueryLaw c q).bind κ).support, Extends c w.2 := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · cases hq : c q with
    | some u =>
      have hlaw : hashQueryLaw c q = δ (u, c) := by simp only [hashQueryLaw, hq]
      rw [hlaw] at hκ ⊢
      rw [PMF.pure_bind]
      have h := hκ (u, c) ((PMF.mem_support_pure_iff _ _).2 rfl)
      exact hhit q f c u _ hq h.1 h.2
    | none =>
      have hlaw : hashQueryLaw c q
          = PMF.map (fun u ↦ (u, c.cacheQuery q u)) (PMF.unifFintype (BitVec k)) := by
        simp only [hashQueryLaw, hq]
      rw [hlaw] at hκ ⊢
      rw [PMF.bind_map]
      have h : ∀ u, φ (f u) (c.cacheQuery q u) (κ (u, c.cacheQuery q u)) ∧
          ∀ w ∈ (κ (u, c.cacheQuery q u)).support, Extends (c.cacheQuery q u) w.2 :=
        fun u ↦ hκ (u, c.cacheQuery q u)
          ((PMF.mem_support_map_iff _ _ _).2
            ⟨u, (PMF.mem_support_iff _ _).2 (by rw [PMF.unifFintype_apply]; simp), rfl⟩)
      exact hmiss q f c (fun u ↦ κ (u, c.cacheQuery q u)) hq (fun u ↦ (h u).1) fun u ↦ (h u).2
  · obtain ⟨v, hv, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    exact (extends_of_mem_support_hashQueryLaw hv).trans ((hκ v hv).2 w hw)

/-- **Induction on a program over the random oracle.**  Let `φ oa c μ` be a property of a law
`μ` of the result and final cache of `oa` run from the cache `c`.  If `φ` holds for the point
law of a returned value, passes through a cache hit, and passes through the uniform draw of a
cache miss, then every run has some law satisfying `φ`.  The two query steps may use that the
laws of the continuations only add entries to the cache, and the law of the run does too.

By induction on `oa`: `WP_PURE` for a value, and `WP_HASH_QUERY` followed by
`wp_lowerState_bind_exists_law` for a query. -/
theorem WP_HASH_IND [Inhabited α]
    (φ : OracleComp (hashSpec k) α → Cache k → PMF (α × Cache k) → Prop)
    (hpure : ∀ (a : α) (c : Cache k), φ (pure a) c (δ (a, c)))
    (hhit : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (u : BitVec k) (μ : PMF (α × Cache k)), c q = some u → φ (f u) c μ →
      (∀ v ∈ μ.support, Extends c v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c μ)
    (hmiss : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (κ : BitVec k → PMF (α × Cache k)), c q = none →
      (∀ u, φ (f u) (c.cacheQuery q u) (κ u)) →
      (∀ u, ∀ v ∈ (κ u).support, Extends (c.cacheQuery q u) v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c
        ((PMF.unifFintype (BitVec k)).bind κ))
    (oa : OracleComp (hashSpec k) α) (c : Cache k) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k),
          ⌜φ oa c μ ∧ ∀ v ∈ μ.support, Extends c v.2⌝ ∗ X ~ μ⦄ := by
  induction oa generalizing c with
  | pure a =>
    rw [show simulateQ (hashImpl k) (PFunctor.FreeM.pure a : OracleComp (hashSpec k) α)
      = (pure a : StateT _ BernoulliM α) from rfl, lowerState_pure]
    refine entails_trans (entails_trans (DISTR_DIRAC (v := (a, c))) ?_)
      (WP_PURE (m := BernoulliM))
    iintro H
    iexists δ (a, c)
    isplitl []
    · ipureintro
      refine ⟨hpure a c, fun v hv ↦ ?_⟩
      rw [(PMF.mem_support_pure_iff _ _).1 hv]
      exact Extends.refl c
    · iexact H
  | queryBind q f ih =>
    have hsim : simulateQ (hashImpl k) (OracleComp.queryBind (spec := hashSpec k) q f)
        = simulateQ (hashImpl k) ((hashSpec k).query q : OracleComp (hashSpec k) _)
          >>= fun u ↦ simulateQ (hashImpl k) (f u) := by
      rw [queryBind_hashSpec, simulateQ_bind]
    rw [hsim]
    have hstep := wp_lowerState_bind_exists_law (m := BernoulliM)
      (C := simulateQ (hashImpl k) ((hashSpec k).query q : OracleComp (hashSpec k) _))
      (F := fun u ↦ simulateQ (hashImpl k) (f u))
      (φ := fun v μ ↦ φ (f v.1) v.2 μ ∧ ∀ w ∈ μ.support, Extends v.2 w.2)
      (WP_HASH_QUERY c q) fun v ↦ ih v.1 v.2
    refine entails_trans hstep (WP_CONS (m := BernoulliM) fun Y ↦ exists_elim fun κ ↦ ?_)
    iintro ⟨%hκ, H⟩
    iexists (hashQueryLaw c q).bind κ
    isplitl []
    · ipureintro
      exact hashQueryLaw_bind_ind hhit hmiss q f c κ hκ
    · iexact H

/-- `WP_HASH_IND` with the conclusion weakened: a consequence `ψ` of the property `φ`, and of
the cache only growing, holds for some law of the run. -/
theorem wp_hash_of_ind [Inhabited α]
    (φ : OracleComp (hashSpec k) α → Cache k → PMF (α × Cache k) → Prop)
    (hpure : ∀ (a : α) (c : Cache k), φ (pure a) c (δ (a, c)))
    (hhit : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (u : BitVec k) (μ : PMF (α × Cache k)), c q = some u → φ (f u) c μ →
      (∀ v ∈ μ.support, Extends c v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c μ)
    (hmiss : ∀ (q : List Bool) (f : BitVec k → OracleComp (hashSpec k) α) (c : Cache k)
      (κ : BitVec k → PMF (α × Cache k)), c q = none →
      (∀ u, φ (f u) (c.cacheQuery q u) (κ u)) →
      (∀ u, ∀ v ∈ (κ u).support, Extends (c.cacheQuery q u) v.2) →
      φ (OracleComp.queryBind (spec := hashSpec k) q f) c
        ((PMF.unifFintype (BitVec k)).bind κ))
    (oa : OracleComp (hashSpec k) α) (c : Cache k) {ψ : PMF (α × Cache k) → Prop}
    (hψ : ∀ μ, φ oa c μ → (∀ v ∈ μ.support, Extends c v.2) → ψ μ) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k), ⌜ψ μ⌝ ∗ X ~ μ⦄ :=
  entails_trans (WP_HASH_IND φ hpure hhit hmiss oa c) (WP_CONS (m := BernoulliM) fun _ ↦
    exists_mono fun μ ↦ sep_mono (pure_mono fun hμ ↦ hψ μ hμ.1 hμ.2) .rfl)

end Induction

/-! ### The cache only grows -/

section Extends

/-- **A run only adds to the cache.**  The final cache of any run from `c` surely keeps every
entry of `c`. -/
theorem WP_HASH_EXTENDS [Inhabited α] (oa : OracleComp (hashSpec k) α) (c : Cache k) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ⌈fun ρ ↦ Extends c (X ρ).2⌉⦄ := by
  refine entails_trans (WP_HASH_IND (fun _ _ _ ↦ True) (fun _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial) oa c)
    (WP_CONS (m := BernoulliM) fun X ↦ exists_elim fun μ ↦ ?_)
  iintro ⟨%hμ, H⟩
  iapply (liftPred_mono (a := fun ρ ↦ X ρ ∈ μ.support) fun ρ hρ ↦ hμ.2 _ hρ)
  icases (DIST_SUPP (E := X) (μ := μ)) $$ H with ⟨-, Hsupp⟩
  iexact Hsupp

end Extends

/-! ### Fresh entries -/

section Fresh

/-- **A fresh entry takes a given value with probability at most `2⁻ᵏ`.**  If `x` is absent
from the starting cache, the run ends with `x ↦ y` with probability at most `2⁻ᵏ`, however
many queries the program makes: `x` is answered once, uniformly, and kept. -/
theorem WP_HASH_FRESH_EQ [Inhabited α] (oa : OracleComp (hashSpec k) α) (c : Cache k)
    (x : List Bool) (y : BitVec k) (hx : c x = none) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k),
          ⌜μ.toOuterMeasure {v | v.2 x = some y} ≤ (2 ^ k)⁻¹⌝ ∗ X ~ μ⦄ := by
  refine wp_hash_of_ind
    (fun _ c μ ↦ ∀ x y, c x = none → μ.toOuterMeasure {v | v.2 x = some y} ≤ (2 ^ k)⁻¹)
    ?_ ?_ ?_ oa c fun μ hμ _ ↦ hμ x y hx
  · intro a c x y hx
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp [hx])]
    exact bot_le
  · exact fun _ _ _ _ _ _ h _ ↦ h
  · intro q f c κ hq ih hext x y hx
    by_cases hqx : q = x
    · subst hqx
      refine (uniform_bind_le _ _ (fun u ↦ if u = y then 1 else 0) fun u ↦ ?_).trans ?_
      · split_ifs with huy
        · exact toOuterMeasure_le_one _ _
        · refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_)
          refine Set.disjoint_left.2 fun v hv hvy ↦ huy ?_
          have := hext u v hv q u (QueryCache.cacheQuery_self c q u)
          rw [Set.mem_ofPred_eq, this] at hvy
          exact Option.some_injective _ hvy
      · rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y), one_div]
    · refine (uniform_bind_le _ _ (fun _ ↦ (2 ^ k)⁻¹) fun u ↦ ih u x y ?_).trans
        (le_of_eq (sum_const_div_two_pow _))
      exact (QueryCache.cacheQuery_of_ne c u (Ne.symm hqx)).trans hx

/-- **Fresh hits on a target.**  A program making at most `n` queries creates a fresh cache
entry with value `y` with probability at most `n · 2⁻ᵏ`. -/
theorem WP_HASH_FRESH_HIT [Inhabited α] (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (y : BitVec k) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k),
          ⌜μ.toOuterMeasure {v | ∃ x, c x = none ∧ v.2 x = some y} ≤ n * (2 ^ k)⁻¹⌝ ∗
            X ~ μ⦄ := by
  refine wp_hash_of_ind
    (fun oa c μ ↦ ∀ n, IsTotalQueryBound oa n → ∀ y,
      μ.toOuterMeasure {v | ∃ x, c x = none ∧ v.2 x = some y} ≤ n * (2 ^ k)⁻¹)
    ?_ ?_ ?_ oa c fun μ hμ _ ↦ hμ n hn y
  · intro a c n _ y
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    · exact bot_le
    · rintro ⟨x, hx, hx'⟩
      cases hx.symm.trans hx'
  · intro q f c u μ _ h _ n hn y
    obtain ⟨-, hf⟩ := isTotalQueryBound_queryBind hn
    refine (h (n - 1) (hf u) y).trans ?_
    gcongr
    exact Nat.sub_le n 1
  · intro q f c κ hq ih hext n hn y
    obtain ⟨hpos, hf⟩ := isTotalQueryBound_queryBind hn
    refine (uniform_bind_le _ _
      (fun u ↦ (if u = y then 1 else 0) + ((n - 1 : ℕ) : ℝ≥0∞) * (2 ^ k)⁻¹)
      fun u ↦ ?_).trans (le_of_eq ?_)
    · by_cases huy : u = y
      · rw [ite_eq_left huy]
        exact (toOuterMeasure_le_one _ _).trans le_self_add
      · rw [ite_eq_right huy, zero_add]
        refine le_trans (PMF.toOuterMeasure_mono _ ?_) (ih u (n - 1) (hf u) y)
        rintro v ⟨⟨x, hx, hxy⟩, hv⟩
        refine ⟨x, ?_, hxy⟩
        by_cases hxq : x = q
        · subst hxq
          have := hext u v hv x u (QueryCache.cacheQuery_self c x u)
          rw [this] at hxy
          exact absurd (Option.some_injective _ hxy) huy
        · exact (QueryCache.cacheQuery_of_ne c u hxq).trans hx
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y,
        ite_eq_left (Finset.mem_univ y), ENNReal.add_div, sum_const_div_two_pow, one_div]
      have hn1 : (n : ℝ≥0∞) = 1 + ((n - 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : n = 1 + (n - 1))
      rw [hn1, add_mul, one_mul]

end Fresh

/-! ### Collisions -/

section Collision

/-- The birthday sum `∑ j < n, (m + j)`. -/
@[expose] def birthday (n m : ℕ) : ℕ := ∑ j ∈ Finset.range n, (m + j)

lemma birthday_succ (n m : ℕ) : birthday (n + 1) m = m + birthday n (m + 1) := by
  unfold birthday
  rw [Finset.sum_range_succ', add_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by omega

lemma birthday_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    birthday n m ≤ birthday n' m' :=
  le_trans (Finset.sum_le_sum fun j _ ↦ by omega)
    (Finset.sum_le_sum_of_subset (Finset.range_mono hn))

open Classical in
/-- At most `|D|` answers are already taken by the keys in `D`. -/
lemma sum_taken_le (c : Cache k) (D : Finset (List Bool)) :
    ∑ u : BitVec k, (if ∃ x ∈ D, c x = some u then (1 : ℝ≥0∞) else 0) ≤ D.card := by
  calc ∑ u : BitVec k, (if ∃ x ∈ D, c x = some u then (1 : ℝ≥0∞) else 0)
      ≤ ∑ u : BitVec k, ∑ x ∈ D, (if c x = some u then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun u _ ↦ by
          split_ifs with h
          · obtain ⟨x, hx, hxu⟩ := h
            exact le_trans (by rw [ite_eq_left hxu]) (Finset.single_le_sum
              (f := fun x ↦ if c x = some u then (1 : ℝ≥0∞) else 0) (fun _ _ ↦ bot_le) hx)
          · exact bot_le
    _ = ∑ x ∈ D, ∑ u : BitVec k, (if c x = some u then (1 : ℝ≥0∞) else 0) := Finset.sum_comm
    _ ≤ ∑ _x ∈ D, (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ ↦ by
        cases hx : c x with
        | none => simp
        | some w =>
          rw [Finset.sum_eq_single (w : BitVec k)
            (fun u _ hu ↦ ite_eq_right fun h ↦ hu (Option.some_injective _ h).symm)
            (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    _ = D.card := by simp

/-- Recording a fresh answer that no key in `D` has keeps a cache with keys in `D` free of
collisions. -/
lemma not_cacheHasCollision_cacheQuery {c : Cache k} {D : Finset (List Bool)}
    (hD : ∀ x, c x ≠ none → x ∈ D) (hc : ¬CacheHasCollision c) {q : List Bool} {u : BitVec k}
    (hu : ¬∃ x ∈ D, c x = some u) : ¬CacheHasCollision (c.cacheQuery q u) := by
  rintro ⟨x, x', y, y', hne, hx, hx', hyy⟩
  obtain rfl : y = y' := eq_of_heq hyy
  -- a key other than `q` with the answer of `q` contradicts the choice of `u`
  have key : ∀ z, z ≠ q → c.cacheQuery q u z = some u → False := fun z hz hzu ↦ by
    rw [QueryCache.cacheQuery_of_ne c u hz] at hzu
    exact hu ⟨z, hD z (by rw [hzu]; simp), hzu⟩
  by_cases hxq : x = q
  · subst hxq
    rw [QueryCache.cacheQuery_self] at hx
    obtain rfl : u = y := Option.some_injective _ hx
    exact key x' (Ne.symm hne) hx'
  · by_cases hx'q : x' = q
    · subst hx'q
      rw [QueryCache.cacheQuery_self] at hx'
      obtain rfl : u = y := Option.some_injective _ hx'
      exact key x hxq hx
    · rw [QueryCache.cacheQuery_of_ne c u hxq] at hx
      rw [QueryCache.cacheQuery_of_ne c u hx'q] at hx'
      exact hc ⟨x, x', y, y, hne, hx, hx', HEq.rfl⟩

open Classical in
/-- **The birthday bound.**  A program making at most `n` queries, from a cache without a
collision whose keys lie in `D`, ends with a collision with probability at most
`birthday n |D| · 2⁻ᵏ`: the `j`-th fresh answer must avoid the `|D| + j` answers already
taken. -/
theorem WP_HASH_COLLISION [Inhabited α] (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (D : Finset (List Bool))
    (hD : ∀ x, c x ≠ none → x ∈ D) (hc : ¬CacheHasCollision c) :
    ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k),
          ⌜μ.toOuterMeasure {v | CacheHasCollision v.2}
            ≤ (birthday n D.card : ℝ≥0∞) * (2 ^ k)⁻¹⌝ ∗ X ~ μ⦄ := by
  refine wp_hash_of_ind
    (fun oa c μ ↦ ∀ n, IsTotalQueryBound oa n → ∀ D : Finset (List Bool),
      (∀ x, c x ≠ none → x ∈ D) → ¬CacheHasCollision c →
      μ.toOuterMeasure {v | CacheHasCollision v.2} ≤ (birthday n D.card : ℝ≥0∞) * (2 ^ k)⁻¹)
    ?_ ?_ ?_ oa c fun μ hμ _ ↦ hμ n hn D hD hc
  · intro a c n _ D _ hc
    rw [PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, c) ∉ {v : α × Cache k | CacheHasCollision v.2} from hc)]
    exact bot_le
  · intro q f c u μ _ h _ n hn D hD hc
    obtain ⟨-, hf⟩ := isTotalQueryBound_queryBind hn
    refine (h (n - 1) (hf u) D hD hc).trans ?_
    gcongr
    exact birthday_mono (Nat.sub_le n 1) le_rfl
  · intro q f c κ hq ih _ n hn D hD hc
    obtain ⟨hpos, hf⟩ := isTotalQueryBound_queryBind hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine (uniform_bind_le _ _
      (fun u ↦ (if ∃ x ∈ D, c x = some u then 1 else 0)
        + (birthday n (D.card + 1) : ℝ≥0∞) * (2 ^ k)⁻¹)
      fun u ↦ ?_).trans ?_
    · split_ifs with htaken
      · exact (toOuterMeasure_le_one _ _).trans le_self_add
      · rw [zero_add]
        -- the new cache is still collision-free, and its keys lie in `insert q D`
        have hD' : ∀ x, c.cacheQuery q u x ≠ none → x ∈ insert q D := by
          intro x hx
          by_cases hxq : x = q
          · exact hxq ▸ Finset.mem_insert_self q D
          · rw [QueryCache.cacheQuery_of_ne c u hxq] at hx
            exact Finset.mem_insert_of_mem (hD x hx)
        refine (ih u n (hf u) (insert q D) hD'
          (not_cacheHasCollision_cacheQuery hD hc htaken)).trans ?_
        gcongr
        exact birthday_mono le_rfl (Finset.card_insert_le q D)
    · rw [Finset.sum_add_distrib, ENNReal.add_div, sum_const_div_two_pow, birthday_succ,
        Nat.cast_add, add_mul]
      gcongr
      rw [ENNReal.div_eq_inv_mul, mul_comm]
      gcongr
      exact sum_taken_le c D

end Collision

/-! ### The bounds in VCVio's probability semantics -/

section PrEvent

/-- `WP_HASH_FRESH_EQ` under VCVio's lazy random oracle. -/
theorem prEvent_fresh_eq_le [Inhabited α] (oa : OracleComp (hashSpec k) α) (c : Cache k)
    (x : List Bool) (y : BitVec k) (hx : c x = none) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[v.2 x = some y]
      ≤ (2 ^ k)⁻¹ :=
  prEvent_randomOracle_run_le_of_wp (S := {v | v.2 x = some y}) (WP_HASH_FRESH_EQ oa c x y hx)

/-- `WP_HASH_FRESH_HIT` under VCVio's lazy random oracle. -/
theorem prEvent_fresh_hit_le [Inhabited α] (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (y : BitVec k) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[∃ x, c x = none ∧
        v.2 x = some y] ≤ n * (2 ^ k)⁻¹ :=
  prEvent_randomOracle_run_le_of_wp (S := {v | ∃ x, c x = none ∧ v.2 x = some y})
    (WP_HASH_FRESH_HIT oa n hn c y)

/-- `WP_HASH_COLLISION` under VCVio's lazy random oracle. -/
theorem prEvent_collision_le [Inhabited α] (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (D : Finset (List Bool))
    (hD : ∀ x, c x ≠ none → x ∈ D) (hc : ¬CacheHasCollision c) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[CacheHasCollision v.2]
      ≤ (birthday n D.card : ℝ≥0∞) * (2 ^ k)⁻¹ :=
  prEvent_randomOracle_run_le_of_wp (S := {v | CacheHasCollision v.2})
    (WP_HASH_COLLISION oa n hn c D hD hc)

end PrEvent

end

end Foxglove
