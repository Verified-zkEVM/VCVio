/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.WP.LowerSpecs

/-!
# Core `vcgen` on oracle computations

Core `vcgen` with the `@[spec]` rules of `VCVio.ProgramLogic.Unary.WP.NecessarySpecs` and
`VCVio.ProgramLogic.Unary.WP.LowerSpecs`: uniform draws, `$[0..n]`, replicated draws and lifts in
the necessary reading; the exact rules of the lower reading, whose verification conditions keep
the averages of the draws; and the pointwise rules of `OracleComp.Lower.Pointwise`, which descend
through every draw, also through a `StateT` layer.
-/

public section

namespace VCVioTest.ProgramLogic.CoreVCGen

open OracleSpec OracleComp OracleComp.ProgramLogic Std.WP ENNReal

set_option experimental.vcgen true

section Necessary
open scoped OracleComp.Necessary

example : ⦃ True ⦄ (do let b ← $ᵗ Bool; let c ← $ᵗ Bool; pure (b || c || true) : ProbComp Bool)
    ⦃ fun r => r = true ⦄ := by
  vcgen
  simp

example (n : ℕ) : ⦃ True ⦄ ($[0..n]) ⦃ fun i => i.val ≤ n ⦄ := by
  vcgen
  omega

example : ⦃ True ⦄ ($ᵗ Bool).replicate 3 ⦃ fun xs => xs.length = 3 ⦄ := by
  vcgen
  grind

end Necessary

-- A quantitative triple carries its WP instance even with the necessary reading in scope.
open scoped OracleComp.Necessary in
example (post : Bool → ℝ≥0∞) :
    OracleComp.ProgramLogic.Triple ((∑' b, post b) / Nat.card Bool)
      (do let b ← $ᵗ Bool; pure b : ProbComp Bool) post := by
  vcgen

section Lower
open scoped OracleComp.Lower

variable {ι : Type} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]

/-- Integrate the continuations of a query, even when its eventual results have no chosen
measurable space. -/
example {α : Type} (t : spec.Domain) (k : spec.Range t → OracleComp spec α) (post : α → ℝ≥0∞) :
    OracleComp.ProgramLogic.wp (queryBind t k) post =
      ∫⁻ u, OracleComp.ProgramLogic.wp (k u) post ∂OracleSpec.AnswerMeasure.toMeasure t := by
  simp only [wp_eq_wpFold]
  exact PFunctor.FreeM.wpFold_liftBind (P := spec.toPFunctor) _ t k post

example (t : spec.Domain) (p : spec.Range t → Prop) :
    ⦃ ∫⁻ u, propInd (p u) ∂OracleSpec.AnswerMeasure.toMeasure t ⦄
      (do let u ← (query t : OracleComp spec _); pure u)
    ⦃ fun u => propInd (p u) ⦄ := by
  vcgen

example : ⦃ 2⁻¹ ⦄ ($ᵗ Bool) ⦃ fun b => propInd (b = true) ⦄ := by
  vcgen
  simp [propInd]

example : ⦃ 4⁻¹ ⦄ (do let b ← $ᵗ Bool; let c ← $ᵗ Bool; pure (b && c) : ProbComp Bool)
    ⦃ fun r => propInd (r = true) ⦄ := by
  vcgen
  norm_num [OracleComp.Lower.wp_uniformSample_eq_tsum, propInd, ENNReal.div_eq_inv_mul,
    Finset.filter_insert, Finset.filter_singleton, ← ENNReal.mul_inv]

open scoped OracleComp.Lower.Pointwise in
example : ⦃ 1 ⦄ (do let b ← $ᵗ Bool; let c ← $ᵗ Bool; pure (b || c || true) : ProbComp Bool)
    ⦃ fun r => propInd (r = true) ⦄ := by
  vcgen
  simp

open scoped OracleComp.Lower.Pointwise in
example (t : spec.Domain) (p : spec.Range t → spec.Range t → Prop) (hp : ∀ u v, p u v) :
    ⦃ 1 ⦄
      (do let u ← (query t : OracleComp spec _); let v ← (query t : OracleComp spec _); pure (u, v))
    ⦃ fun uv => propInd (p uv.1 uv.2) ⦄ := by
  vcgen
  simp [hp]

open scoped OracleComp.Lower.Pointwise in
example (post : Bool → ℕ → ℝ≥0∞) (h : ∀ b n, 1 ≤ post b n) :
    ⦃ fun _ => 1 ⦄
      (do let n ← get; let b ← liftM ($ᵗ Bool); set (n + 1); pure b : StateT ℕ ProbComp Bool)
    ⦃ post ⦄ := by
  vcgen
  exact h _ _

open scoped OracleComp.Lower.Pointwise in
example (oa : OracleComp spec Bool) (n : Nat) (post : List Bool → ℝ≥0∞) (p : ℝ≥0∞)
    (h : ∀ xs : List Bool, xs.length = n → (∀ x ∈ xs, x ∈ support oa) → p ≤ post xs) :
    ⦃ p ⦄ oa.replicate n ⦃ post ⦄ := by
  vcgen
  rename_i xs hxs
  exact h xs hxs.1 hxs.2

/-- A fractional bound over two queries: core stops under the integral against the answer
measure of the first query, and `wp_HasQuery_query` computes the expectation of the second. -/
theorem triple_query_query_lower (t : spec.Domain) (p : spec.Range t → spec.Range t → Prop)
    (r : ℝ≥0∞) (hr : r ≤ ∫⁻ u, ∫⁻ v, propInd (p u v) ∂OracleSpec.AnswerMeasure.toMeasure t
      ∂OracleSpec.AnswerMeasure.toMeasure t) :
    ⦃ r ⦄
      (do let u ← (query t : OracleComp spec _); let v ← (query t : OracleComp spec _); pure (u, v))
    ⦃ fun uv => propInd (p uv.1 uv.2) ⦄ := by
  vcgen
  simpa only [Lean.Order.rel_eq_le, binderNameHint, ExactWPMonad.wp_bind, ExactWPMonad.wp_pure,
    wp_HasQuery_query] using hr

end Lower

section liftComp

variable {τ : Type} {superSpec : OracleSpec τ} [unifSpec ⊂ₒ superSpec] [unifSpec ˡ⊂ₒ superSpec]

open scoped OracleComp.Necessary in
example : ⦃ True ⦄ liftComp ($[0..3]) superSpec ⦃ fun i => i.val ≤ 3 ⦄ := by
  vcgen
  omega

open scoped OracleComp.Lower in
example [OracleSpec.UniformAnswerMeasure superSpec] :
    ⦃ 2⁻¹ ⦄ liftComp ($ᵗ Bool) superSpec ⦃ fun b => propInd (b = true) ⦄ := by
  vcgen
  simp [propInd]

end liftComp

/-! ## Sums of specifications

Queries to a sum `spec₁ + spec₂` step in both readings: a query `query (Sum.inl t)` or
`query (Sum.inr t)` at the sum, written directly or through `liftM`, and a summand's computation
brought in by `liftComp` or by the `SubSpec` coercion. The answer type of a sum query,
`(spec₁ + spec₂).Range (Sum.inl t)`, stays folded at reducible transparency, since the `+` instance
unfolds only at instance transparency; it does not reduce to a matcher, so the generic query rules
apply, and the answers keep the sum's answer type in the verification conditions. The tests fail
when a rule stops applying at a sum's answer type.

The rules do not apply when the value type of a triple is the summand's answer type instead: a
postcondition elaborated at `spec₁.Range t`, or at `Bool` for a coin, against a query in tail
position. Core then fails to construct its rule for the lift of the query. Two tests pin that
failure in the two readings, with the binder ascription at the sum's answer type that avoids it.
-/

section Sum

/-- Uniform selection and a coin as two oracles. -/
abbrev UnifCoin : OracleSpec (ℕ ⊕ Unit) := unifSpec + coinSpec

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

section Necessary
open scoped OracleComp.Necessary

theorem triple_sum_query_ite : ⦃ True ⦄ (do
      let i ← (UnifCoin.query (Sum.inl 3) : OracleComp UnifCoin _)
      let c ← (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
      if c = true then pure i.val else pure 0) ⦃ fun r => r ≤ 3 ⦄ := by
  vcgen
  · exact Fin.is_le i
  · omega

/-- A query lifted by `liftM`, a uniform draw brought in by the `SubSpec` coercion, and one
brought in by `liftComp`. -/
theorem triple_sum_lifts : ⦃ True ⦄ (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let c ← liftM (UnifCoin.query (Sum.inr ()))
      let d ← liftComp ($ᵗ Bool) UnifCoin
      pure (b || c || d || true) : OracleComp UnifCoin Bool) ⦃ fun r => r = true ⦄ := by
  vcgen
  simp

theorem triple_sum_query_query (t : ι) (t' : ι') (p : spec.Range t → spec'.Range t' → Prop)
    (hp : ∀ u v, p u v) :
    ⦃ True ⦄ (do
      let u ← (spec + spec').query (Sum.inl t)
      let v ← (spec + spec').query (Sum.inr t')
      pure (p u v) : OracleComp (spec + spec') Prop) ⦃ fun P => P ⦄ := by
  vcgen
  exact hp u v

/-- A tail query whose postcondition has the summand's answer type: core does not step it. With
the binder ascribed at the sum's answer type it does. -/
theorem triple_sum_query_summand_type (t : ι) (p : spec.Range t → Prop) (hp : ∀ u, p u) :
    ⦃ True ⦄ ((spec + spec').query (Sum.inl t) : OracleComp (spec + spec') _) ⦃ p ⦄ := by
  fail_if_success vcgen
  change ⦃ True ⦄ ((spec + spec').query (Sum.inl t) : OracleComp (spec + spec') _)
    ⦃ fun (u : (spec + spec').Range (Sum.inl t)) => p u ⦄
  vcgen
  exact hp _

end Necessary

section Lower
open scoped OracleComp.Lower

open scoped OracleComp.Lower.Pointwise in
theorem triple_sum_query_query_pointwise : ⦃ 1 ⦄ (do
      let i ← (UnifCoin.query (Sum.inl 3) : OracleComp UnifCoin _)
      let c ← (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
      pure (i, c)) ⦃ fun r => propInd (r.1.val ≤ 3) ⦄ := by
  vcgen
  simp [Lean.Order.rel_eq_le, Fin.is_le i]

theorem triple_liftComp_sum :
    ⦃ 2⁻¹ ⦄ liftComp ($ᵗ Bool) UnifCoin ⦃ fun b => propInd (b = true) ⦄ := by
  vcgen
  simp [Lean.Order.rel_eq_le, propInd]

/-- The exact rule integrates against the answer measure of the sum, which reduces to the
coin's. -/
theorem triple_sum_query_lower : ⦃ 2⁻¹ ⦄ (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
    ⦃ fun (b : UnifCoin.Range (Sum.inr ())) => propInd (b = true) ⦄ := by
  vcgen
  simp only [Lean.Order.rel_eq_le]
  simp [propInd, MeasureTheory.lintegral_fintype, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply, MeasureTheory.Measure.count_apply_finite]

/-- A tail query whose postcondition has the coin's answer type `Bool`: core does not step it. -/
theorem triple_sum_query_coin_type : ⦃ 2⁻¹ ⦄ (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
    ⦃ fun b => propInd (b = true) ⦄ := by
  fail_if_success vcgen
  change ⦃ 2⁻¹ ⦄ (UnifCoin.query (Sum.inr ()) : OracleComp UnifCoin _)
    ⦃ fun (b : UnifCoin.Range (Sum.inr ())) => propInd (b = true) ⦄
  vcgen
  simp only [Lean.Order.rel_eq_le]
  simp [propInd, MeasureTheory.lintegral_fintype, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply, MeasureTheory.Measure.count_apply_finite]

end Lower

end Sum

end VCVioTest.ProgramLogic.CoreVCGen
