/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Integral.Quadratic

/-!
# Marginalized quadratic probability bounds

This file averages the quadratic bound of the forking lemma over a common first draw. Let
`mx : m X` be the common draw, for example key generation. For each output `x`, let `acc x ≤ 1` be
the probability that a run on `x` is accepted and `B x` the probability that the extractor
succeeds, with the pointwise bound `acc x * (acc x / q - hinv) ≤ B x`. In the forking lemma `q` is
the number of possible fork points and `hinv` is the inverse of the number of challenges. Write
`E[f]` for `∫⁻ x, f x ∂𝒟[mx]`. The lemmas show that the same bound holds for the averages:
`E[acc] * (E[acc] / q - hinv) ≤ E[B]`. The proof uses the Cauchy–Schwarz (Jensen) inequality
`E[acc]^2 ≤ E[acc^2]`.

The common draw may fail, and its output type may carry any measurable space, for example a
continuous one. Only `acc` needs to be almost-everywhere measurable, and both hypotheses need only
hold almost everywhere. Over a discrete output type the hypotheses can be stated pointwise.

## Main statements

* `OracleComp.EvalDist.marginalized_jensen_forking_bound`: the averaged bound, with
  almost-everywhere hypotheses.
* `OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete`: the same bound over a
  discrete output type, with pointwise hypotheses.
* `OracleComp.EvalDist.marginalized_jensen_forking_bound_map`: the same bound stated for the
  output measures of `acc <$> mx` and `B <$> mx`, with no measurable space on `X`.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v

namespace OracleComp.EvalDist

variable {m : Type u → Type v} [EvalDistSemantics m]

/-- **Averaged forking bound.** If `acc x ≤ 1` and `acc x * (acc x / q - hinv) ≤ B x` for almost
every output `x` of `mx`, then the same inequality holds for the integrals of `acc` and `B` under
`𝒟[mx]`. The function `acc` must be almost-everywhere measurable, and `mx` may fail. -/
lemma marginalized_jensen_forking_bound {X : Type u} [MeasurableSpace X] (mx : m X)
    (acc B : X → ENNReal) (q hinv : ENNReal) (hacc : AEMeasurable acc 𝒟[mx])
    (hacc_le : ∀ᵐ x ∂𝒟[mx], acc x ≤ 1)
    (hper : ∀ᵐ x ∂𝒟[mx], acc x * (acc x / q - hinv) ≤ B x) :
    (∫⁻ x, acc x ∂𝒟[mx]) * ((∫⁻ x, acc x ∂𝒟[mx]) / q - hinv) ≤ ∫⁻ x, B x ∂𝒟[mx] :=
  ENNReal.lintegral_mul_div_sub_le hacc q hinv hacc_le hper

/-- The averaged forking bound over a discrete output type, from the pointwise hypotheses
`acc x ≤ 1` and `acc x * (acc x / q - hinv) ≤ B x` for every `x`. -/
lemma marginalized_jensen_forking_bound_of_discrete {X : Type u} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (mx : m X) (acc B : X → ENNReal) (q hinv : ENNReal)
    (hacc_le : ∀ x, acc x ≤ 1) (hper : ∀ x, acc x * (acc x / q - hinv) ≤ B x) :
    (∫⁻ x, acc x ∂𝒟[mx]) * ((∫⁻ x, acc x ∂𝒟[mx]) / q - hinv) ≤ ∫⁻ x, B x ∂𝒟[mx] :=
  marginalized_jensen_forking_bound mx acc B q hinv Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall hacc_le) (Filter.Eventually.of_forall hper)

/-- The averaged forking bound stated for the output measures of `acc <$> mx` and `B <$> mx` on
`ℝ≥0∞`. The statement needs no measurable space on `X`: the proof uses the discrete one. -/
lemma marginalized_jensen_forking_bound_map {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {X : Type}
    (mx : m X) (acc B : X → ENNReal) (q hinv : ENNReal)
    (hacc_le : ∀ x, acc x ≤ 1) (hper : ∀ x, acc x * (acc x / q - hinv) ≤ B x) :
    (∫⁻ a, a ∂𝒟[acc <$> mx]) * ((∫⁻ a, a ∂𝒟[acc <$> mx]) / q - hinv) ≤
      ∫⁻ b, b ∂𝒟[B <$> mx] := by
  let : MeasurableSpace X := ⊤
  rw [lintegral_evalDist_map mx (f := acc) Measurable.of_discrete
    (g := fun a ↦ a) measurable_id,
    lintegral_evalDist_map mx (f := B) Measurable.of_discrete
      (g := fun b ↦ b) measurable_id]
  exact marginalized_jensen_forking_bound_of_discrete mx acc B q hinv hacc_le hper

end OracleComp.EvalDist
