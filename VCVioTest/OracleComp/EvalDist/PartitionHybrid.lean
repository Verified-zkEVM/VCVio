/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.EvalDist.PartitionHybrid
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Checks for hybrid arguments on Boolean games

Checks of the partition hybrid of `VCVio/OracleComp/EvalDist/PartitionHybrid.lean` and of the bias
telescope `MeasureTheory.Measure.boolBias_le_add_two_mul_sum_range`. Each bound holds with equality
at an instance where it is not zero.
-/

public section

open MeasureTheory OracleComp.PartitionHybrid
open scoped ENNReal

namespace VCVioTest.PartitionHybrid

/-! ## Bias telescope

The bound is attained by the sequence that starts `pure true`, `$ᵗ Bool`. The biases are `1` and
`0`, and the distance is `1 / 2`, so the factor `2` cannot be lowered. -/

example (H : ℕ → ProbComp Bool) (h₀ : H 0 = pure true) (h₁ : H 1 = $ᵗ Bool) :
    𝒟[H 0].boolBias =
      𝒟[H 1].boolBias + 2 * ∑ k ∈ Finset.range 1, 𝒟[H k].boolDist 𝒟[H (k + 1)] := by
  have (k : ℕ) : IsProbabilityMeasure 𝒟[H k] := ⟨OracleComp.evalDist_apply_univ_eq_one _⟩
  have half : ENNReal.absDiff 1 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.absDiff, ENNReal.one_sub_inv_two, tsub_eq_zero_of_le (by norm_num), add_zero]
  refine le_antisymm (Measure.boolBias_le_add_two_mul_sum_range (fun k ↦ 𝒟[H k]) 1) ?_
  simp [h₀, h₁, Measure.boolBias, Measure.boolDist, half,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-! ## Partition hybrid

The first phase draws a fair bit, which is also the tag. On the tag `true` the two games return
`true` and `false`, and on the tag `false` both return `true`. Their distance is `1 / 2`, all of it
from the tag `true`. The fallback game is `pure false`, not a fair coin. -/

/-- The game that returns `b` when the drawn bit is `true`, and `true` otherwise. -/
def out (b tag : Bool) : ProbComp Bool := pure (if tag then b else true)

/-- A game that starts with a fair bit returns `true` with the average of the two probabilities. -/
private theorem evalDist_coin_bind (f : Bool → ProbComp Bool) :
    𝒟[($ᵗ Bool) >>= f] {true} = (𝒟[f true] {true} + 𝒟[f false] {true}) / 2 := by
  rw [← ProbComp.evalDist_uniformBool_ite_apply _ _ (measurableSet_singleton true)]
  congr 3 with b
  cases b <;> rfl

/-- The two games are at distance `1 / 2`. -/
theorem boolDist_out :
    𝒟[($ᵗ Bool) >>= out true].boolDist 𝒟[($ᵗ Bool) >>= out false] = 2⁻¹ := by
  have half : ENNReal.absDiff 1 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.absDiff, ENNReal.one_sub_inv_two, tsub_eq_zero_of_le (by norm_num), add_zero]
  simp [Measure.boolDist, evalDist_coin_bind, out, half, one_add_one_eq_two,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

/-- Only the single-tag games at `true` differ, and they are at distance `1 / 2`. -/
theorem boolDist_hybridOnly (t : Bool) :
    𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out true) t].boolDist
      𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out false) t] = if t then 2⁻¹ else 0 := by
  cases t <;> simp [hybridOnly, Measure.boolDist, evalDist_coin_bind, out]

/-- The bound over both tags is attained, and it is not zero. -/
example : 𝒟[($ᵗ Bool) >>= out true].boolDist 𝒟[($ᵗ Bool) >>= out false] =
    ∑ t ∈ ({true, false} : Finset Bool),
      𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out true) t].boolDist
        𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out false) t] := by
  refine le_antisymm (boolDist_bind_le_sum_of_forall_mem _ _ _ _ _ _ _ _ (by simp) (by simp)) ?_
  simp [boolDist_out, boolDist_hybridOnly]

/-- The bound needs every tag: without the tag `true` its right-hand side is `0`. -/
example : ¬ 𝒟[($ᵗ Bool) >>= out true].boolDist 𝒟[($ᵗ Bool) >>= out false] ≤
    ∑ t ∈ ({false} : Finset Bool),
      𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out true) t].boolDist
        𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out false) t] := by
  simp [boolDist_out, boolDist_hybridOnly]

/-- The tag `false` can be left out when the partition hybrids on `{true}` agree. Here both games
return `true` on the tag `false`, so one term of the sum is enough. -/
example : 𝒟[($ᵗ Bool) >>= out true].boolDist 𝒟[($ᵗ Bool) >>= out false] ≤
    𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out true) true].boolDist
      𝒟[hybridOnly (pure false) ($ᵗ Bool) id (out false) true] := by
  refine (boolDist_bind_le_sum_of_evalDist_hybrid_eq (pure false) _ id _ _ id _ {true} ?_).trans_eq
    (Finset.sum_singleton _ _)
  congr 1
  refine bind_congr fun b ↦ ?_
  cases b <;> rfl

/-- The oracle specification, the two first phases and the type of tags are arbitrary: here the
oracle and the tags live in `Type 1`, and the first phases return different types. -/
example {ι : Type 1} {spec : OracleSpec.{1, 0} ι} [OracleSpec.AnswerMeasure spec]
    (fallback : OracleComp spec Bool) (run₀ : OracleComp spec Bool) (run₁ : OracleComp spec Unit)
    (out₀ : Bool → OracleComp spec Bool) (out₁ : Unit → OracleComp spec Bool) (t : ULift.{1} Bool) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] ≤ ∑ s ∈ {⟨true⟩, ⟨false⟩},
      𝒟[hybridOnly fallback run₀ ULift.up out₀ s].boolDist
        𝒟[hybridOnly fallback run₁ (fun _ ↦ t) out₁ s] :=
  boolDist_bind_le_sum_of_forall_mem _ _ _ _ _ _ _ _ (fun a _ ↦ by cases a <;> simp)
    (fun _ _ ↦ by obtain ⟨_ | _⟩ := t <;> simp)

end VCVioTest.PartitionHybrid
