/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.PRF

/-!
# Hidden-bit PRF distinguishers

A reduction to PRF security often draws a hidden bit `b`, runs a game `run b` that uses the
distinguisher's function oracle, and outputs whether the game's guess is `b`. In either world of
the PRF game its success probability is the average of the two branches in that world: the
probability that the game at bit `true` outputs `true` and the probability that the game at bit
`false` outputs `false`. If the two branches have the same output distribution in the ideal
world, comparing the two worlds bounds the gap between the branches in the real world by twice
the PRF advantage.

## Main statements

* `PRFScheme.prfRealExperiment_guessBit`: the success probability in the real world is
  `(p₁ + q₀) / 2`, where `p₁` is the probability that the game at bit `true` outputs `true` and
  `q₀` that the game at bit `false` outputs `false`, each in the real world.
* `PRFScheme.prfIdealExperiment_guessBit`: the same in the ideal world.
* `PRFScheme.absDiff_prfRealExperiment_eq_two_mul_prfAdvantage`: if the two branches output
  `true` with the same probability in the ideal world, the gap between them in the real world is
  twice the advantage of the hidden-bit distinguisher.
-/

public section

open OracleComp OracleSpec

namespace PRFScheme

variable {K D R : Type}

/-- A uniform hidden bit is guessed with the average probability of the two branches: the guess
`true` at bit `true` and the guess `false` at bit `false`. -/
private lemma prEvent_uniformBool_guess (f : Bool → ProbComp Bool) :
    Pr{let x ← (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let g ← f b
        return decide (g = b))}[x = true] =
      (Pr{let g ← f true}[g = true] + Pr{let g ← f false}[g = false]) / 2 := by
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_bool]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, bind_pure_comp,
    prEvent_map, decide_eq_true_eq]
  rw [ENNReal.div_eq_inv_mul, mul_add]
  norm_num

/-- **The hidden-bit distinguisher in the real world.** The distinguisher that draws a uniform bit
`b`, runs `run b` and outputs whether its guess is `b` outputs `true` in the real experiment with
probability `(p₁ + q₀) / 2`, where `p₁` is the probability that `run true` outputs `true` and `q₀`
that `run false` outputs `false`, each in the real experiment. -/
theorem prfRealExperiment_guessBit (prf : PRFScheme K D R) (run : Bool → PRFAdversary D R) :
    Pr{let g ← prf.prfRealExperiment (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (PRFOracleSpec D R) Bool)
        let g ← run b
        return decide (g = b) : OracleComp (PRFOracleSpec D R) Bool)}[g = true] =
      (Pr{let g ← prf.prfRealExperiment (run true)}[g = true] +
        Pr{let g ← prf.prfRealExperiment (run false)}[g = false]) / 2 := by
  rw [← prEvent_uniformBool_guess fun b => prf.prfRealExperiment (run b)]
  refine EvalDistEq.prEvent_eq ?_ _
  simp only [prfRealExperiment, simulateQ_bind, ← liftComp_eq_liftM,
    simulateQ_prfRealQueryImpl_liftComp, simulateQ_pure, bind_assoc]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- **The hidden-bit distinguisher in the ideal world.** The distinguisher that draws a uniform bit
`b`, runs `run b` and outputs whether its guess is `b` outputs `true` in the ideal experiment with
probability `(p₁ + q₀) / 2`, where `p₁` is the probability that `run true` outputs `true` and `q₀`
that `run false` outputs `false`, each in the ideal experiment. -/
theorem prfIdealExperiment_guessBit [DecidableEq D] [SampleableType R]
    (run : Bool → PRFAdversary D R) :
    Pr{let g ← prfIdealExperiment (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (PRFOracleSpec D R) Bool)
        let g ← run b
        return decide (g = b) : OracleComp (PRFOracleSpec D R) Bool)}[g = true] =
      (Pr{let g ← prfIdealExperiment (run true)}[g = true] +
        Pr{let g ← prfIdealExperiment (run false)}[g = false]) / 2 := by
  rw [← prEvent_uniformBool_guess fun b => prfIdealExperiment (run b)]
  congr 2
  simp only [prfIdealExperiment, simulateQ_bind, ← liftComp_eq_liftM,
    simulateQ_prfIdealQueryImpl_liftComp]
  simp

/-- **The hidden-bit reduction loses a factor of two.** If the two branches output `true` with the
same probability in the ideal world, the gap between their probabilities of outputting `true` in
the real world is twice the PRF advantage of the hidden-bit distinguisher. -/
theorem absDiff_prfRealExperiment_eq_two_mul_prfAdvantage [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (run : Bool → PRFAdversary D R)
    (hideal : Pr{let g ← prfIdealExperiment (run true)}[g = true] =
      Pr{let g ← prfIdealExperiment (run false)}[g = true]) :
    ENNReal.absDiff (Pr{let g ← prf.prfRealExperiment (run true)}[g = true])
        (Pr{let g ← prf.prfRealExperiment (run false)}[g = true]) =
      2 * prf.prfAdvantage (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (PRFOracleSpec D R) Bool)
        let g ← run b
        return decide (g = b) : OracleComp (PRFOracleSpec D R) Bool) := by
  rw [prfAdvantage_eq_absDiff, prfRealExperiment_guessBit, prfIdealExperiment_guessBit]
  simp only [← Bool.not_eq_true, prEvent_not_eq_one_sub, hideal]
  set p₁ := Pr{let g ← prf.prfRealExperiment (run true)}[g = true]
  set p₀ := Pr{let g ← prf.prfRealExperiment (run false)}[g = true]
  have hp₀ : p₀ + (1 - p₀) = 1 := add_tsub_cancel_of_le (prEvent_le_one _)
  have hsub (a b : ENNReal) : a + (1 - p₀) - (b + (1 - p₀)) = a - b := by
    rw [add_comm b, ← tsub_tsub, ENNReal.add_sub_cancel_right (by finiteness)]
  have h₁ := hsub p₁ p₀
  have h₀ := hsub p₀ p₁
  rw [hp₀] at h₁ h₀
  rw [add_tsub_cancel_of_le (prEvent_le_one _), ENNReal.absDiff, ENNReal.absDiff, mul_add,
    ENNReal.mul_sub (by simp), ENNReal.mul_sub (by simp),
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, h₁, h₀]

end PRFScheme
