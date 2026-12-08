/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.MeasureTheory.Measure.Bool

/-!
# Boolean guessing experiments under measure semantics

This file proves three facts about `Bool`-valued computations in any monad `m` with
`EvalDistSemantics m` and `LawfulEvalDistSemantics m`. The hypotheses are stated on the measures
`𝒟[·]`: a coin is fair when it returns `true` and `false` with probability `1 / 2` each, and a
computation is lossless when its measure is a probability measure.

In the guessing game, a fair `coin` picks a hidden bit `b`, the game runs `real` when `b` is
`true` and `rand` otherwise, and the guess `z` wins when `b == z`. If `real` and `rand` are
lossless, the bias of the game equals the distance between `real` and `rand`. Here
`MeasureTheory.Measure.boolBias` of the game is `|Pr[b == z] - Pr[b != z]|`, twice the textbook
advantage `|Pr[b == z] - 1/2|`, and `MeasureTheory.Measure.boolDist` is the absolute difference
of the probabilities that `real` and `rand` return `true`.

## Main statements

* `evalDist_boolBias_bind_coin`: the bias of the guessing game equals the distance between its
  two lossless branches.
* `evalDist_eq_of_prEvent_le`: if a lossless `mx` is at most as likely as a lossless `my` to
  return `true`, and also at most as likely to return `false`, then `mx` and `my` have the same
  measure.
* `boolDist_evalDist_eq_absDiff`: the Boolean distance of two computations is the absolute
  difference of their probabilities of returning `true`.
-/

public section

open MeasureTheory

universe v

/-- In the game that flips a fair `coin` to a bit `b`, runs `real` if `b` is `true` and `rand`
otherwise, and outputs `b == z` for the result `z`, the bias `|Pr[true] - Pr[false]|` of the
output equals `|Pr[real = true] - Pr[rand = true]|`. Both branches must be lossless. -/
theorem evalDist_boolBias_bind_coin {m : Type → Type v} [Monad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (coin real rand : m Bool) [IsProbabilityMeasure 𝒟[real]] [IsProbabilityMeasure 𝒟[rand]]
    (htrue : 𝒟[coin] {true} = 1 / 2) (hfalse : 𝒟[coin] {false} = 1 / 2) :
    (𝒟[do
      let b ← coin
      let z ← if b then real else rand
      pure (b == z)]).boolBias = (𝒟[real]).boolDist 𝒟[rand] := by
  have hgame :
      𝒟[do
        let b ← coin
        let z ← if b then real else rand
        pure (b == z)] =
        𝒟[coin].bind fun b ↦
          (if b then 𝒟[real] else 𝒟[rand]).bind fun z ↦ Measure.dirac (b == z) := by
    rw [evalDist_bind_of_discrete]
    apply Measure.bind_congr_right
    filter_upwards [] with b
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, evalDist_bind_of_discrete,
      evalDist_pure]
  rw [hgame]
  exact Measure.boolBias_bind_coin 𝒟[coin] 𝒟[real] 𝒟[rand]
    htrue hfalse (by simp) (by simp)

/-- The Boolean distance of two computations is the absolute difference of their probabilities of
returning `true`. -/
theorem boolDist_evalDist_eq_absDiff {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (mx my : m Bool) :
    𝒟[mx].boolDist 𝒟[my] =
      ENNReal.absDiff (Pr{let x ← mx}[x = true]) (Pr{let x ← my}[x = true]) := by
  rw [Measure.boolDist, prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]

/-- If a lossless `mx` is at most as likely as a lossless `my` to return `true`, and also at most
as likely to return `false`, then `𝒟[mx] = 𝒟[my]`. Under a probability measure the mass of each
bit is one minus the mass of the other. The two inequalities are therefore equalities. -/
theorem evalDist_eq_of_prEvent_le {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {mx my : m Bool}
    [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]]
    (ht : Pr{let x ← mx}[x = true] ≤ Pr{let x ← my}[x = true])
    (hf : Pr{let x ← mx}[x = false] ≤ Pr{let x ← my}[x = false]) : 𝒟[mx] = 𝒟[my] := by
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton] at ht hf
  have hx := Measure.apply_true_add_apply_false_eq_one 𝒟[mx]
  have hy := Measure.apply_true_add_apply_false_eq_one 𝒟[my]
  have htrue : 𝒟[mx] {true} = 𝒟[my] {true} := by
    refine le_antisymm ht ?_
    rw [ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hx,
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hy]
    exact tsub_le_tsub_left hf 1
  have hfalse : 𝒟[mx] {false} = 𝒟[my] {false} := by
    rw [add_comm] at hx hy
    rw [ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hx,
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hy, htrue]
  exact Measure.ext_of_singleton fun x => by cases x <;> assumption
