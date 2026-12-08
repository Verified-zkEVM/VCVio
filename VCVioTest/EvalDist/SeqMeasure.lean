/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.Monad.Seq.Measure
public import VCVio.EvalDist.IndepProductMeasure
public import PolyFun.Control.Monad.Measure.Deterministic
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Control.Except
public import ToMathlib.Control.Option
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.GRewrite

/-!
# Applicative and finite-product canaries

Sequencing laws preserve successful mass on arbitrary measurable spaces. Lossless factors
propagate their probability certificates, while potentially failing factors retain their mass
in events. The automation checks exercise `simp` and `grind` without a discrete distribution
backend or operational support hypotheses.
-/

public section

open MeasureTheory

-- Fails if this module's imports pull in Mathlib's `PMF`, which VCVio's probability layer does not
-- use (gotcha 10).
run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "sequencing unexpectedly imports PMF"

namespace VCVioTest.SeqMeasure

universe u v

section measures

variable {m : Type u → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type u}
  [MeasurableSpace α] [MeasurableSpace β]
  (mx : m α) (my : m β)

example : 𝒟[Prod.mk <$> mx <*> my] = 𝒟[mx].prod 𝒟[my] := by simp

example : 𝒟[Prod.mk <$> mx <*> my] = 𝒟[mx].prod 𝒟[my] := by grind

example : 𝒟[mx <* my] = 𝒟[my] Set.univ • 𝒟[mx] := by simp

example : 𝒟[mx <* my] = 𝒟[my] Set.univ • 𝒟[mx] := by grind

example : 𝒟[mx *> my] = 𝒟[mx] Set.univ • 𝒟[my] := by simp

example : 𝒟[mx *> my] = 𝒟[mx] Set.univ • 𝒟[my] := by grind

-- The only checks that `IsProbabilityMeasure` is found for the applicative pairing, `<*` and `*>`
-- at an abstract monad, from lossless factors.
example [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[Prod.mk <$> mx <*> my] := inferInstance

example [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[mx <* my] := inferInstance

example [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[mx *> my] := inferInstance

-- `Fin.mOfFn` at `m : Type u → Type v`: its law is a universe canary, which fails if
-- `evalDist_mOfFn` is restricted to monads on `Type`, and its total mass under lossless factors
-- closes by `simp`.
example (n : ℕ) (g : Fin n → m α) :
    𝒟[Fin.mOfFn n g] = Measure.pi fun i ↦ 𝒟[g i] := evalDist_mOfFn n g

-- The only check that `IsProbabilityMeasure` is found for `Fin.mOfFn` at an abstract monad.
example (n : ℕ) (g : Fin n → m α) [∀ i, IsProbabilityMeasure 𝒟[g i]] :
    IsProbabilityMeasure 𝒟[Fin.mOfFn n g] := inferInstance

example (n : ℕ) (g : Fin n → m α) [∀ i, IsProbabilityMeasure 𝒟[g i]] :
    𝒟[Fin.mOfFn n g] Set.univ = 1 := by simp

end measures

section events

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}

example [MeasurableSpace β] (mx : m α) (my : m β) (p : α → Prop) :
    Pr{let x ← mx <* my}[p x] = 𝒟[my] Set.univ * Pr{let x ← mx}[p x] := by simp

example [MeasurableSpace β] (mx : m α) (my : m β) (p : α → Prop) :
    Pr{let x ← mx <* my}[p x] = 𝒟[my] Set.univ * Pr{let x ← mx}[p x] := by grind

example [MeasurableSpace α] (mx : m α) (my : m β) (p : β → Prop) :
    Pr{let y ← mx *> my}[p y] = 𝒟[mx] Set.univ * Pr{let y ← my}[p y] := by simp

example [MeasurableSpace α] (mx : m α) (my : m β) (p : β → Prop) :
    Pr{let y ← mx *> my}[p y] = 𝒟[mx] Set.univ * Pr{let y ← my}[p y] := by grind

end events

section finite

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α ι : Type}
  [MeasurableSpace α] [Fintype ι]

-- `Fintype.mPi` with the monad's universe `v` free: its law is a universe canary, which fails if
-- `evalDist_mPi` fixes `v = 0`, and its total mass under lossless factors closes by `simp`.
example (g : ι → m α) : 𝒟[Fintype.mPi g] = Measure.pi fun i ↦ 𝒟[g i] := evalDist_mPi g

-- The only check that `IsProbabilityMeasure` is found for `Fintype.mPi` at an abstract monad.
example (g : ι → m α) [∀ i, IsProbabilityMeasure 𝒟[g i]] :
    IsProbabilityMeasure 𝒟[Fintype.mPi g] := inferInstance

example (g : ι → m α) [∀ i, IsProbabilityMeasure 𝒟[g i]] :
    𝒟[Fintype.mPi g] Set.univ = 1 := by simp

end finite

-- Concrete carriers: the product law reaches `simp` for `Id` at the non-discrete `ℝ`, and in
-- `Option` a failing discarded factor zeroes the event (`0`, not `1`).
example (mx my : Id ℝ) : 𝒟[Prod.mk <$> mx <*> my] = 𝒟[mx].prod 𝒟[my] := by simp

example : Pr{let x ← (some 7 : Option ℕ) <* (none : Option ℝ)}[x = 7] = 0 := by simp

end VCVioTest.SeqMeasure
