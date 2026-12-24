/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.ProbabilityNotation
public import PolyFun.Control.Monad.Measure.Lossless
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import VCVio.EvalDist.Defs.Measure.Core
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Data.Fintype.Sets

/-!
# Conditional branches under measure semantics

This file computes the measure of a computation that branches on a condition:
`mx >>= fun x => if p x then yes else no`. Its measure is the mixture of `𝒟[yes]` and
`𝒟[no]` weighted by `Pr{let x ← mx}[p x]` and `Pr{let x ← mx}[¬p x]`, the probabilities that
`mx` succeeds with an output satisfying `p` or `¬p`. The mass that `mx` loses goes to neither
branch, and the laws hold for computations that can fail. The measures come from
`EvalDistSemantics m` with `LawfulEvalDistSemantics m`. The type of `mx`'s results needs no
measurable space, because only the condition `p x` is observed.

## Main statements

* `evalDist_bind_prop`: branching on a `Prop`-valued computation mixes the two branch measures,
  weighted by the masses it puts on `True` and `False`.
* `evalDist_bind_ite`: branching on `p x` after `mx` mixes the branch measures, weighted by
  the probabilities of `p x` and `¬p x`.
* `prEvent_bind_ite`: the same mixture for the probability of an event.
* `prEvent_add_prEvent_not`: the probabilities of `p x` and `¬p x` add up to the total mass of
  `p <$> mx`, which is below one when `mx` can fail.
* `evalDist.isProbabilityMeasure_bind_ite`: lossless branches after a lossless condition give a
  lossless computation.
-/

public section

open MeasureTheory

universe v

variable {m : Type → Type v} [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]

open scoped Classical in
/-- Branching on the result of `selector : m Prop` gives the mixture of `𝒟[yes]` and `𝒟[no]`
weighted by the masses `𝒟[selector]` puts on `True` and on `False`. Mass that `selector` loses
goes to neither branch. -/
theorem evalDist_bind_prop {β : Type} [MeasurableSpace β]
    (selector : m Prop) (yes no : m β) :
    𝒟[selector >>= fun p ↦ if p then yes else no] =
      𝒟[selector] {True} • 𝒟[yes] + 𝒟[selector] {False} • 𝒟[no] := by
  classical
  rw [evalDist_bind_of_discrete]
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp [Fintype.univ_Prop, mul_comm]

variable [LawfulMonad m]

/-- An observation's negation is the false mass of the same propositional selector. -/
theorem prEvent_not_eq_apply_false {α : Type} (mx : m α) (p : α → Prop) :
    Pr{let x ← mx}[¬p x] = 𝒟[p <$> mx] {False} := by
  calc
    _ = Pr{let b ← p <$> mx}[¬b] := by rw [Functor.map_map]
    _ = 𝒟[p <$> mx] {b | ¬b} := prEvent_eq_evalDist_of_discrete _ _
    _ = _ := by congr 1; ext b; simp

/-- The probabilities of `p x` and `¬p x` after `mx` add up to the total mass of `p <$> mx`,
which is below one when `mx` can fail. -/
theorem prEvent_add_prEvent_not {α : Type} (mx : m α) (p : α → Prop) :
    Pr{let x ← mx}[p x] + Pr{let x ← mx}[¬p x] = 𝒟[p <$> mx] Set.univ := by
  rw [prEvent_eq_evalDist_map, prEvent_not_eq_apply_false]
  rw [← measure_union (by simp) (measurableSet_singleton False)]
  congr 1
  ext b
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact (Classical.em b).imp (fun hb ↦ propext (iff_true_intro hb))
    (fun hb ↦ propext (iff_false_intro hb))

/-- Branching on `p x` after `mx` gives the mixture of `𝒟[yes]` and `𝒟[no]` weighted by
`Pr{let x ← mx}[p x]` and `Pr{let x ← mx}[¬p x]`. The result type of `mx` needs no measurable
space. -/
theorem evalDist_bind_ite {α β : Type} [MeasurableSpace β]
    (mx : m α) (p : α → Prop) [DecidablePred p] (yes no : m β) :
    𝒟[mx >>= fun x ↦ if p x then yes else no] =
      Pr{let x ← mx}[p x] • 𝒟[yes] + Pr{let x ← mx}[¬p x] • 𝒟[no] := by
  classical
  calc
    _ = 𝒟[(p <$> mx) >>= fun b ↦ if b then yes else no] := by
      simp only [bind_map_left]
      congr 1
      apply bind_congr
      intro x
      by_cases hx : p x <;> simp [hx]
    _ = _ := by
      rw [evalDist_bind_prop, prEvent_not_eq_apply_false, evalDist_singleton_true]

/-- Measurable selector measures and branch measures give a measurable conditional family.
The family can be bundled by `evalDistKernel`; discarded source values need no measurable space.
-/
@[fun_prop]
theorem measurable_evalDist_bind_ite {ρ : Type*} {α β : Type}
    [MeasurableSpace ρ] [MeasurableSpace β]
    (mx : ρ → m α) (p : ρ → α → Prop) [∀ r, DecidablePred (p r)] (yes no : ρ → m β)
    (hobs : Measurable fun r ↦ 𝒟[p r <$> mx r])
    (hyes : Measurable fun r ↦ 𝒟[yes r]) (hno : Measurable fun r ↦ 𝒟[no r]) :
    Measurable fun r ↦ 𝒟[mx r >>= fun x ↦ if p r x then yes r else no r] := by
  simp_rw [evalDist_bind_ite, prEvent_not_eq_apply_false, prEvent_eq_evalDist_map]
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact (((Measure.measurable_coe (measurableSet_singleton True)).comp hobs).mul
    ((Measure.measurable_coe hs).comp hyes)).add
    (((Measure.measurable_coe (measurableSet_singleton False)).comp hobs).mul
      ((Measure.measurable_coe hs).comp hno))

/-- If `p <$> mx`, `yes` and `no` are lossless (have total mass one), then so is the
computation that branches on `p x` after `mx`. The output type of the branches may carry any
measurable space, and the result type of `mx` needs none. -/
theorem evalDist.isProbabilityMeasure_bind_ite {α β : Type} [MeasurableSpace β]
    (mx : m α) (p : α → Prop) [DecidablePred p] [IsProbabilityMeasure 𝒟[p <$> mx]]
    (yes no : m β) [IsProbabilityMeasure 𝒟[yes]] [IsProbabilityMeasure 𝒟[no]] :
    IsProbabilityMeasure 𝒟[mx >>= fun x ↦ if p x then yes else no] := by
  constructor
  rw [evalDist_bind_ite]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (prEvent_add_prEvent_not mx p).trans (measure_univ)

/-- The probability of an event `q` after branching on `p x` is the probability of `q` after
`yes` times the probability of `p x`, plus the probability of `q` after `no` times the
probability of `¬p x`. The two weights need not sum to one. -/
theorem prEvent_bind_ite {α β : Type} (mx : m α) (p : α → Prop) [DecidablePred p]
    (yes no : m β) (q : β → Prop) :
    Pr{let y ← mx >>= fun x ↦ if p x then yes else no}[q y] =
      Pr{let x ← mx}[p x] * Pr{let y ← yes}[q y] +
        Pr{let x ← mx}[¬p x] * Pr{let y ← no}[q y] := by
  rw [prEvent_def, map_bind]
  simp_rw [apply_ite (Functor.map q)]
  rw [evalDist_bind_ite]
  simp only [add_apply, smul_apply, smul_eq_mul, evalDist_singleton_true]

/-- A continuation event that is constant on an observed condition and zero otherwise factors
through that condition's probability. The reference event may have a different output type. -/
theorem prEvent_bind_eq_mul_of_ite {α β γ : Type}
    (mx : m α) (f : α → m β) (p : α → Prop) [DecidablePred p] (q : β → Prop)
    (my : m γ) (r : γ → Prop)
    (h : ∀ x,
      Pr{
        let y ← f x}[q y] = if p x then Pr{
        let z ← my}[r z] else 0) :
    Pr{let y ← mx >>= f}[q y] = Pr{let x ← mx}[p x] * Pr{let z ← my}[r z] := by
  calc
    _ = Pr{let b ← mx >>= fun x ↦ if p x then r <$> my else pure False}[b] := by
      rw [prEvent_bind_congr mx f (fun x ↦ if p x then r <$> my else pure False) q id (by
          intro x
          rw [h]
          split_ifs <;> simp), id_map]
    _ = _ := by
      rw [prEvent_def, evalDist_bind_ite]
      simp only [add_apply, smul_apply, smul_eq_mul, ← prEvent_def]
      simp
