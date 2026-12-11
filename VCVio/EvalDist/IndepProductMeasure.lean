/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.Kernel
public import ToMathlib.Control.Monad.Fold
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn

/-!
# Independent products denote product measures

`Fin.mOfFn n g` runs the computations `g 0, …, g (n - 1)` in order and collects their results as
a function `Fin n → α`. `FinEnum.mPi f` does the same for a family `f : ι → m α`, in the order
that the `FinEnum ι` instance stores, and `Fintype.mPi f` is `FinEnum.mPi f` in the order of the
enumeration `Fintype.equivFin ι` (`Fintype.finEnum`). The family is fixed before the run, and no
computation reads the result of another. In this sense the factors are independent.
This file proves that the measure `𝒟[·]` of such a product is Mathlib's product measure
`MeasureTheory.Measure.pi` of the measures of the factors.

The measures come from `EvalDistSemantics m` with `LawfulEvalDistSemantics m`. The product laws
allow every factor to lose mass. The total mass of the product is the product of the
factors' total masses, and the measure of one coordinate is the measure of its factor scaled by
the total masses of all other factors. The coordinate equals its factor's measure when every
factor is lossless (has total mass one). Observing each coordinate through a function gives the
product of the observed factors and needs a measurable space only on the observed type
(`evalDist_map_coord_mPi`).

## Main statements

* `evalDist_mOfFn`, `FinEnum.evalDist_mPi`, `evalDist_mPi`: the measure of an independent product
  is the product of the factors' measures.
* `evalDist_mPi_uniformOn_pi`: if each factor is uniform on a set, the product is uniform on
  the product set.
* `evalDist_map_eval_mPi_eq_smul`: the measure of coordinate `i` is the measure of `f i` scaled
  by the total masses of the other factors.
* `evalDist.instIsProbabilityMeasureMPi`: a product of lossless factors is lossless.
* `List.mapM_evalDistEq_map_mPi`: running a family along a list that lists every index exactly
  once has the same distribution as running `Fintype.mPi` and reading the results off along the
  list.
* `measurable_evalDist_mPi`: a measurable family of factors gives a measurable family of products.

## Implementation notes

`evalDist_mOfFn` is proved by induction on `n` from the pair law `evalDist_pair` and the
measurable equivalence between a function on `Fin (n + 1)` and its head and tail
(`MeasurableEquiv.piFinSuccAbove`). Reindexing along any enumeration `Fin n ≃ ι`
(`evalDist_map_arrowCongr_mOfFn`) gives `FinEnum.evalDist_mPi`. The product laws of this file are
proved for `FinEnum.mPi`, and those for `Fintype.mPi` are their instances at `Fintype.finEnum`; the
enumeration laws `Fin.mOfFn_evalDistEq_map_mPi` and `List.mapM_evalDistEq_map_mPi` are stated for
`Fintype.mPi` only. Statements whose products range over the indices take `[Fintype ι]` beside
`[FinEnum ι]`, so that the products are over the caller's `Fintype` instance; the `FinEnum`
instance only orders the sequencing.
The coordinate laws use `MeasureTheory.Measure.pi_map_eval`. The measurability laws assemble
the product from kernel products of `evalDistKernel`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

universe u v w

section mOfFn

variable {α : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  [MeasurableSpace α]

/-- The measure of `Fin.mOfFn n g`, which runs `g 0, …, g (n - 1)` in order, is the product
measure of the measures `𝒟[g i]`. The factors may lose mass. -/
theorem evalDist_mOfFn (n : ℕ) (g : Fin n → m α) :
    𝒟[Fin.mOfFn n g] = Measure.pi fun i ↦ 𝒟[g i] := by
  induction n with
  | zero =>
      simpa [Fin.mOfFn] using
        (Measure.pi_of_empty (fun i : Fin 0 ↦ 𝒟[g i]) Fin.elim0).symm
  | succ n ih =>
      let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0
      apply (MeasurableEquiv.map_measurableEquiv_injective e)
      calc
        (𝒟[Fin.mOfFn (n + 1) g]).map e =
            𝒟[e <$> Fin.mOfFn (n + 1) g] :=
          (evalDist_map (Fin.mOfFn (n + 1) g) e.measurable).symm
        _ = 𝒟[do
              let a ← g 0
              let rest ← Fin.mOfFn n (fun i ↦ g i.succ)
              return (a, rest)] := by
          congr 1
          simp [Fin.mOfFn, e, monad_norm]
        _ = 𝒟[g 0].prod 𝒟[Fin.mOfFn n (fun i ↦ g i.succ)] :=
          evalDist_pair (g 0) (Fin.mOfFn n fun i ↦ g i.succ)
        _ = 𝒟[g 0].prod (Measure.pi fun i : Fin n ↦ 𝒟[g i.succ]) := by rw [ih]
        _ = (Measure.pi fun i : Fin (n + 1) ↦ 𝒟[g i]).map e := by
          simpa [e] using
            (measurePreserving_piFinSuccAbove
              (fun i : Fin (n + 1) ↦ 𝒟[g i]) 0).map_eq.symm

/-- Independent draws, each uniform on its own set, denote the uniform measure on the
corresponding product set. -/
theorem evalDist_mOfFn_uniformOn_pi [Finite α] [MeasurableSingletonClass α]
    (n : ℕ) (g : Fin n → m α)
    (s : Fin n → Set α) (hg : ∀ i, 𝒟[g i] = uniformOn (s i)) :
    𝒟[Fin.mOfFn n g] = uniformOn (Set.univ.pi s) := by
  rw [evalDist_mOfFn]
  simp_rw [hg]
  exact uniformOn_pi.symm

/-- A constant family with uniform output measure denotes the uniform measure on its tuple
space. -/
theorem evalDist_mOfFn_const_uniform [Finite α] [MeasurableSingletonClass α]
    (n : ℕ) (mx : m α)
    (h : 𝒟[mx] = uniformOn Set.univ) :
    𝒟[Fin.mOfFn n (fun _ ↦ mx)] = uniformOn Set.univ := by
  simpa using evalDist_mOfFn_uniformOn_pi n (fun _ ↦ mx) (fun _ ↦ Set.univ) (fun _ ↦ h)

/-- The success mass of independent draws is the product of their success masses. -/
@[simp]
theorem evalDist_mOfFn_apply_univ (n : ℕ) (g : Fin n → m α) :
    𝒟[Fin.mOfFn n g] Set.univ = ∏ i, 𝒟[g i] Set.univ := by
  rw [evalDist_mOfFn, Measure.pi_univ]

/-- Independent products of lossless computations are lossless. -/
instance evalDist.instIsProbabilityMeasureMOfFn (n : ℕ) (g : Fin n → m α)
    [∀ i, IsProbabilityMeasure 𝒟[g i]] : IsProbabilityMeasure 𝒟[Fin.mOfFn n g] := by
  rw [evalDist_mOfFn]
  infer_instance

/-- A coordinate marginal retains the total masses of the other independent factors. -/
theorem evalDist_map_eval_mOfFn_eq_smul (n : ℕ) (g : Fin n → m α) (i : Fin n) :
    (𝒟[Fin.mOfFn n g]).map (Function.eval i) =
      (∏ j ∈ Finset.univ.erase i, 𝒟[g j] Set.univ) • 𝒟[g i] := by
  rw [evalDist_mOfFn, Measure.pi_map_eval]

/-- Reading off one coordinate of an independent product recovers that factor's denotation
when all factors have full mass. -/
theorem evalDist_map_eval_mOfFn (n : ℕ) (g : Fin n → m α)
    (hg : ∀ i, 𝒟[g i] Set.univ = 1)
    (i : Fin n) : (𝒟[Fin.mOfFn n g]).map (Function.eval i) = 𝒟[g i] := by
  rw [evalDist_map_eval_mOfFn_eq_smul]
  simp [hg]

end mOfFn

section mPi

universe v'

variable {α : Type} {m : Type → Type v'} [Monad m] [LawfulMonad m] {ι : Type}
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  [MeasurableSpace α]

/-- Running a family along any enumeration `e : Fin n ≃ ι` of its index type, and reading the
results back as a function on `ι`, denotes the product measure of the family's denotations. -/
theorem evalDist_map_arrowCongr_mOfFn [Fintype ι] {n : ℕ} (e : Fin n ≃ ι) (f : ι → m α) :
    𝒟[Equiv.arrowCongr e (Equiv.refl α) <$> Fin.mOfFn n fun k ↦ f (e k)] =
      Measure.pi fun i ↦ 𝒟[f i] := by
  have hfun : (⇑(Equiv.arrowCongr e (Equiv.refl α))) =
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e)) := by
    funext w i
    simp [Equiv.arrowCongr, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfun, evalDist_map _ (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e).measurable,
    evalDist_mOfFn]
  exact Measure.pi_map_piCongrLeft e (fun i ↦ 𝒟[f i])

namespace FinEnum

variable [FinEnum ι]

/-- The independent product of a family of computations, sequenced in the order of a `FinEnum`
instance, denotes the product measure of their denotations. The factors may lose mass. -/
theorem evalDist_mPi [Fintype ι] (f : ι → m α) : 𝒟[FinEnum.mPi f] = Measure.pi fun i ↦ 𝒟[f i] :=
  evalDist_map_arrowCongr_mOfFn (FinEnum.equiv (α := ι)).symm f

/-- A family, uniform on potentially different sets, denotes the uniform measure on their product
set. -/
theorem evalDist_mPi_uniformOn_pi [Finite α] [MeasurableSingletonClass α] (f : ι → m α)
    (s : ι → Set α) (hf : ∀ i, 𝒟[f i] = uniformOn (s i)) :
    𝒟[FinEnum.mPi f] = uniformOn (Set.univ.pi s) := by
  rw [evalDist_mPi]
  simp_rw [hf]
  exact uniformOn_pi.symm

/-- A constant family with uniform output measure denotes the uniform measure on its product
space. -/
theorem evalDist_mPi_const_uniform [Finite α] [MeasurableSingletonClass α] (mx : m α)
    (h : 𝒟[mx] = uniformOn Set.univ) :
    𝒟[FinEnum.mPi (fun _ : ι ↦ mx)] = uniformOn Set.univ := by
  simpa using evalDist_mPi_uniformOn_pi (fun _ ↦ mx) (fun _ ↦ Set.univ) (fun _ ↦ h)

/-- The success mass of an independent family factors over its indices. -/
@[simp]
theorem evalDist_mPi_apply_univ [Fintype ι] (f : ι → m α) :
    𝒟[FinEnum.mPi f] Set.univ = ∏ i, 𝒟[f i] Set.univ := by
  rw [evalDist_mPi, Measure.pi_univ]

/-- If every factor `f i` is lossless, then `FinEnum.mPi f` is lossless. -/
instance _root_.evalDist.instIsProbabilityMeasureFinEnumMPi (f : ι → m α)
    [∀ i, IsProbabilityMeasure 𝒟[f i]] : IsProbabilityMeasure 𝒟[FinEnum.mPi f] := by
  rw [evalDist_mPi]
  infer_instance

/-- The measure of coordinate `i` of `FinEnum.mPi f` is `𝒟[f i]` scaled by the product of the
total masses of the other factors. -/
theorem evalDist_map_eval_mPi_eq_smul [Fintype ι] [DecidableEq ι] (f : ι → m α) (i : ι) :
    (𝒟[FinEnum.mPi f]).map (Function.eval i) =
      (∏ j ∈ Finset.univ.erase i, 𝒟[f j] Set.univ) • 𝒟[f i] := by
  rw [evalDist_mPi, Measure.pi_map_eval]

/-- Reading off one coordinate of an independent product recovers that factor's denotation when
every factor has full mass. -/
theorem evalDist_map_eval_mPi (f : ι → m α) (hf : ∀ i, 𝒟[f i] Set.univ = 1) (i : ι) :
    (𝒟[FinEnum.mPi f]).map (Function.eval i) = 𝒟[f i] := by
  classical
  rw [evalDist_map_eval_mPi_eq_smul]
  simp [hf]

/-- Integrating one coordinate retains the other factors' success masses. -/
theorem lintegral_evalDist_mPi_coord_eq_mul [Fintype ι] [DecidableEq ι] (f : ι → m α) (i : ι)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (v i) ∂𝒟[FinEnum.mPi f]) =
      (∏ j ∈ Finset.univ.erase i, 𝒟[f j] Set.univ) * ∫⁻ x, g x ∂𝒟[f i] := by
  rw [← lintegral_map hg (measurable_pi_apply i), evalDist_map_eval_mPi_eq_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Integrating a function of one coordinate only requires its marginal distribution. -/
theorem lintegral_evalDist_mPi_coord (f : ι → m α)
    (hf : ∀ i, 𝒟[f i] Set.univ = 1) (i : ι)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (v i) ∂𝒟[FinEnum.mPi f]) = ∫⁻ x, g x ∂𝒟[f i] := by
  rw [← lintegral_map hg (measurable_pi_apply i), evalDist_map_eval_mPi f hf i]

end FinEnum

variable [Fintype ι]

/-- The measure of `Fintype.mPi f`, which runs the family `f` over the finite type `ι`, is the
product measure of the measures `𝒟[f i]`. The factors may lose mass. -/
theorem evalDist_mPi (f : ι → m α) : 𝒟[Fintype.mPi f] = Measure.pi fun i ↦ 𝒟[f i] :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_mPi f

/-- A finite family, uniform on potentially different sets, denotes the uniform measure on
their product set. -/
theorem evalDist_mPi_uniformOn_pi [Finite α] [MeasurableSingletonClass α] (f : ι → m α)
    (s : ι → Set α) (hf : ∀ i, 𝒟[f i] = uniformOn (s i)) :
    𝒟[Fintype.mPi f] = uniformOn (Set.univ.pi s) :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_mPi_uniformOn_pi f s hf

/-- A constant finite family with uniform output measure denotes the uniform measure on its
product space. -/
theorem evalDist_mPi_const_uniform [Finite α] [MeasurableSingletonClass α] (mx : m α)
    (h : 𝒟[mx] = uniformOn Set.univ) :
    𝒟[Fintype.mPi (fun _ : ι ↦ mx)] = uniformOn Set.univ :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_mPi_const_uniform mx h

/-- The success mass of a finite independent family factors over its indices. -/
@[simp]
theorem evalDist_mPi_apply_univ (f : ι → m α) :
    𝒟[Fintype.mPi f] Set.univ = ∏ i, 𝒟[f i] Set.univ :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_mPi_apply_univ f

/-- If every factor `f i` is lossless, then `Fintype.mPi f` is lossless. -/
instance evalDist.instIsProbabilityMeasureMPi (f : ι → m α)
    [∀ i, IsProbabilityMeasure 𝒟[f i]] : IsProbabilityMeasure 𝒟[Fintype.mPi f] :=
  letI := Fintype.finEnum ι; evalDist.instIsProbabilityMeasureFinEnumMPi f

/-- The measure of coordinate `i` of `Fintype.mPi f` is `𝒟[f i]` scaled by the product of the
total masses of the other factors. -/
theorem evalDist_map_eval_mPi_eq_smul [DecidableEq ι] (f : ι → m α) (i : ι) :
    (𝒟[Fintype.mPi f]).map (Function.eval i) =
      (∏ j ∈ Finset.univ.erase i, 𝒟[f j] Set.univ) • 𝒟[f i] :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_map_eval_mPi_eq_smul f i

/-- Reading off one coordinate of a finite independent product recovers that factor's
denotation when every factor has full mass. -/
theorem evalDist_map_eval_mPi (f : ι → m α) (hf : ∀ i, 𝒟[f i] Set.univ = 1) (i : ι) :
    (𝒟[Fintype.mPi f]).map (Function.eval i) = 𝒟[f i] :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_map_eval_mPi f hf i

/-- Integrating one coordinate retains the other factors' success masses. -/
theorem lintegral_evalDist_mPi_coord_eq_mul [DecidableEq ι] (f : ι → m α) (i : ι)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (v i) ∂𝒟[Fintype.mPi f]) =
      (∏ j ∈ Finset.univ.erase i, 𝒟[f j] Set.univ) * ∫⁻ x, g x ∂𝒟[f i] :=
  letI := Fintype.finEnum ι; FinEnum.lintegral_evalDist_mPi_coord_eq_mul f i g hg

/-- Integrating a function of one coordinate only requires its marginal distribution. -/
theorem lintegral_evalDist_mPi_coord (f : ι → m α)
    (hf : ∀ i, 𝒟[f i] Set.univ = 1) (i : ι)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (v i) ∂𝒟[Fintype.mPi f]) = ∫⁻ x, g x ∂𝒟[f i] :=
  letI := Fintype.finEnum ι; FinEnum.lintegral_evalDist_mPi_coord f hf i g hg

end mPi

section enumeration

universe v'

variable {α : Type} {m : Type → Type v'} [Monad m] [LawfulMonad m] {ι : Type} [Fintype ι]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] [Countable α]

/-- Running a family along an enumeration `e : Fin n ≃ ι` of its index type has the distribution
of running the whole family and reading its results off along `e`. -/
theorem Fin.mOfFn_evalDistEq_map_mPi {n : ℕ} (e : Fin n ≃ ι) (f : ι → m α) :
    Fin.mOfFn n (fun k ↦ f (e k)) =ᵈ (fun g k ↦ g (e k)) <$> Fintype.mPi f := by
  let : MeasurableSpace α := ⊤
  have h : Fin.mOfFn n (fun k ↦ f (e k)) =
      (fun g k ↦ g (e k)) <$> (Equiv.arrowCongr e (Equiv.refl α) <$>
        Fin.mOfFn n fun k ↦ f (e k)) := by
    rw [Functor.map_map]
    conv_lhs => rw [← id_map (Fin.mOfFn n fun k ↦ f (e k))]
    congr 1
    funext w k
    simp [Equiv.arrowCongr]
  rw [h]
  refine EvalDistEq.map (EvalDistEq.of_evalDist_eq ?_) _
  rw [evalDist_map_arrowCongr_mOfFn, evalDist_mPi]

/-- Sampling along an enumeration is sampling the table. For a list `l` that contains every
element of a finite type exactly once, running a family at the entries of `l` in order has the
distribution of running the whole family and reading its results off along `l`. -/
theorem List.mapM_evalDistEq_map_mPi (f : ι → m α) (l : List ι) (hnd : l.Nodup)
    (hmem : ∀ i, i ∈ l) : l.mapM f =ᵈ (fun g : ι → α ↦ l.map g) <$> Fintype.mPi f := by
  classical
  let e : Fin l.length ≃ ι := hnd.getEquivOfForallMemList l hmem
  have hmap : (fun g : ι → α ↦ l.map g) = List.ofFn ∘ fun g k ↦ g (e k) := by
    funext g
    apply List.ext_getElem <;> simp [e]
  rw [List.mapM_eq_ofFn_mOfFn f l, hmap, LawfulFunctor.comp_map]
  exact (Fin.mOfFn_evalDistEq_map_mPi e f).map _

/-- Sampling along a list of distinct indices is sampling the whole table and reading it off
along the list, when every factor has full mass. -/
theorem List.mapM_evalDistEq_map_mPi_of_lossless [MeasurableSpace α] (f : ι → m α)
    (hf : ∀ i, 𝒟[f i] Set.univ = 1) (l : List ι) (hnd : l.Nodup) :
    l.mapM f =ᵈ (fun g : ι → α ↦ l.map g) <$> Fintype.mPi f := by
  classical
  let : MeasurableSpace (List α) := ⊤
  let rest := (Finset.univ.filter (· ∉ l)).toList
  have hnd' : (l ++ rest).Nodup := by
    refine List.nodup_append.2 ⟨hnd, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
    subst hab
    simp only [rest, Finset.mem_toList, Finset.mem_filter] at hb
    exact hb.2 ha
  have hmem : ∀ i, i ∈ l ++ rest := fun i => by
    by_cases h : i ∈ l <;> simp [rest, h]
  have hrest : 𝒟[rest.mapM f] Set.univ = 1 := by
    rw [← evalDist_map_apply_univ (rest.mapM f) (f := fun _ => ()) measurable_const,
      List.mapM_eq_ofFn_mOfFn, Functor.map_map,
      evalDist_map_apply_univ _ (f := fun _ => ()) measurable_const, evalDist_mOfFn_apply_univ]
    exact Finset.prod_eq_one fun _ _ => hf _
  have hL : List.take l.length <$> (l ++ rest).mapM f =ᵈ l.mapM f := by
    rw [List.mapM_append, List.mapM_eq_ofFn_mOfFn f l]
    simp only [map_bind, map_pure, bind_map_left]
    conv_rhs => rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun v => EvalDistEq.of_evalDist_eq ?_
    simp only [List.take_left' (List.length_ofFn (f := v)), Function.comp_apply]
    rw [evalDist_bind_const, hrest, one_smul]
  have hfun : (fun g : ι → α ↦ List.take l.length ((l ++ rest).map g)) = fun g ↦ l.map g := by
    funext g
    simp [List.map_append]
  refine hL.symm.trans (((List.mapM_evalDistEq_map_mPi f (l ++ rest) hnd' hmem).map
    (List.take l.length)).trans ?_)
  rw [Functor.map_map, hfun]

end enumeration

/-- Coordinate observations of independent draws denote a product measure, with no
measurable space required on the original payloads. -/
theorem evalDist_map_coord_mOfFn {α β : Type u} {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace β] (n : ℕ) (g : Fin n → m α) (f : Fin n → α → β) :
    𝒟[(fun v i ↦ f i (v i)) <$> Fin.mOfFn n g] = Measure.pi fun i ↦ 𝒟[f i <$> g i] := by
  rw [Fin.mOfFn_map, evalDist_mOfFn]

/-- Observations of an independent family, sequenced in the order of a `FinEnum` instance, denote
the product of the observed factors. -/
theorem FinEnum.evalDist_map_coord_mPi {α β : Type} {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace β] {ι : Type} [Fintype ι] [FinEnum ι] (g : ι → m α) (f : ι → α → β) :
    𝒟[(fun v i ↦ f i (v i)) <$> FinEnum.mPi g] = Measure.pi fun i ↦ 𝒟[f i <$> g i] := by
  rw [FinEnum.mPi_map, FinEnum.evalDist_mPi]

/-- Observations of a finite independent family denote the product of the observed factors. -/
theorem evalDist_map_coord_mPi {α β : Type} {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace β] {ι : Type} [Fintype ι] (g : ι → m α) (f : ι → α → β) :
    𝒟[(fun v i ↦ f i (v i)) <$> Fintype.mPi g] = Measure.pi fun i ↦ 𝒟[f i <$> g i] :=
  letI := Fintype.finEnum ι; FinEnum.evalDist_map_coord_mPi g f

/-- A measurable family of factors gives a measurable family of independent products. -/
@[fun_prop]
theorem measurable_evalDist_mOfFn {α : Type u} {ρ : Type w} {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace ρ]
    (n : ℕ) (g : ρ → Fin n → m α)
    (hg : ∀ i, Measurable fun r ↦ 𝒟[g r i]) :
    Measurable fun r ↦ 𝒟[Fin.mOfFn n (g r)] := by
  induction n with
  | zero =>
      simp only [Fin.mOfFn, evalDist_pure]
      exact measurable_const
  | succ n ih =>
      let κ := evalDistKernel (fun r ↦ g r 0) (hg 0)
      let η := evalDistKernel (fun r ↦ Fin.mOfFn n fun i ↦ g r i.succ)
        (ih (fun r i ↦ g r i.succ) (fun i ↦ hg i.succ))
      have hcons : Measurable (fun z : α × (Fin n → α) ↦
          (Fin.cons z.1 z.2 : Fin (n + 1) → α)) := by
        apply measurable_pi_iff.mpr
        intro i
        exact Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
      have h (r : ρ) :
          ((κ ×ₖ η).map (fun z : α × (Fin n → α) ↦ (Fin.cons z.1 z.2 : Fin (n + 1) → α))) r =
            𝒟[Fin.mOfFn (n + 1) (g r)] := by
        rw [Kernel.map_apply _ hcons, Kernel.prod_apply]
        simp only [κ, η, evalDistKernel_apply]
        rw [Fin.mOfFn_succ_eq_map_pair, evalDist_map _ hcons, evalDist_pair]
      rw [← funext h]
      exact ((κ ×ₖ η).map (fun z : α × (Fin n → α) ↦
        (Fin.cons z.1 z.2 : Fin (n + 1) → α))).measurable

/-- If each factor `g r i` has a measure that is measurable in the parameter `r`, then the
measure of `FinEnum.mPi (g r)` is measurable in `r`. -/
@[fun_prop]
theorem FinEnum.measurable_evalDist_mPi {α : Type} {ρ : Type w} {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace ρ] {ι : Type} [FinEnum ι]
    (g : ρ → ι → m α) (hg : ∀ i, Measurable fun r ↦ 𝒟[g r i]) :
    Measurable fun r ↦ 𝒟[FinEnum.mPi (g r)] := by
  let e := (FinEnum.equiv (α := ι)).symm
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e
  have hfun : (⇑(Equiv.arrowCongr e (Equiv.refl α))) = ⇑reindex := by
    funext w i
    simp [reindex, Equiv.arrowCongr, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have h (r : ρ) : 𝒟[FinEnum.mPi (g r)] =
      (𝒟[Fin.mOfFn (FinEnum.card ι) fun k ↦ g r (e k)]).map reindex := by
    rw [FinEnum.mPi, hfun, evalDist_map _ reindex.measurable]
  simp_rw [h]
  exact (Measure.measurable_map reindex reindex.measurable).comp
    (measurable_evalDist_mOfFn _ _ fun k ↦ hg (e k))

/-- If each factor `g r i` has a measure that is measurable in the parameter `r`, then the
measure of `Fintype.mPi (g r)` is measurable in `r`. -/
@[fun_prop]
theorem measurable_evalDist_mPi {α : Type} {ρ : Type w} {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace ρ] {ι : Type} [Fintype ι]
    (g : ρ → ι → m α) (hg : ∀ i, Measurable fun r ↦ 𝒟[g r i]) :
    Measurable fun r ↦ 𝒟[Fintype.mPi (g r)] :=
  letI := Fintype.finEnum ι; FinEnum.measurable_evalDist_mPi g hg
