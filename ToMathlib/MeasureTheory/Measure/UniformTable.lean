/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import ToMathlib.MeasureTheory.Measure.Bounds
public import ToCslib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Uniform table resampling

Finite uniform measures are normalized counting measures. Independently resampling one
coordinate of a uniform table preserves its joint distribution. These laws work directly
with measures and can be used below any computation or random-oracle semantics.
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-- Integrate a continuation against a finite uniform measure. -/
theorem uniformOn_univ_bind_apply {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → Measure β)
    (s : Set β) (hs : MeasurableSet s) :
    ((uniformOn Set.univ : Measure α).bind f) s =
      ∑ a, (Fintype.card α : ENNReal)⁻¹ * f a s := by
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_uniformOn_univ,
    ENNReal.div_eq_inv_mul, Finset.mul_sum]

/-- Resampling one coordinate of a finite dependent table preserves its uniform measure.
Each coordinate may have a different finite nonempty answer space. -/
theorem uniformOn_univ_bind_map_update_dependent {D : Type*} {R : D → Type*}
    [Finite D] [DecidableEq D]
    [∀ d, Finite (R d)] [∀ d, Nonempty (R d)]
    [∀ d, MeasurableSpace (R d)] [∀ d, MeasurableSingletonClass (R d)] (t : D) :
    (uniformOn Set.univ : Measure (R t)).bind (fun u =>
      (uniformOn Set.univ : Measure ((d : D) → R d)).map (fun g => Function.update g t u)) =
      uniformOn Set.univ := by
  -- Swapping the cell at `t` with an independent value is an involution.
  let e : Equiv.Perm (R t × ((d : D) → R d)) :=
    Function.Involutive.toPerm (fun p => (p.2 t, Function.update p.2 t p.1)) fun p => by simp
  calc
    _ = ((uniformOn Set.univ).prod (uniformOn Set.univ)).map (fun p => (e p).2) := by
      rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
      simp_rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    _ = ((uniformOn Set.univ).map e).map Prod.snd := by
      rw [← uniformOn_univ_prod, Measure.map_map .of_discrete .of_discrete]
      rfl
    _ = _ := by
      rw [uniformOn_univ_map_equiv, uniformOn_univ_prod, Measure.map_snd_prod, measure_univ,
        one_smul]

/-- Replace one cell of a uniform table by an independent uniform value. -/
theorem uniformOn_univ_bind_map_update {D R : Type*} [Finite D] [DecidableEq D]
    [Finite R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R] (t : D) :
    (uniformOn Set.univ : Measure R).bind (fun u =>
      (uniformOn Set.univ : Measure (D → R)).map (fun g => Function.update g t u)) =
      uniformOn Set.univ :=
  uniformOn_univ_bind_map_update_dependent t

/-- A parameter-dependent permutation of an independent uniform draw is still independent. -/
theorem bind_uniformOn_map_equiv_eq_prod {A B : Type*} [MeasurableSpace A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure A) (e : A → B ≃ B) :
    μ.bind (fun a => (uniformOn Set.univ : Measure B).map (fun b => (a, e a b))) =
      μ.prod (uniformOn Set.univ : Measure B) := by
  rw [Measure.prod_eq_of_sfinite]
  congr! 2 with a
  nth_rw 2 [← uniformOn_univ_map_equiv (e a)]
  rw [Measure.map_map measurable_prodMk_left Measurable.of_discrete]
  rfl

/-- Restrict a uniform table to an injectively indexed family of cells. -/
theorem uniformOn_univ_map_comp_injective {A B R : Type*} [Finite A] [Finite B] [Finite R]
    [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {e : A → B} (he : Function.Injective e) :
    (uniformOn Set.univ : Measure (B → R)).map (fun g => g ∘ e) =
      (uniformOn Set.univ : Measure (A → R)) := by
  classical
  let C := {b : B // b ∉ Set.range e}
  let φ : (B → R) ≃ (A → R) × (C → R) :=
    (Equiv.arrowCongr ((Equiv.Set.sumCompl (Set.range e)).symm.trans
      ((Equiv.ofInjective e he).symm.sumCongr (Equiv.refl C))) (Equiv.refl R)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  calc
    _ = ((uniformOn Set.univ : Measure (B → R)).map φ).map Prod.fst := by
      rw [Measure.map_map .of_discrete .of_discrete]
      rfl
    _ = _ := by
      rw [uniformOn_univ_map_equiv, uniformOn_univ_prod, Measure.map_fst_prod, measure_univ,
        one_smul]

end ProbabilityTheory
