/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import ToMathlib.MeasureTheory.Measure.UniformTable.Bounds
import Mathlib.Data.Fintype.Prod

/-!
# Uniform tables with independently sampled target sets

Independent uniform labels select the matching cells of a table. A matching cell takes
its full label as the answer. Every other cell takes its value from a table sampled
independently over the complements of the address-specific predicates. A coordinatewise
permutation gives the joint law of the patched table and its matching set.

The fixed-target laws specialize this construction. Normalized averages require nonempty
complements. Point incidence depends on the cardinality of each matching answer set.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u v

variable {X : Type u} {Y : Type v}

section Predicates

variable (marked : X → Y → Prop) [∀ x, DecidablePred (marked x)]

/-- A matching cell uses its full label. An unmarked cell uses its avoiding answer. -/
@[expose]
def predicatePatch (base : ∀ x, {y : Y // ¬ marked x y}) (labels : X → Y) : X → Y :=
  fun x ↦ if marked x (labels x) then labels x else base x

/-- The labels alone determine which cells of the patch satisfy their predicate. -/
theorem predicatePatch_matches_iff (base : ∀ x, {y : Y // ¬ marked x y})
    (labels : X → Y) (x : X) :
    marked x (predicatePatch marked base labels x) ↔ marked x (labels x) := by
  by_cases h : marked x (labels x) <;> simp [predicatePatch, h, (base x).property]

/-- Outside the matching cells, the patched table agrees with the avoiding table. -/
theorem predicatePatch_eq_base_of_not (base : ∀ x, {y : Y // ¬ marked x y})
    (labels : X → Y) (x : X) (h : ¬ marked x (labels x)) :
    predicatePatch marked base labels x = (base x : Y) := by
  simp [predicatePatch, h]

private def predicateSwap (marked : Y → Prop) [DecidablePred marked]
    (p : Y × {y : Y // ¬ marked y}) : Y × {y : Y // ¬ marked y} :=
  if h : marked p.1 then p else (p.2, ⟨p.1, h⟩)

private theorem predicateSwap_involutive (marked : Y → Prop) [DecidablePred marked] :
    Function.Involutive (predicateSwap marked) := by
  rintro ⟨a, b⟩
  by_cases h : marked a
  · simp [predicateSwap, h]
  · simp [predicateSwap, h, b.property]

private def predicateTableEquiv :
    ((X → Y) × (∀ x, {y : Y // ¬ marked x y})) ≃
      ((X → Y) × (∀ x, {y : Y // ¬ marked x y})) :=
  (Equiv.arrowProdEquivProdArrow X (fun _ ↦ Y) (fun x ↦ {y : Y // ¬ marked x y})).symm.trans
    ((Equiv.piCongrRight (fun x ↦ (predicateSwap_involutive (marked x)).toPerm)).trans
      (Equiv.arrowProdEquivProdArrow X (fun _ ↦ Y) (fun x ↦ {y : Y // ¬ marked x y})))

private theorem predicateTableEquiv_fst (labels : X → Y)
    (base : ∀ x, {y : Y // ¬ marked x y}) :
    (predicateTableEquiv marked (labels, base)).1 = predicatePatch marked base labels := by
  funext x
  change (predicateSwap (marked x) (labels x, base x)).1 = _
  by_cases h : marked x (labels x) <;> simp [predicateSwap, predicatePatch, h]

/-- Summing independent labels and avoiding tables counts every table equally often. -/
theorem sum_predicatePatch [Fintype X] [DecidableEq X] [Fintype Y] (f : (X → Y) → ℝ≥0∞) :
    (∑ labels : X → Y, ∑ base : ∀ x, {y : Y // ¬ marked x y},
      f (predicatePatch marked base labels)) =
      (Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞) * ∑ H : X → Y, f H := by
  calc
    _ = ∑ p : (X → Y) × (∀ x, {y : Y // ¬ marked x y}),
        f ((predicateTableEquiv marked p).1) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro labels _
      apply Finset.sum_congr rfl
      intro base _
      rw [predicateTableEquiv_fst]
    _ = ∑ p : (X → Y) × (∀ x, {y : Y // ¬ marked x y}), f p.1 :=
      Equiv.sum_comp (predicateTableEquiv marked) (fun p ↦ f p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]

/-- A uniform table has the joint law of an independent avoiding table patched at the
matching cells of a uniform label table. The observer sees the whole patched table and
the set of its matching addresses. -/
theorem average_predicatePatch_with_matches [Fintype X] [DecidableEq X] [Fintype Y]
    [∀ x, Nonempty {y : Y // ¬ marked x y}] (f : (X → Y) → Set X → ℝ≥0∞) :
    (∑ H : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ * f H {x | marked x (H x)}) =
      ∑ base : ∀ x, {y : Y // ¬ marked x y},
        (Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞)⁻¹ *
          ∑ labels : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ *
            f (predicatePatch marked base labels) {x | marked x (labels x)} := by
  have hset (labels : X → Y) (base : ∀ x, {y : Y // ¬ marked x y}) :
      {x | marked x (predicatePatch marked base labels x)} = {x | marked x (labels x)} :=
    Set.ext (predicatePatch_matches_iff marked base labels)
  have hs := sum_predicatePatch marked (fun H ↦ f H {x | marked x (H x)})
  simp_rw [hset] at hs
  rw [Finset.sum_comm] at hs
  simp only [← Finset.mul_sum]
  rw [hs]
  have hn : (Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  symm
  calc
    _ = ((Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞)⁻¹ *
          (Fintype.card (∀ x, {y : Y // ¬ marked x y}) : ℝ≥0∞)) *
        ((Fintype.card (X → Y) : ℝ≥0∞)⁻¹ * ∑ H, f H {x | marked x (H x)}) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hn ht, one_mul]

end Predicates

variable [DecidableEq Y]

/-- Replace each target-labelled cell by the target, using an avoiding table at every other cell. -/
@[expose]
def targetPatch (target : Y) (base : X → {y : Y // y ≠ target}) (labels : X → Y) : X → Y :=
  fun x ↦ if labels x = target then target else (base x : Y)

/-- Target membership is read entirely from the label table, independently of the avoiding table. -/
@[simp]
theorem targetPatch_eq_target_iff (target : Y) (base : X → {y : Y // y ≠ target})
    (labels : X → Y) (x : X) :
    targetPatch target base labels x = target ↔ labels x = target := by
  by_cases h : labels x = target <;> simp [targetPatch, h, (base x).property]

/-- Outside the target-labelled cells, the patched table agrees with the avoiding table. -/
theorem targetPatch_eq_base_of_ne (target : Y) (base : X → {y : Y // y ≠ target})
    (labels : X → Y) (x : X) (h : labels x ≠ target) :
    targetPatch target base labels x = (base x : Y) := by
  simp [targetPatch, h]

/-- The target preimage of the patched table is the target preimage of its independent labels. -/
@[simp]
theorem targetPatch_preimage_singleton (target : Y) (base : X → {y : Y // y ≠ target})
    (labels : X → Y) :
    (targetPatch target base labels) ⁻¹' {target} = labels ⁻¹' {target} := by
  ext x
  exact targetPatch_eq_target_iff target base labels x

private theorem targetPatch_eq_predicatePatch (target : Y)
    (base : X → {y : Y // y ≠ target}) (labels : X → Y) :
    targetPatch target base labels = predicatePatch (fun _ y ↦ y = target) base labels := by
  funext x
  by_cases h : labels x = target <;> simp [targetPatch, predicatePatch, h]

/-- Summing independent labels and avoiding tables counts every table equally often.
This unnormalized identity also covers an empty target complement. -/
theorem sum_targetPatch [Fintype X] [DecidableEq X] [Fintype Y] (target : Y)
    (f : (X → Y) → ℝ≥0∞) :
    (∑ labels : X → Y, ∑ base : X → {y : Y // y ≠ target},
      f (targetPatch target base labels)) =
      (Fintype.card (X → {y : Y // y ≠ target}) : ℝ≥0∞) * ∑ H : X → Y, f H := by
  simp only [targetPatch_eq_predicatePatch]
  exact sum_predicatePatch (fun _ y ↦ y = target) f

/-- The decomposition retains the joint law of a table and its target preimage. -/
theorem average_targetPatch_with_preimage [Fintype X] [DecidableEq X] [Fintype Y]
    (target : Y) [Nonempty {y : Y // y ≠ target}]
    (f : (X → Y) → Set X → ℝ≥0∞) :
    (∑ H : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ * f H (H ⁻¹' {target})) =
      ∑ base : X → {y : Y // y ≠ target},
        (Fintype.card (X → {y : Y // y ≠ target}) : ℝ≥0∞)⁻¹ *
          ∑ labels : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ *
            f (targetPatch target base labels) (labels ⁻¹' {target}) := by
  simp only [targetPatch_eq_predicatePatch]
  exact average_predicatePatch_with_matches (fun _ y ↦ y = target) f

/-- A uniform table equals the independent average over an avoiding base and uniform labels.
Every continuation sees the same patched table in all of its observations. -/
theorem average_targetPatch [Fintype X] [DecidableEq X] [Fintype Y]
    (target : Y) [Nonempty {y : Y // y ≠ target}] (f : (X → Y) → ℝ≥0∞) :
    (∑ H : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ * f H) =
      ∑ base : X → {y : Y // y ≠ target},
        (Fintype.card (X → {y : Y // y ≠ target}) : ℝ≥0∞)⁻¹ *
          ∑ labels : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ *
            f (targetPatch target base labels) :=
  average_targetPatch_with_preimage target fun H _ ↦ f H

private theorem card_target_labels [Fintype X] [DecidableEq X] [Fintype Y]
    (target : Y) (x : X) :
    ((Finset.univ.filter fun labels : X → Y ↦ labels x = target).card : ℝ≥0∞) /
      Fintype.card (X → Y) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  let : Nonempty Y := ⟨target⟩
  let : MeasurableSpace Y := ⊤
  have h := uniform_eval_eq (D := X) (R := Y) x target
  rwa [uniformOn_univ_apply_setOf] at h

section Incidence

omit [DecidableEq Y]

/-- Every input is target-labelled with probability exactly the inverse answer-space size. -/
theorem sum_indicator_target_eq_ennreal [Fintype X] [DecidableEq X] [Fintype Y]
    (target : Y) (x : X) :
    (∑ labels : X → Y, Set.indicator {z | labels z = target}
      (fun _ ↦ (Fintype.card (X → Y) : ℝ≥0∞)⁻¹) x) =
      (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  calc
    _ = ((Finset.univ.filter fun labels : X → Y ↦ labels x = target).card : ℝ≥0∞) /
        Fintype.card (X → Y) := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := card_target_labels target x

/-- Real uniform weights give the same pointwise target incidence, including singleton ranges. -/
theorem sum_indicator_target_eq [Fintype X] [DecidableEq X] [Fintype Y]
    (target : Y) (x : X) :
    (∑ labels : X → Y, Set.indicator {z | labels z = target}
      (fun _ ↦ (Fintype.card (X → Y) : ℝ)⁻¹) x) =
      (Fintype.card Y : ℝ)⁻¹ := by
  classical
  have h := congrArg ENNReal.toReal (card_target_labels target x)
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_inv] at h
  calc
    _ = ((Finset.univ.filter fun labels : X → Y ↦ labels x = target).card : ℝ) /
        Fintype.card (X → Y) := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := h

end Incidence

omit [DecidableEq Y] in
/-- Uniform labels mark an address with probability equal to the density of its
matching answers. -/
theorem sum_indicator_predicate_eq [Fintype X] [DecidableEq X] [Fintype Y]
    (marked : X → Y → Prop) [∀ x, DecidablePred (marked x)] (x : X) :
    (∑ labels : X → Y, Set.indicator {z | marked z (labels z)}
      (fun _ ↦ (Fintype.card (X → Y) : ℝ)⁻¹) x) =
      ((Finset.univ.filter (marked x)).card : ℝ) / Fintype.card Y := by
  classical
  let m := Finset.univ.filter (marked x)
  have split (labels : X → Y) :
      Set.indicator {z | marked z (labels z)} (fun _ ↦ (Fintype.card (X → Y) : ℝ)⁻¹) x =
        ∑ y ∈ m, Set.indicator {z | labels z = y}
          (fun _ ↦ (Fintype.card (X → Y) : ℝ)⁻¹) x := by
    by_cases h : marked x (labels x)
    · rw [Finset.sum_eq_single (labels x)]
      · simp [h]
      · intro y _ hy
        simp [eq_comm, hy]
      · simp [m, h]
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro y hy
        have hn : labels x ≠ y := fun he ↦ h (he ▸ (Finset.mem_filter.mp hy).2)
        simp [hn]
  simp_rw [split]
  rw [Finset.sum_comm]
  simp only [sum_indicator_target_eq, Finset.sum_const, nsmul_eq_mul, m, div_eq_mul_inv]

end ProbabilityTheory
