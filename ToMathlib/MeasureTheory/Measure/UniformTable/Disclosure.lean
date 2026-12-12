/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Count

/-!
# Guessing undisclosed coordinates of a uniform table

A claim can depend on disclosed coordinates. If changing an undisclosed coordinate leaves
the claim and its weight unchanged, its expected matching weight is at most one inverse
value cardinality times its expected weight.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory.UniformTable

variable {I V H E : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

/-- A claim names an unopened coordinate and its value. -/
@[expose] def UnopenedMatch (opened : Finset I) (s : I → V) (claim : Option (I × V)) : Prop :=
  ∃ i v, claim = some (i, v) ∧ i ∉ opened ∧ s i = v

open Classical in
private theorem expect_coordinate_match (i : I) (v : V) (f : (I → V) → ℝ)
    (hf : ∀ s w, f (Function.update s i w) = f s) :
    (𝔼 s, if s i = v then f s else 0) = (𝔼 s, f s) / Fintype.card V := by
  classical
  let split := Equiv.funSplitAt i V
  have hrest (a b : V) (g : {j : I // j ≠ i} → V) :
      Function.update (split.symm (a, g)) i b = split.symm (b, g) := by
    apply split.injective
    rw [split.apply_symm_apply]
    ext j
    · simp [split]
    · simp [split, Function.update_of_ne, j.property]
  have hconst (a b : V) (g : {j : I // j ≠ i} → V) :
      f (split.symm (a, g)) = f (split.symm (b, g)) := by
    rw [← hrest a b g, hf]
  calc
    (𝔼 s, if s i = v then f s else 0) =
        𝔼 p : V × ({j : I // j ≠ i} → V), if p.1 = v then f (split.symm p) else 0 := by
      apply Fintype.expect_equiv split
      intro s
      rw [split.symm_apply_apply]
      rfl
    _ = (𝔼 p : V × ({j : I // j ≠ i} → V), f (split.symm p)) / Fintype.card V := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product]
      simp_rw [hconst _ v]
      rw [Finset.expect_comm, Finset.expect_comm (f := fun a g => f (split.symm (v, g)))]
      simp_rw [Fintype.expect_ite_eq', Fintype.expect_const, NNRat.smul_def, div_eq_mul_inv]
      simp only [NNRat.cast_inv, NNRat.cast_natCast, ← Finset.mul_expect, mul_comm]
    _ = (𝔼 s, f s) / Fintype.card V := by
      congr 1
      exact Fintype.expect_equiv split.symm _ _ fun _ => rfl

open Classical in
private theorem card_mul_sum_count (i : I) (v : V) (record : (I → V) → List V)
    (blind : ∀ s w, record (Function.update s i w) = record s) :
    Fintype.card V * (∑ s, if s i = v then (record s).count v else 0) =
      ∑ s, (record s).count v := by
  classical
  have h := expect_coordinate_match i v (fun s => ((record s).count v : ℝ))
    (fun s w => by rw [blind])
  simp only [Fintype.expect_eq_sum_div_card] at h
  field_simp at h
  exact_mod_cast (by simpa [mul_comm] using h :
    (Fintype.card V : ℝ) * (∑ s, if s i = v then ((record s).count v : ℝ) else 0) =
      ∑ s, ((record s).count v : ℝ))

open Classical in
/-- The fraction of uniform tables hit by a list of guesses at any coordinate is at most
the mean total list length divided by the value cardinality. The list at a coordinate may
depend on every other coordinate. The counts include repeated guesses. -/
theorem card_mul_card_any_guess_le (record : (I → V) → I → List V)
    [DecidablePred (fun s : I → V => ∃ i, s i ∈ record s i)]
    (blind : ∀ s i w, record (Function.update s i w) i = record s i) :
    Fintype.card V * (Finset.univ.filter (fun s : I → V => ∃ i, s i ∈ record s i)).card ≤
      ∑ s, ∑ i, (record s i).length := by
  classical
  have per (s : I → V) :
      (if ∃ i, s i ∈ record s i then 1 else 0) ≤ ∑ i, (record s i).count (s i) := by
    split
    · obtain ⟨i, hi⟩ := ‹∃ i, _›
      exact (List.count_pos_iff.mpr hi).trans_le <|
        Finset.single_le_sum (fun j _ => Nat.zero_le ((record s j).count (s j))) (Finset.mem_univ i)
    · exact Nat.zero_le _
  rw [Finset.card_filter]
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => per s)).trans_eq ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun s i => (record s i).length)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = Fintype.card V * (∑ s, ∑ v, if s i = v then (record s i).count v else 0) := by simp
    _ = ∑ v, ∑ s, (record s i).count v := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => card_mul_sum_count i v (fun s => record s i)
        (fun s w => blind s i w)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      generalize record s i = xs
      induction xs with
      | nil => simp
      | cons a xs ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

open Classical in
/-- A history can have a sample-dependent release ledger. For each locator, it suffices
that redrawing its own coordinate preserves its release status and the unopened weight. -/
theorem expect_unopenedMatch_le_of_mask [Fintype H] [Fintype E]
    (opened : (I → V) → H → Finset I) (locate : E → Option (I × V))
    (weight : (I → V) → H → E → ℝ)
    (nonneg : ∀ s h x, 0 ≤ weight s h x)
    (mask : ∀ s h i v, i ∈ opened (Function.update s i v) h ↔ i ∈ opened s h)
    (redraw : ∀ s h i v, i ∉ opened s h → weight (Function.update s i v) h = weight s h) :
    (𝔼 s, ∑ h, ∑ x, if UnopenedMatch (opened s h) s (locate x) then weight s h x else 0) ≤
      (𝔼 s, ∑ h, ∑ x, weight s h x) / Fintype.card V := by
  classical
  simp only [Finset.expect_sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  apply Finset.sum_le_sum
  intro x _
  cases locate x with
  | none => simp [UnopenedMatch, div_nonneg, Finset.expect_nonneg, nonneg]
  | some claim =>
    obtain ⟨i, v⟩ := claim
    let keep (s : I → V) := if i ∈ opened s h then 0 else weight s h x
    have hkeep (s : I → V) (u : V) : keep (Function.update s i u) = keep s := by
      simp only [keep, mask s h i u]
      split_ifs with hi
      · rfl
      · rw [congrFun (redraw s h i u hi) x]
    have hmatch (s : I → V) :
        UnopenedMatch (opened s h) s (some (i, v)) ↔ i ∉ opened s h ∧ s i = v := by
      constructor
      · rintro ⟨j, u, hju, hclosed, huv⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hju)
        exact ⟨hclosed, huv⟩
      · rintro ⟨hclosed, hiv⟩
        exact ⟨i, v, rfl, hclosed, hiv⟩
    have hterm (s : I → V) :
        (if UnopenedMatch (opened s h) s (some (i, v)) then weight s h x else 0) =
          if s i = v then keep s else 0 := by
      rw [hmatch]
      by_cases hi : i ∈ opened s h <;> by_cases hv : s i = v <;> simp [keep, hi, hv]
    simp_rw [hterm]
    rw [expect_coordinate_match i v keep hkeep]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.expect_le_expect
    intro s _
    dsimp only [keep]
    split_ifs
    · exact nonneg s h x
    · exact le_rfl

open Classical in
/-- A classical probe can depend on the sampled cells. If redrawing any unavailable
coordinate preserves the probe and the branch weight, its unopened hit has inverse
cardinality incidence. An absent probe contributes zero. -/
theorem expect_unopenedClaim_le (opened : (I → V) → Finset I)
    (claim : (I → V) → Option (I × V)) (weight : (I → V) → ℝ) (hw : ∀ s, 0 ≤ weight s)
    (mask : ∀ s i v, i ∈ opened (Function.update s i v) ↔ i ∈ opened s)
    (hc : ∀ s i v, i ∉ opened s → claim (Function.update s i v) = claim s)
    (hm : ∀ s i v, i ∉ opened s → weight (Function.update s i v) = weight s) :
    (𝔼 s, if UnopenedMatch (opened s) s (claim s) then weight s else 0) ≤
      (𝔼 s, weight s) / Fintype.card V := by
  classical
  let part := fun s (_ : Unit) (g : I × V) => if claim s = some g then weight s else 0
  have h := expect_unopenedMatch_le_of_mask (fun s (_ : Unit) => opened s) some part
    (fun s _ _ => by dsimp only [part]; split <;> simp [hw]) (fun s _ => mask s)
    (fun s _ i v hi => by simp only [part, hc s i v hi, hm s i v hi])
  simp only [Fintype.sum_unique] at h
  refine le_trans (le_of_eq ?_) (h.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
  · apply Finset.expect_congr rfl
    intro s _
    cases he : claim s with
    | none => simp [part, he, UnopenedMatch]
    | some g =>
      simp only [part, he, Option.some.injEq]
      rw [Finset.sum_eq_single g]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
  · apply Finset.expect_le_expect
    intro s _
    cases he : claim s with
    | none => simpa [part, he] using hw s
    | some g => simp [part, he]

open Classical in
/-- The mean unopened-match weight of a single reference execution is bounded by its
mean total weight divided by the number of values of a coordinate. The weights come
from a finite family of classical histories and can include lost trace. -/
theorem expect_unopenedMatch_le [Fintype H] [Fintype E]
    (opened : H → Finset I) (locate : E → Option (I × V))
    (weight : (I → V) → H → E → ℝ)
    (nonneg : ∀ s h x, 0 ≤ weight s h x)
    (redraw : ∀ s h i v, i ∉ opened h → weight (Function.update s i v) h = weight s h) :
    (𝔼 s, ∑ h, ∑ x, if UnopenedMatch (opened h) s (locate x) then weight s h x else 0) ≤
      (𝔼 s, ∑ h, ∑ x, weight s h x) / Fintype.card V :=
  expect_unopenedMatch_le_of_mask (fun _ => opened) locate weight nonneg
    (fun _ _ _ _ => Iff.rfl) redraw

end ProbabilityTheory.UniformTable
