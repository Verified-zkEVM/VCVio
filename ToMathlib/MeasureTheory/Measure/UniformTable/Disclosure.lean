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

/-!
# Guessing undisclosed coordinates of a uniform table

For a uniform table with finite value type `V`, suppose redrawing a correctly guessed
unopened coordinate preserves the guess and cannot decrease its nonnegative weight.
The expected weight of unopened matches is at most the expected total weight divided
by `Fintype.card V`.
The counting bound allows multiple guesses per coordinate. Redrawing that coordinate must
preserve membership in its guess list. The order and multiplicity of guesses may change.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory.UniformTable

variable {I V H E : Type*}

/-- The claim names an unopened coordinate and gives its actual value in the table. -/
@[expose] def UnopenedMatch (opened : Finset I) (s : I → V) (claim : Option (I × V)) : Prop :=
  ∃ i v, claim = some (i, v) ∧ i ∉ opened ∧ s i = v

section

variable [Fintype I] [Fintype V]

/-- For a uniform table, restricting a coordinate-independent weight to the tables with
value `v` at `i` divides its expectation by the cardinality of the value type. -/
theorem expect_coordinate_match [DecidableEq I] [DecidableEq V] (i : I) (v : V) (f : (I → V) → ℝ)
    (hf : ∀ s w, f (Function.update s i w) = f s) :
    (𝔼 s, if s i = v then f s else 0) = (𝔼 s, f s) / Fintype.card V := by
  classical
  let : Nonempty V := ⟨v⟩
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
private theorem card_mul_sum_mem (i : I) (v : V) (record : (I → V) → Finset V)
    (blind : ∀ s w, v ∈ record (Function.update s i w) ↔ v ∈ record s) :
    Fintype.card V * (∑ s, if s i = v then (if v ∈ record s then 1 else 0) else 0) =
      ∑ s, (if v ∈ record s then 1 else 0 : ℕ) := by
  classical
  let : Nonempty V := ⟨v⟩
  have h := expect_coordinate_match i v (fun s => if v ∈ record s then 1 else 0)
    (fun s w => if_congr (blind s w) rfl rfl)
  simp only [Fintype.expect_eq_sum_div_card] at h
  field_simp at h
  exact_mod_cast (by simpa [mul_comm] using h :
    (Fintype.card V : ℝ) * (∑ s, if s i = v then (if v ∈ record s then 1 else 0) else 0) =
      ∑ s, (if v ∈ record s then 1 else 0))

open Classical in
/-- The number of tables hit by at least one guess, multiplied by the value cardinality,
is at most the total length of the guess lists over all tables and coordinates. Redrawing a
coordinate preserves membership in its guess list. Repeated guesses count toward its length. -/
theorem card_mul_card_any_guess_le [tables : Fintype (I → V)] (record : (I → V) → I → List V)
    [DecidablePred fun s : I → V => ∃ i, s i ∈ record s i]
    (blind : ∀ s i t, (∀ j ≠ i, t j = s j) → ∀ v, v ∈ record t i ↔ v ∈ record s i) :
    Fintype.card V * (Finset.univ.filter (fun s : I → V => ∃ i, s i ∈ record s i)).card ≤
      ∑ s, ∑ i, (record s i).length := by
  classical
  cases Subsingleton.elim tables (Pi.instFintype (β := fun _ : I => V))
  let guesses (s : I → V) (i : I) := (record s i).toFinset
  have per (s : I → V) :
      (if ∃ i, s i ∈ record s i then 1 else 0) ≤
        ∑ i, (if s i ∈ guesses s i then 1 else 0 : ℕ) := by
    split
    · obtain ⟨i, hi⟩ := ‹∃ i, s i ∈ record s i›
      simpa [guesses, hi] using Finset.single_le_sum
        (f := fun j => if s j ∈ guesses s j then 1 else 0)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    · exact Nat.zero_le _
  rw [Finset.card_filter]
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => per s)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun s i => (record s i).length)]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = Fintype.card V * (∑ s, ∑ v,
        if s i = v then (if v ∈ guesses s i then 1 else 0) else 0) := by simp
    _ = ∑ v, ∑ s, (if v ∈ guesses s i then 1 else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => card_mul_sum_mem i v (fun s => guesses s i)
        (fun s w => by
          simpa only [guesses, List.mem_toFinset] using
            blind s i (Function.update s i w) (fun j hj => Function.update_of_ne hj _ _) v)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro s _
      simpa only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        guesses] using List.toFinset_card_le (record s i)

end

variable [Fintype V] [Finite I] [tables : Fintype (I → V)]

open Classical in
/-- For a sample-dependent set of opened coordinates, the expected weight of unopened matches
is at most the expected total weight divided by the value cardinality. Redrawing a correctly
guessed unopened coordinate must not decrease the weight of that guess. -/
theorem expect_unopenedMatch_le_of_mask [Fintype H] [Fintype E]
    (opened : (I → V) → H → Finset I) (locate : E → Option (I × V))
    (weight : (I → V) → H → E → ℝ)
    (nonneg : ∀ s h x, 0 ≤ weight s h x)
    (redraw : ∀ s h x i, locate x = some (i, s i) → i ∉ opened s h →
        ∀ t, (∀ j ≠ i, t j = s j) → weight s h x ≤ weight t h x) :
    (𝔼 s, ∑ h, ∑ x, if UnopenedMatch (opened s h) s (locate x) then weight s h x else 0) ≤
      (𝔼 s, ∑ h, ∑ x, weight s h x) / Fintype.card V := by
  classical
  let : Fintype I := Fintype.ofFinite I
  cases Subsingleton.elim tables (Pi.instFintype (β := fun _ : I => V))
  simp only [Finset.expect_sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  apply Finset.sum_le_sum
  intro x _
  cases hx : locate x with
  | none => simp [UnopenedMatch, div_nonneg, Finset.expect_nonneg, nonneg]
  | some claim =>
    obtain ⟨i, v⟩ := claim
    let keep (s : I → V) :=
      let t := Function.update s i v
      if i ∈ opened t h then 0 else weight t h x
    have hkeep (s : I → V) (u : V) : keep (Function.update s i u) = keep s := by
      simp only [keep, Function.update_idem]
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
      by_cases hv : s i = v
      · rw [← hv]
        simp [keep, ← hv, Function.update_eq_self]
      · simp [hv]
    simp_rw [hterm]
    rw [expect_coordinate_match i v keep hkeep]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.expect_le_expect
    intro s _
    dsimp only [keep]
    split_ifs
    · exact nonneg s h x
    · rename_i closed
      exact redraw (Function.update s i v) h x i (by simpa using hx) closed s
        (fun j hj => (Function.update_of_ne hj _ _).symm)

open Classical in
/-- The expected weight of a correct unopened claim is at most the expected total weight
divided by the value cardinality. If a claim correctly guesses an unopened coordinate,
redrawing that coordinate must preserve the claim and cannot lower its weight. -/
theorem expect_unopenedClaim_le (opened : (I → V) → Finset I)
    (claim : (I → V) → Option (I × V)) (weight : (I → V) → ℝ) (hw : ∀ s, 0 ≤ weight s)
    (hc : ∀ s i t, claim s = some (i, s i) → i ∉ opened s →
      (∀ j ≠ i, t j = s j) → claim t = claim s)
    (hm : ∀ s i t, claim s = some (i, s i) → i ∉ opened s →
      (∀ j ≠ i, t j = s j) → weight s ≤ weight t) :
    (𝔼 s, if UnopenedMatch (opened s) s (claim s) then weight s else 0) ≤
      (𝔼 s, weight s) / Fintype.card V := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let part := fun s (_ : Unit) (g : I × V) => if claim s = some g then weight s else 0
  have h := expect_unopenedMatch_le_of_mask (fun s (_ : Unit) => opened s) some part
    (fun s _ _ => by dsimp only [part]; split <;> simp [hw])
    (by
      intro s _ g i hg hi t off
      obtain rfl := Option.some.inj hg
      by_cases hit : claim s = some (i, s i)
      · simpa only [part, hc s i t hit hi off, hit, ite_true] using hm s i t hit hi off
      · simp only [part, ite_eq_right hit]
        split <;> simp [hw])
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
/-- For fixed sets of opened coordinates, the expected sum of the weights of unopened
matches is at most the expected sum of all weights divided by the value cardinality.
Redrawing a correctly guessed unopened coordinate must not lower that guess's weight. -/
theorem expect_unopenedMatch_le [Fintype H] [Fintype E]
    (opened : H → Finset I) (locate : E → Option (I × V))
    (weight : (I → V) → H → E → ℝ)
    (nonneg : ∀ s h x, 0 ≤ weight s h x)
    (redraw : ∀ s h x i, locate x = some (i, s i) → i ∉ opened h →
        ∀ t, (∀ j ≠ i, t j = s j) → weight s h x ≤ weight t h x) :
    (𝔼 s, ∑ h, ∑ x, if UnopenedMatch (opened h) s (locate x) then weight s h x else 0) ≤
      (𝔼 s, ∑ h, ∑ x, weight s h x) / Fintype.card V :=
  expect_unopenedMatch_le_of_mask (fun _ => opened) locate weight nonneg redraw

end ProbabilityTheory.UniformTable
