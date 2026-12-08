/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Model
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Prod

/-!
# Query weights before coordinate release

A locator assigns each basis address at most one coordinate and one guess. An
execution supplies unnormalized query states on its classical histories. If
redrawing an unopened coordinate preserves its history's state, averaging
the weight of all unopened matches costs one inverse coordinate cardinality.
The states on different locator fibres come from the same execution.
-/

public section

open Matrix Quantum
open scoped BigOperators ComplexOrder

namespace SLHDSA.SHAKE128s.HiddenRelease

variable {I V H E : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

/-- Values available from a fixed release ledger. -/
def openedValues (opened : Finset I) (s : I → V) : I → Option V :=
  fun i => if i ∈ opened then some (s i) else none

omit [Fintype I] [Fintype V] [Nonempty V] in
/-- Redrawing an unopened coordinate preserves all available values. -/
theorem openedValues_update (opened : Finset I) (s : I → V) (i : I) (v : V)
    (hi : i ∉ opened) : openedValues opened (Function.update s i v) = openedValues opened s := by
  funext j
  by_cases hj : j ∈ opened
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [openedValues, hj, Function.update_of_ne hji]
  · simp [openedValues, hj]

/-- A basis address locates and guesses a coordinate still unopened on this history. -/
def UnopenedMatch (opened : Finset I) (s : I → V) (claim : Option (I × V)) : Prop :=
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
    (fun s _ _ => ite_nonneg (hw s) le_rfl) (fun s _ => mask s)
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

/-- A common expected incidence bound on every finite set of branches extends to their
entire summable family under a finite uniform choice of the table. -/
theorem expect_tsum_le_of_finset {S J : Type*} [Fintype S] (f : S → J → ℝ) {b : ℝ}
    (hs : ∀ s, Summable (f s)) (hf : ∀ F : Finset J, (𝔼 s, ∑ a ∈ F, f s a) ≤ b) :
    (𝔼 s, ∑' a, f s a) ≤ b := by
  simp only [Fintype.expect_eq_sum_div_card] at hf ⊢
  exact le_of_tendsto ((tendsto_finsetSum Finset.univ
    (fun s _ => (hs s).hasSum)).div_const _) (Filter.Eventually.of_forall hf)

open Classical in
/-- Projector onto the basis addresses matching an unopened coordinate. -/
noncomputable def unopenedMatchProjector [DecidableEq E] (opened : Finset I) (s : I → V)
    (locate : E → Option (I × V)) : Matrix E E ℂ :=
  Matrix.diagonal fun x => if UnopenedMatch opened s (locate x) then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] in
/-- The projected trace is the total diagonal mass on unopened matching addresses. -/
theorem trace_unopenedMatchProjector [Fintype E] [DecidableEq E]
    (opened : Finset I) (s : I → V) (locate : E → Option (I × V)) (M : Matrix E E ℂ) :
    (MatrixMap.conj (unopenedMatchProjector opened s locate) M).trace.re =
      open Classical in ∑ x, if UnopenedMatch opened s (locate x) then (M x x).re else 0 := by
  classical
  have hself : (unopenedMatchProjector opened s locate)ᴴ =
      unopenedMatchProjector opened s locate := by
    simp only [unopenedMatchProjector, diagonal_conjTranspose]
    congr 1
    funext x
    split_ifs <;> simp_all
  rw [MatrixMap.conj_apply, hself]
  simp only [unopenedMatchProjector, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all

/-- The query-projector bound for sample-dependent release masks that preserve the
locator’s release status when its value is redrawn. -/
theorem expect_trace_unopenedMatch_le_of_mask [Fintype H] [Fintype E] [DecidableEq E]
    (opened : (I → V) → H → Finset I) (locate : E → Option (I × V))
    (state : (I → V) → H → SubState E)
    (mask : ∀ s h i v, i ∈ opened (Function.update s i v) h ↔ i ∈ opened s h)
    (redraw : ∀ s h i v, i ∉ opened s h → state (Function.update s i v) h = state s h) :
    (𝔼 s, ∑ h, (MatrixMap.conj (unopenedMatchProjector (opened s h) s locate)
      (state s h).matrix).trace.re) ≤
      (𝔼 s, ∑ h, (state s h).matrix.trace.re) / Fintype.card V := by
  classical
  simp_rw [trace_unopenedMatchProjector]
  simp only [Matrix.trace, Complex.re_sum]
  exact expect_unopenedMatch_le_of_mask opened locate (fun s h x => ((state s h).matrix x x).re)
    (fun s h _ => (Complex.nonneg_iff.mp (state s h).posSemidef.diag_nonneg).1) mask
    (fun s h i v hi => by rw [redraw s h i v hi])

/-- Redraw invariance of the full unopened substates gives a query-projector bound without
a multiplicative cost for the number of locators. -/
theorem expect_trace_unopenedMatch_le [Fintype H] [Fintype E] [DecidableEq E]
    (opened : H → Finset I) (locate : E → Option (I × V))
    (state : (I → V) → H → SubState E)
    (redraw : ∀ s h i v, i ∉ opened h → state (Function.update s i v) h = state s h) :
    (𝔼 s, ∑ h,
      (MatrixMap.conj (unopenedMatchProjector (opened h) s locate) (state s h).matrix).trace.re) ≤
        (𝔼 s, ∑ h, (state s h).matrix.trace.re) / Fintype.card V :=
  expect_trace_unopenedMatch_le_of_mask (fun _ => opened) locate state
    (fun _ _ _ _ => Iff.rfl) redraw

open Classical in
/-- At a located address, use its canonical answer when the visible value matches its guess.
Every other address receives its base answer. -/
noncomputable def openOverlay {X Y : Type*} (base canonical : X → Y)
    (locate : X → Option (I × V)) (visible : I → Option V) (x : X) : Y :=
  match locate x with
  | none => base x
  | some (i, v) => if visible i = some v then canonical x else base x

omit [Fintype I] [Fintype V] [Nonempty V] in
/-- A full overlay and its opened restriction agree away from unopened matches. -/
theorem openOverlay_eq_full_of_not_unopenedMatch {X Y : Type*} (base canonical : X → Y)
    (locate : X → Option (I × V)) (opened : Finset I) (s : I → V) (x : X)
    (h : ¬ UnopenedMatch opened s (locate x)) :
    openOverlay base canonical locate (openedValues opened s) x =
      openOverlay base canonical locate (fun i => some (s i)) x := by
  classical
  cases hx : locate x with
  | none => simp [openOverlay, hx]
  | some iv =>
    obtain ⟨i, v⟩ := iv
    by_cases hi : i ∈ opened
    · simp [openOverlay, hx, openedValues, hi]
    · have hv : s i ≠ v := fun heq => h ⟨i, v, hx, hi, heq⟩
      simp [openOverlay, hx, openedValues, hi, hv]

/-- A finite sum over functions is the average, over the values of one coordinate, of the sum
over the functions redrawn at that coordinate. -/
theorem sum_eq_sum_mul_sum_update (i : I) (f : (I → V) → ℝ) :
    ∑ s, f s = ∑ s, (Fintype.card V : ℝ)⁻¹ * ∑ v, f (Function.update s i v) := by
  classical
  let split := Equiv.funSplitAt i V
  have hrest (a b : V) (g : {j : I // j ≠ i} → V) :
      Function.update (split.symm (a, g)) i b = split.symm (b, g) := by
    apply split.injective
    rw [split.apply_symm_apply]
    ext j
    · simp [split]
    · simp [split, Function.update_of_ne, j.property]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc ∑ s, f s = ∑ p : V × ({j : I // j ≠ i} → V), f (split.symm p) :=
        Fintype.sum_equiv split _ _ fun s => by rw [split.symm_apply_apply]
    _ = ∑ p : V × ({j : I // j ≠ i} → V), (Fintype.card V : ℝ)⁻¹ *
          ∑ v, f (split.symm (v, p.2)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
        exact Finset.sum_comm
    _ = _ := by
        refine (Fintype.sum_equiv split _ _ fun s => ?_).symm
        rw [show s = split.symm (split s) from (split.symm_apply_apply s).symm]
        simp only [split.apply_symm_apply, hrest]

end SLHDSA.SHAKE128s.HiddenRelease
