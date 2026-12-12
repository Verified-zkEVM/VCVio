/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Model
public import Mathlib.Algebra.Order.BigOperators.Expect
public import ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure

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

export ProbabilityTheory.UniformTable
  (UnopenedMatch expect_unopenedMatch_le_of_mask expect_unopenedClaim_le expect_unopenedMatch_le)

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

end SLHDSA.SHAKE128s.HiddenRelease
