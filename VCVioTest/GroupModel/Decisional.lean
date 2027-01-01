/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericDDH
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

/-!
# Relation-kernel examples and separations

With one group operation over the field with 101 elements, the decisional bound for the DDH
polynomial lists (`ddhTables_sameKernel`) is `45/101`. Repeated
variables introduce a relation, and one free equality test between the repeated entries
separates the hidden-point runs by more than the decisional bound would allow, so its kernel
clause cannot be dropped. Zero padding preserves the vanishing condition but is observable
through the fresh handle returned by a group operation, so its length clause cannot be dropped
either.

The attack half tests the relation `h₁ - h₂` of the repeated-variable tables against zero, with
advantage at least `16/17` (`hᵢ` is the representation of handle `i`). Over the field with three
elements the tables `[0, 0]` and `[0, X₀ ^ 3 - X₀]` have different kernels, and the same test of
`h₁` has advantage `0` on them.
-/

public section

open OracleComp OracleSpec MeasureTheory MvPolynomial
open scoped ENNReal

namespace GroupModel

/-- Repeating one variable creates a linear relation absent from independent variables. -/
theorem repeated_variable_not_sameKernel :
    ¬ SameKernel (F := ZMod 5) (ι := Fin 3)
      (fun _ : Unit => [1, X 0, X 0]) (fun _ : Unit => [1, X 0, X 1]) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro h
  have he := h.eq_iff () (Pi.single 1 1) (Pi.single 2 1)
  simp [evRepr_apply, Pi.single_apply] at he

/-- Uniform generic DDH runs with one group operation over the field with 101 elements differ by
at most `45/101`, jointly with the hidden point: each side has `choose 6 2 = 15` collision pairs,
at degree two on the left and degree one on the right. -/
theorem ddh_uniform_bound {α : Type} [MeasurableSpace (((Fin 3) → ZMod 101) × α)]
    (oa : OracleComp (genSpec (ZMod 101) groupSig) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) 1) :
    measureETVDist
      (do let x ← $ᵗ ((Fin 3) → ZMod 101)
          let z ← runGen (symbolic (ZMod 101) groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) oa (fun _ => [1, X 0, X 1, X 0 * X 1])
          pure (x, z.1))
      (do let x ← $ᵗ ((Fin 3) → ZMod 101)
          let z ← runGen (symbolic (ZMod 101) groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) oa (fun _ => [1, X 0, X 1, X 2])
          pure (x, z.1)) ≤ 45 / 101 := by
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hb := measureETVDist_runGen_sameKernel_uniform_le oa hq
    (fun _ => [1, X 0, X 1, X 0 * X 1]) (fun _ => [1, X 0, X 1, X 2])
    (ddhTables_degreeLE (F := ZMod 101)).1 (ddhTables_degreeLE (F := ZMod 101)).2
    ddhTables_sameKernel
  refine hb.trans (le_of_eq ?_)
  simp [ZMod.card, Nat.choose]
  simp only [div_eq_mul_inv]
  ring

/-- The kernel clause of `SameKernel` cannot be dropped from
`measureETVDist_runGen_sameKernel_uniform_le`. Over the field with 17 elements the tables
`[1, X₀, X₀]` and `[1, X₀, X₁]` have the same length and degree one but different relation
kernels. One free equality test between their last two entries separates the uniform
hidden-point runs by at least `16/17`, more than that theorem's right side for these tables with
no group operations, `12/17`. -/
theorem kernel_clause_separation :
    let T₀ : Tbl (fun _ : Unit => MvPolynomial (Fin 2) (ZMod 17)) := fun _ => [1, X 0, X 0]
    let T₁ : Tbl (fun _ : Unit => MvPolynomial (Fin 2) (ZMod 17)) := fun _ => [1, X 0, X 1]
    let oa : OracleComp (genSpec (ZMod 17) groupSig) Bool :=
      (genSpec (ZMod 17) groupSig).query (.inl (.eq () 1 2))
    let : MeasurableSpace ((Fin 2 → ZMod 17) × Bool) := ⊤
    let dist := measureETVDist
      (do let x ← $ᵗ (Fin 2 → ZMod 17)
          let z ← runGen (symbolic (ZMod 17) groupSig (Fin 2))
            (fun _ p => MvPolynomial.eval x p) oa T₀
          pure (x, z.1))
      (do let x ← $ᵗ (Fin 2 → ZMod 17)
          let z ← runGen (symbolic (ZMod 17) groupSig (Fin 2))
            (fun _ p => MvPolynomial.eval x p) oa T₁
          pure (x, z.1))
    (∀ s, (T₀ s).length = (T₁ s).length) ∧ DegreeLE 1 T₀ ∧ DegreeLE 1 T₁ ∧
      ¬ SameKernel T₀ T₁ ∧ (16 / 17 : ℝ≥0∞) ≤ dist ∧
      (((∑ s, (T₀ s).length) + 0 + 1).choose 2 : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (ZMod 17)) +
        (((∑ s, (T₁ s).length) + 0 + 1).choose 2 : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (ZMod 17)) < dist := by
  intro T₀ T₁ oa _ dist
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hsep : (1 : ℝ≥0∞) ≤ dist + 1 / 17 := by
    have hrun (T : Tbl (fun _ : Unit => MvPolynomial (Fin 2) (ZMod 17)))
        (x : Fin 2 → ZMod 17) :
        runGen (symbolic (ZMod 17) groupSig (Fin 2)) (fun _ p => MvPolynomial.eval x p) oa T =
          pure (decide (MvPolynomial.eval x (lookup T () 1) =
            MvPolynomial.eval x (lookup T () 2)), T) := rfl
    simp only [dist, hrun, pure_bind]
    let left : ProbComp ((Fin 2 → ZMod 17) × Bool) := do
      let x ← $ᵗ (Fin 2 → ZMod 17)
      pure (x, decide (MvPolynomial.eval x (lookup T₀ () 1) =
        MvPolynomial.eval x (lookup T₀ () 2)))
    let right : ProbComp ((Fin 2 → ZMod 17) × Bool) := do
      let x ← $ᵗ (Fin 2 → ZMod 17)
      pure (x, decide (MvPolynomial.eval x (lookup T₁ () 1) =
        MvPolynomial.eval x (lookup T₁ () 2)))
    have h := prEvent_le_prEvent_add_measureETVDist left right
      (fun w => w.2 = true) Measurable.of_discrete
    have hl : Pr{let w ← left}[w.2 = true] = 1 := by
      simp [left, T₀, lookup]
    have hr : Pr{let w ← right}[w.2 = true] ≤ 1 / 17 := by
      have hsz := prEvent_eval_eq_zero_univ_le_div (F := ZMod 17) (ι := Fin 2) (d := 1)
        (X 0 - X 1) (sub_ne_zero.mpr ((MvPolynomial.X_injective (σ := Fin 2) (R := ZMod 17)).ne
          (by decide)))
        ((MvPolynomial.totalDegree_sub _ _).trans (by simp))
      simpa [right, T₁, lookup, sub_eq_zero, ZMod.card] using hsz
    rw [hl] at h
    exact h.trans ((add_le_add hr le_rfl).trans_eq (add_comm _ _))
  have h16 : (16 / 17 : ℝ≥0∞) ≤ dist := by
    have hs : (16 / 17 : ℝ≥0∞) = 1 - 1 / 17 := by
      refine ENNReal.eq_sub_of_add_eq (by norm_num) ?_
      rw [ENNReal.div_add_div_same]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    rw [hs]
    exact tsub_le_iff_right.mpr hsep
  refine ⟨fun _ => rfl, ?_, ?_, ?_, h16, ?_⟩
  · intro s p hp
    simp only [T₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  · intro s p hp
    simp only [T₁, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  · intro h
    have he := h.eq_iff () (Pi.single 1 1) (Pi.single 2 1)
    simp [T₀, T₁, evRepr_apply, Pi.single_apply] at he
  · refine lt_of_lt_of_le ?_ h16
    simp only [T₀, T₁, Fintype.sum_unique, List.length_cons, List.length_nil, ZMod.card]
    rw [← add_mul, mul_one_div]
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num [Nat.choose])

/-- The vanishing condition alone cannot hide unequal lengths: a fresh handle separates
empty and singleton-zero tables with joint uniform-run distance one. -/
theorem empty_zero_uniform_separation :
    let T₀ : Tbl (fun _ : Unit => MvPolynomial (Fin 3) (ZMod 5)) := fun _ => []
    let T₁ : Tbl (fun _ : Unit => MvPolynomial (Fin 3) (ZMod 5)) := fun _ => [0]
    let oa : OracleComp (genSpec (ZMod 5) groupSig) Handle :=
      (genSpec (ZMod 5) groupSig).query (.inl (.add () 0 0))
    let : MeasurableSpace (((Fin 3) → ZMod 5) × Handle) := ⊤
    (∀ s (r : Coeffs (ZMod 5)), evRepr (T₀ s) r = 0 ↔ evRepr (T₁ s) r = 0) ∧
    ¬ SameKernel T₀ T₁ ∧
    measureETVDist
      (do let x ← $ᵗ ((Fin 3) → ZMod 5)
          let z ← runGen (symbolic (ZMod 5) groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) oa T₀
          pure (x, z.1))
      (do let x ← $ᵗ ((Fin 3) → ZMod 5)
          let z ← runGen (symbolic (ZMod 5) groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) oa T₁
          pure (x, z.1)) = 1 := by
  dsimp only
  refine ⟨by simp [evRepr_apply], ?_, ?_⟩
  · intro h
    have hl := (h ()).1
    simp at hl
  · let : MeasurableSpace (((Fin 3) → ZMod 5) × Handle) := ⊤
    let left : ProbComp (((Fin 3) → ZMod 5) × Handle) := do
      let x ← $ᵗ ((Fin 3) → ZMod 5)
      pure (x, 0)
    let right : ProbComp (((Fin 3) → ZMod 5) × Handle) := do
      let x ← $ᵗ ((Fin 3) → ZMod 5)
      pure (x, 1)
    change measureETVDist left right = 1
    apply le_antisymm (measureETVDist_le_one left right)
    have h := prEvent_le_prEvent_add_measureETVDist left right
      (fun w => w.2 = 0) Measurable.of_discrete
    simpa [left, right] using h

/-! The attack half. These tests check that the hypotheses of
`sub_div_le_prEvent_runGen_reprZeroTest_sub_uniform` and `prEvent_runGen_reprZeroTest_eq` hold at
concrete tables and that the theorems give the stated values. They fail if a theorem gains a
hypothesis that these instances do not satisfy, or if its bound or exact value changes. -/

/-- The attack half at the tables of `kernel_clause_separation`. Over the field with 17 elements,
`[1, X₀, X₀]` and `[1, X₀, X₁]` differ in the relation `h₁ - h₂` (`hᵢ` the representation of
handle `i`), which evaluates to zero on the
first table and to `X₀ - X₁` on the second. The test of `h₁ - h₂` against zero has advantage at
least `16/17`, the value that `kernel_clause_separation` gives for one free equality test. -/
theorem kernel_clause_attack :
    let T₀ : Tbl (fun _ : Unit => MvPolynomial (Fin 2) (ZMod 17)) := fun _ => [1, X 0, X 0]
    let T₁ : Tbl (fun _ : Unit => MvPolynomial (Fin 2) (ZMod 17)) := fun _ => [1, X 0, X 1]
    let r : Coeffs (ZMod 17) := Pi.single 1 1 - Pi.single 2 1
    (16 / 17 : ℝ≥0∞) ≤
      Pr{let x ← $ᵗ (Fin 2 → ZMod 17); let z ← (runGen (symbolic (ZMod 17) (discreteSig Unit)
        (Fin 2)) (fun _ p => MvPolynomial.eval x p) (reprZeroTest () r 3) T₀)}[z.1 = true] -
      Pr{let x ← $ᵗ (Fin 2 → ZMod 17); let z ← (runGen (symbolic (ZMod 17) (discreteSig Unit)
        (Fin 2)) (fun _ p => MvPolynomial.eval x p) (reprZeroTest () r 3) T₁)}[z.1 = true] := by
  intro T₀ T₁ r
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hr : ∀ i, 3 ≤ i → r i = 0 := fun i hi => by
    simp [r, (Nat.lt_of_lt_of_le (by norm_num : 1 < 3) hi).ne',
      (Nat.lt_of_lt_of_le (by norm_num : 2 < 3) hi).ne']
  have h₀ : evRepr (T₀ ()) r = 0 := by
    simp [T₀, r, evRepr_apply, Finset.sum_range_succ, Pi.single_apply]
  have h₁ : evRepr (T₁ ()) r = X 0 - X 1 := by
    simp [T₁, r, evRepr_apply, Finset.sum_range_succ, Pi.single_apply, sub_eq_add_neg]
  have hW : evRepr (T₁ ()) r ≠ 0 := by
    rw [h₁]
    exact sub_ne_zero.mpr ((MvPolynomial.X_injective (σ := Fin 2) (R := ZMod 17)).ne (by decide))
  have hd : (evRepr (T₁ ()) r).totalDegree ≤ 1 := by
    rw [h₁]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hb := sub_div_le_prEvent_runGen_reprZeroTest_sub_uniform () r hr T₀ T₁
    (by simp [T₀]) (by simp [T₁]) h₀ hW hd
  refine le_of_eq_of_le ?_ hb
  simp only [ZMod.card, Nat.cast_one, Nat.cast_ofNat]
  refine ENNReal.eq_sub_of_add_eq (by norm_num) ?_
  rw [ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- The distinguisher of the attack half gains nothing from a formal difference between the
kernels alone (#846: such a difference is not an attack). Over the field with three elements,
`x ^ 3 = x` for every `x`, so the tables `[0, 0]` and `[0, X₀ ^ 3 - X₀]` have different relation
kernels and the same values at every point. The relation `h₁` evaluates to
zero on the first table and to `W = X₀ ^ 3 - X₀ ≠ 0`, of total degree three, on the second. The
test of `h₁` against zero returns `true` with probability one on both tables, so its advantage
is `0`. This is the boundary case of `sub_div_le_prEvent_runGen_reprZeroTest_sub_uniform`, whose
bound `1 - 3 / 3` is `0` too. It does not show that every distinguisher fails on these tables. -/
theorem formal_difference_reprZeroTest_no_advantage :
    let T₀ : Tbl (fun _ : Unit => MvPolynomial (Fin 1) (ZMod 3)) := fun _ => [0, 0]
    let T₁ : Tbl (fun _ : Unit => MvPolynomial (Fin 1) (ZMod 3)) := fun _ => [0, X 0 ^ 3 - X 0]
    let r : Coeffs (ZMod 3) := Pi.single 1 1
    evRepr (T₀ ()) r = 0 ∧ evRepr (T₁ ()) r ≠ 0 ∧ (evRepr (T₁ ()) r).totalDegree ≤ 3 ∧
      Pr{let x ← $ᵗ (Fin 1 → ZMod 3); let z ← (runGen (symbolic (ZMod 3) (discreteSig Unit)
        (Fin 1)) (fun _ p => MvPolynomial.eval x p) (reprZeroTest () r 2) T₀)}[z.1 = true] = 1 ∧
      Pr{let x ← $ᵗ (Fin 1 → ZMod 3); let z ← (runGen (symbolic (ZMod 3) (discreteSig Unit)
        (Fin 1)) (fun _ p => MvPolynomial.eval x p) (reprZeroTest () r 2) T₁)}[z.1 = true] = 1 ∧
      (1 : ℝ≥0∞) - ((3 : ℕ) : ℝ≥0∞) / Fintype.card (ZMod 3) = 0 := by
  intro T₀ T₁ r
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr : ∀ i, 2 ≤ i → r i = 0 := fun i hi => by
    simp [r, (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hi).ne']
  have h₀ : evRepr (T₀ ()) r = 0 := by
    simp [T₀, evRepr_apply, Finset.sum_range_succ]
  have h₁ : evRepr (T₁ ()) r = X 0 ^ 3 - X 0 := by
    simp [T₁, r, evRepr_apply, Pi.single_apply]
  refine ⟨h₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁]
    intro h
    have h3 := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp h)
    simp [MvPolynomial.totalDegree_X_pow] at h3
  · rw [h₁]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X_pow])
  · rw [prEvent_runGen_reprZeroTest_eq _ () r hr T₀ (by simp [T₀]), h₀]
    exact prEvent_eq_one_of_forall_mem_support _ _ fun x _ => by simp
  · have hx : ∀ y : ZMod 3, y ^ 3 = y := by decide
    rw [prEvent_runGen_reprZeroTest_eq _ () r hr T₁ (by simp [T₁]), h₁]
    exact prEvent_eq_one_of_forall_mem_support _ _ fun x _ => by simp [hx]
  · simp only [ZMod.card, Nat.cast_ofNat]
    rw [ENNReal.div_self (by norm_num) (by norm_num), tsub_self]

end GroupModel
