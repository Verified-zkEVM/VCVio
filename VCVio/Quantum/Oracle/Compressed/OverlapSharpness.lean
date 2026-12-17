/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchPrice

/-!
# Sharpness of the allowed-table comparison

A one-lane bit query flips exactly on forbidden answers. The reference leaves the uniform
allowed input unchanged. After embedding, each forbidden
answer contributes the square of twice its amplitude.
-/

public section
open Quantum Quantum.AllowedTable Quantum.AllowedTable.Parallel Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.AllowedTable.Parallel.OverlapSharpness
noncomputable section

variable {Y : Type} [Fintype Y] [DecidableEq Y] (A : Finset Y)

local notation "Bit" => (Fin 1 → ZMod 2)
local notation "Idx" => ((Unit × Bit) × (Unit → Y))

/-- Real phase of the response bit. -/
@[expose] def phase (b : Bit) : ℂ := if b 0 = 0 then 1 else -1

/-- The membership bit for a single cell. -/
@[expose] def test (f : Unit → Y) (_ : Unit) : Bit :=
  fun _ => if f () ∈ A then 0 else 1

/-- An unnormalized minus response with the uniform allowed table. -/
@[expose] def input : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 fun p => phase p.1.2 * uniformOn (fun _ => A) p.2

private theorem phase_norm (b : Bit) : ‖phase b‖ = 1 := by
  unfold phase
  split <;> simp

private theorem unchanged :
    tableOracle (test A) *ᵥ (input A).ofLp = (input A).ofLp := by
  funext ⟨⟨x,b⟩,f⟩
  rw [tableOracle_mulVec]
  change phase (b - test A f x) * uniformOn (fun _ => A) f = phase b * uniformOn (fun _ => A) f
  by_cases h : f () ∈ A
  · simp [test, phase, h]
  · simp [uniformOn, AllowedTable.cellUniform, cellAmp_of_notMem h]

private theorem embedded (ha : A.Nonempty) (m : Unit × Bit) (f : Unit → Y) :
    (((1 : Matrix (Unit × Bit) (Unit × Bit) ℂ) ⊗ₖ embed (fun _ => A)) *ᵥ
      (input A).ofLp) (m,f) = phase m.2 * uniformVec f := by
  rw [← embed_uniform (A := fun _ : Unit => A) (fun _ => ha)]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  simp [input, mul_left_comm]

private theorem amplitude (ha : A.Nonempty) (m : Unit × Bit) (f : Unit → Y) :
    (batchDiff (fun _ => A) (test A) •ᵥ input A).ofLp (m,f) =
      if f () ∈ A then 0 else -2 * phase m.2 * uniformVec f := by
  rw [ofLp_applyVec, batchDiff, sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    unchanged, tableOracle_mulVec]
  rcases m with ⟨x,b⟩
  simp only [tableOracleEquiv, Equiv.coe_fn_symm_mk, oracleEquiv_symm_apply, embedded A ha]
  have hb : b 0 = 0 ∨ b 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
  rcases hb with hb | hb <;> by_cases h : f () ∈ A <;>
    simp [phase, test, hb, h] <;> ring

theorem input_norm (ha : A.Nonempty) : ‖input A‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have count : Fintype.card (Unit × Bit) = 2 := by simp [ZMod.card]
  have per (m : Unit × Bit) : ∑ f : Unit → Y, ‖(input A).ofLp (m,f)‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Y).symm]
    simpa [input, phase_norm, uniformOn, AllowedTable.cellUniform, Complex.norm_real,
      Real.norm_eq_abs,
      Equiv.funUnique, Equiv.piUnique] using sum_cellAmp_sq ha
  simp [per, count]

theorem output_norm (ha : A.Nonempty) :
    ‖batchDiff (fun _ => A) (test A) •ᵥ input A‖ ^ 2 =
      4 * (1 - overlap A ^ 2) * ‖input A‖ ^ 2 := by
  rw [input_norm A ha, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have count : Fintype.card (Unit × Bit) = 2 := by simp [ZMod.card]
  have per (m : Unit × Bit) :
      ∑ f : Unit → Y, ‖(batchDiff (fun _ => A) (test A) •ᵥ input A).ofLp (m,f)‖ ^ 2 =
        4 * (1 - overlap A ^ 2) := by
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Y).symm]
    simp only [amplitude A ha, apply_ite norm, norm_zero, norm_mul, norm_neg, phase_norm,
      mul_one, uniformVec, Complex.norm_real, Real.norm_eq_abs, ite_pow,
      zero_pow (by decide : 2 ≠ 0), mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity :
      (0 : ℝ) ≤ (Fintype.card (Unit → Y) : ℝ))]
    have hc : (Finset.univ.filter fun a => a ∉ A) = Aᶜ := by ext; simp
    have hn : (0 : ℝ) < Fintype.card Y :=
      lt_of_lt_of_le (by exact_mod_cast ha.card_pos : (0 : ℝ) < A.card)
        (by exact_mod_cast Finset.card_le_univ A)
    rw [overlap, Real.sq_sqrt (by positivity)]
    simp [Equiv.funUnique, Equiv.piUnique, Finset.sum_ite, hc, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ A)]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun m _ => per m, Finset.sum_const, Finset.card_univ,
    count, nsmul_eq_mul]
  push_cast
  ring

section Joint

variable {G : Type} (hit : G → Bool)

/-- A hidden exception forces a bit flip even when the table answer is allowed. -/
@[expose] def jointRead (g : G) (f : Unit → Y) (x : Unit) : Bit :=
  if hit g then fun _ => 1 else test A f x

private theorem on_hit (ha : A.Nonempty) (g : G) (hg : hit g = true) :
    difference (fun _ => A) (test A) (jointRead A hit) g •ᵥ input A =
      (-2 : ℂ) • input (Finset.univ : Finset Y) := by
  ext ⟨⟨x, b⟩, f⟩
  rw [ofLp_applyVec, difference, sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    unchanged, tableOracle_mulVec]
  simp only [tableOracleEquiv, Equiv.coe_fn_symm_mk, oracleEquiv_symm_apply, embedded A ha]
  have hb : b 0 = 0 ∨ b 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
  rcases hb with hb | hb <;> simp [input, uniformOn_univ, jointRead, phase, hg, hb] <;> ring

variable [Fintype G] [DecidableEq G] [Nonempty G]

/-- Fraction of hidden values forcing a flip. -/
@[expose] def fraction : ℝ := ((Finset.univ.filter fun g => hit g = true).card : ℝ) / Fintype.card G

/-- The same input attains the maximal charge on each hit and the exact
forbidden fraction charge on each miss. -/
theorem joint_norm (ha : A.Nonempty) :
    ‖(blockDiagonal (difference (fun _ => A) (test A) (jointRead A hit)) *
      tensorColumn (AllowedTable.uniformState G).ofLp) •ᵥ input A‖ ^ 2 =
      4 * (fraction hit + (1 - fraction hit) * (1 - overlap A ^ 2)) * ‖input A‖ ^ 2 := by
  have : Nonempty Y := ha.to_subtype.map Subtype.val
  let m := ‖input A‖ ^ 2
  have block (g : G) :
      ‖difference (fun _ => A) (test A) (jointRead A hit) g •ᵥ input A‖ ^ 2 =
        (if hit g then 4 * overlap A ^ 2 * m else 0) + 4 * (1 - overlap A ^ 2) * m := by
    cases e : hit g with
    | true =>
      rw [on_hit A hit ha g e, norm_smul, mul_pow, input_norm _ Finset.univ_nonempty,
        norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, ite_eq_left rfl]
      dsimp only [m]
      rw [input_norm A ha]
      ring
    | false =>
      have eq : jointRead A hit g = test A := by funext f x; simp [jointRead, e]
      rw [ite_eq_right Bool.false_ne_true, zero_add]
      unfold difference
      rw [eq]
      exact output_norm A ha
  rw [mul_applyVec, tensorColumn_applyVec, norm_sq_blockDiagonal_applyVec_tensorVec]
  simp only [norm_sq_ofLp_uniformState, block, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  dsimp only [m, fraction]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Optimal uniform price for one lane with both sources of disagreement.
The hidden value and the table are independent on the encoded input. -/
theorem jointPrice_iff (ha : A.Nonempty) (rate : ℝ) :
    BatchPrice (fun _ : Unit => A) (fun _ : Unit => 1) (fun (_ : Unit) _ => test A)
        (fun _ _ => jointRead A hit) rate ↔
      4 * (fraction hit + (1 - fraction hit) * (1 - overlap A ^ 2)) ≤ rate := by
  constructor
  · intro h
    let v := input A
    have bound := h () () _ (posSemidef_vecMulVec_self_star v.ofLp)
    have tr : (vecMulVec v.ofLp (star v.ofLp)).trace.re = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa using trace_mul_vecMulVec_mul_conjTranspose_re (1 : Matrix Idx Idx ℂ) v.ofLp
    rw [MatrixMap.conj_apply, trace_mul_vecMulVec_mul_conjTranspose_re, tr, Nat.cast_one,
      one_mul, mul_comm (‖v‖ ^ 2)] at bound
    apply le_of_mul_le_mul_right _ (show 0 < ‖v‖ ^ 2 by rw [input_norm A ha]; norm_num)
    rw [← joint_norm A hit ha, EuclideanSpace.norm_sq_eq]
    exact bound
  · intro h a i ρ hp
    let route := fun (_ : Unit) (_ : Fin 1) => (Sum.inl () : Unit ⊕ Y)
    have localRead : LocalRead (footprint route) (test A) := by
      intro x f g e
      have he := e () (by simp [footprint, route])
      rw [show f = g from funext fun _ => he]
    have cap : fraction hit ≤ 1 := by
      unfold fraction
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)
    have upper := owners_trace_le_of_multiplicity_joint (fun _ : Unit => A) route
      (fun _ => ha) (test A) localRead (jointRead A hit) (fun _ _ => (Finset.univ : Finset Unit))
      (fun _ g _ _ => hit g) (by
        intro g x j ok f
        simp [jointRead, ok () (Finset.mem_univ _)])
      (d := 1) (by simp) (δ := fraction hit) (p := 1 - overlap A ^ 2)
      (by unfold fraction; positivity) (by simpa using cap) (by intros; exact le_rfl)
      (by intros; exact le_rfl) hp
    refine upper.trans (mul_le_mul_of_nonneg_left ?_ hp.trace_re_nonneg)
    simpa using h

end Joint

/-- The one-lane membership read has batch price `rate` for the allowed set `A`. Both orders of
reading and embedding use the same test with no hidden exceptions. -/
@[expose] def price (rate : ℝ) : Prop :=
  BatchPrice (fun _ : Unit => A) (fun _ : Unit => 1)
    (fun (_ : Unit) _ => test A) (fun _ _ (_ : Unit) => test A) rate

/-- The optimal local price for this oracle is four times the forbidden
fraction. The lower bound uses the same mixed-state interface as the
adaptive comparison. -/
theorem price_iff (ha : A.Nonempty) (rate : ℝ) :
    price A rate ↔ 4 * (1 - overlap A ^ 2) ≤ rate := by
  have e : jointRead A (fun _ : Unit => false) = fun _ => test A := by
    funext g f x
    simp [jointRead]
  simpa [price, fraction, e] using jointPrice_iff A (fun _ : Unit => false) ha rate

/-- If `K` times the overlap loss bounds the one-lane price whenever a single answer is forbidden,
then `8 ≤ K`. -/
theorem linear_coefficient_ge_eight (K : ℝ)
    (h : ∀ n : ℕ, let S := (Finset.univ : Finset (Fin (n + 2))).erase 0
      price S (K * (1 - overlap S))) : 8 ≤ K := by
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (8 - K))
  let S := (Finset.univ : Finset (Fin (n + 2))).erase 0
  have card : S.card = n + 1 := by simp [S]
  have he : overlap S ^ 2 = ((n : ℝ) + 1) / (n + 2) := by
    rw [overlap, Real.sq_sqrt (by positivity), card, Fintype.card_fin]
    push_cast
    rfl
  have one : 1 - overlap S ^ 2 = 1 / ((n : ℝ) + 2) := by
    rw [he]
    field_simp
    ring
  have low := (price_iff S (Finset.card_pos.mp (by rw [card]; omega)) _).mp (h n)
  have gap : 0 < 1 - overlap S := by
    have pos : 0 < 1 - overlap S ^ 2 := by rw [one]; positivity
    nlinarith
  have hk : 4 * (1 + overlap S) ≤ K := by
    apply le_of_mul_le_mul_right _ gap
    linarith only [low]
  have small : 4 / ((n : ℝ) + 2) < 8 - K :=
    (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ (by linarith : 0 < 8 - K)).mp hn
      linarith)
  have bound : 1 - overlap S ≤ 1 / ((n : ℝ) + 2) := by
    rw [← one]
    nlinarith [(overlap_mem S).1, (overlap_mem S).2]
  rw [div_eq_mul_inv] at small bound
  linarith only [hk, small, bound]

end
end Quantum.AllowedTable.Parallel.OverlapSharpness
