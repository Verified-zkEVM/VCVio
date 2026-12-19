/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchPrice

/-!
# Sharpness of the hidden exception coefficient

Take a single lane, no table cells and a bit response in the state `(|0⟩ - |1⟩) / √2`.
A hidden hit flips the phase. The squared norm of the difference attains
four times the hit fraction for every superposition over user addresses.
-/

public section
open Quantum Quantum.AllowedTable Quantum.AllowedTable.Parallel Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.AllowedTable.Parallel.TaggedSharpness
noncomputable section

variable {U G : Type} [Fintype U] [DecidableEq U]

local notation "Bit" => (Fin 1 → ZMod 2)
local notation "Idx" => ((U × Bit) × (Empty → Unit))

/-- An arbitrary address vector with an antisymmetric bit response. -/
@[expose] def minus (a : U → ℂ) : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 fun p => if p.1.2 0 = 0 then a p.1.1 else -a p.1.1

/-- The query adds one exactly on a hit for the addressed user. -/
@[expose] def flip (hit : G → Bool) (g : U → G) (_ : Empty → Unit) (u : U) : Bit :=
  fun _ => if hit (g u) then 1 else 0

/-- The signed difference is either zero or minus twice the input amplitude. -/
theorem amplitude (a : U → ℂ) (hit : G → Bool) (g : U → G) (p : Idx) :
    (difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0) (flip hit) g
      •ᵥ minus a).ofLp p =
      if hit (g p.1.1) then -2 * (minus a).ofLp p else 0 := by
  have e : embed (fun _ : Empty => (∅ : Finset Unit)) = 1 := by
    ext f g
    simp [embed, Matrix.one_apply, Subsingleton.elim f g]
  rw [difference, e, one_kronecker_one, mul_one, one_mul]
  rcases p with ⟨⟨x, b⟩, t⟩
  simp only [ofLp_applyVec, sub_mulVec, Pi.sub_apply, tableOracle_mulVec,
    tableOracleEquiv, Equiv.coe_fn_symm_mk, oracleEquiv_symm_apply]
  have hb : b 0 = 0 ∨ b 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
  rcases hb with hb | hb <;> cases he : hit (g x) <;>
    simp [minus, flip, he, hb] <;> ring

omit [Fintype U] [DecidableEq U] in
/-- A nonzero address amplitude gives a nonzero test vector. -/
theorem minus_ne_zero (a : U → ℂ) (u : U) (hu : a u ≠ 0) : minus a ≠ 0 := by
  intro e
  have h := congrArg (fun v : EuclideanSpace ℂ Idx =>
    v.ofLp ((u, 0), fun _ => ())) e
  exact hu (by simpa [minus] using h)

/-- The one-lane hidden override price is attained for any finite user set
and any hit predicate, with the hidden tuple initially uniform. -/
theorem hidden_price_eq [Fintype G] [DecidableEq G] [Nonempty G]
    (a : U → ℂ) (hit : G → Bool) :
    ‖(blockDiagonal (difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0)
        (flip (U := U) hit)) * tensorColumn (AllowedTable.uniformState (U → G)).ofLp)
      •ᵥ minus a‖ ^ 2 =
      4 * (((Finset.univ.filter fun g => hit g = true).card : ℝ) / Fintype.card G) *
        ‖minus a‖ ^ 2 := by
  rw [mul_applyVec, tensorColumn_applyVec, norm_sq_blockDiagonal_applyVec_tensorVec]
  simp only [norm_sq_ofLp_uniformState, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [amplitude, apply_ite norm, norm_mul, norm_neg, norm_zero,
    show ‖(2 : ℂ)‖ = 2 by norm_num,
    ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite,
    mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← coordinate_hit_fraction p.1.1 hit]
  ring

/-- The optimal batch price for this family is exactly four times the
single-coordinate hit fraction, for every nonempty finite user set. -/
theorem batchPrice_iff [Nonempty U] [Fintype G] [DecidableEq G] [Nonempty G]
    (hit : G → Bool) (rate : ℝ) :
    BatchPrice (fun _ : Empty => (∅ : Finset Unit)) (fun _ : Unit => 1)
      (fun (_ : Unit) _ _ _ _ => (0 : ZMod 2)) (fun _ _ => flip (U := U) hit) rate ↔
    4 * (((Finset.univ.filter fun g => hit g = true).card : ℝ) / Fintype.card G) ≤ rate := by
  constructor
  · intro price
    let a := fun _ : U => (1 : ℂ)
    let v := minus a
    have hn : 0 < ‖v‖ ^ 2 := by
      obtain ⟨u⟩ := ‹Nonempty U›
      exact sq_pos_of_pos (norm_pos_iff.mpr (minus_ne_zero a u one_ne_zero))
    have bound := price () () _ (posSemidef_vecMulVec_self_star v.ofLp)
    have tr : (vecMulVec v.ofLp (star v.ofLp)).trace.re = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa using trace_mul_vecMulVec_mul_conjTranspose_re (1 : Matrix Idx Idx ℂ) v.ofLp
    rw [MatrixMap.conj_apply, trace_mul_vecMulVec_mul_conjTranspose_re, tr, Nat.cast_one,
      one_mul, mul_comm (‖v‖ ^ 2)] at bound
    apply le_of_mul_le_mul_right _ hn
    rw [← hidden_price_eq a hit, EuclideanSpace.norm_sq_eq]
    exact bound
  · intro h
    have exactPrice := batchPrice_of_tags (fun _ : Empty => (∅ : Finset Unit))
      (fun _ : Unit => 1) (fun (_ : Unit) _ _ (_ : U) _ => (0 : ZMod 2))
      (fun _ _ _ _ => .inr 0) (fun _ _ => flip (U := U) hit) id (fun _ _ x _ => x)
      (fun _ _ _ z _ _ => hit z) (fun c => nomatch c) (fun _ _ _ _ _ _ => rfl)
      Function.injective_id (by
        intro _ _ g x j hx f
        exact ite_eq_right (by simp [hx x rfl]))
      (δ := ((Finset.univ.filter fun g => hit g = true).card : ℝ) / Fintype.card G)
      (p := 0) (by positivity) (fun _ _ _ _ _ _ => le_rfl) (by intros; simp [laneLoss])
    rw [mul_zero, add_zero] at exactPrice
    intro a i ρ hp
    exact (exactPrice a i ρ hp).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) hp.trace_re_nonneg)

end
end Quantum.AllowedTable.Parallel.TaggedSharpness
