/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalHybrid

/-!
# Joint accounting for a key slice and nonce aliases

Sum over the key before combining the branches of an adaptive program.
Signing consumes an alias allowance without advancing the direct depth.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire

/-- Unnormalized comparison over all keys. The alias reserve includes
one final submission in addition to the remaining signing requests. -/
@[expose] def SliceBound (d Q s : ℕ) (mass : Digest → ℝ≥0∞) (ref tr : ℝ≥0∞) : Prop :=
  (∑' key, mass key) ^ (2⁻¹ : ℝ) ≤
    (2 ^ 128 * ref + (s + 1) * tr) ^ (2⁻¹ : ℝ) +
    (d * (4 * Q * tr)) ^ (2⁻¹ : ℝ)

namespace SliceBound

variable {d Q s : ℕ} {mass : Digest → ℝ≥0∞} {ref tr : ℝ≥0∞}

private theorem stop_le (nonce : Option Digest) :
    (∑' key, if nonce = some key then tr else mass key) ≤ tr + ∑' key, mass key := by
  cases nonce with
  | none => simp
  | some r =>
    calc
      _ ≤ ∑' key, ((if key = r then tr else 0) + mass key) := by
        refine tsum_le_tsum fun key => ?_
        by_cases h : key = r
        · subst key
          simp
        · simp [h, Ne.symm h]
      _ = _ := by rw [tsum_add, tsum_ite_eq]

/-- A parsed forgery nonce charges at most one key. -/
theorem terminal (nonce : Option Digest) :
    SliceBound d Q s (fun key => if nonce = some key then tr else ref) ref tr := by
  apply le_trans _ le_self_add
  refine ENNReal.rpow_le_rpow ((stop_le nonce).trans ?_) (by norm_num)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _, Nat.cast_pow,
    Nat.cast_ofNat, add_comm tr, add_mul, one_mul]
  exact add_le_add le_rfl le_add_self

/-- Summation over classical outcomes spends their combined surviving trace. -/
theorem branches {ι : Type} {f : ι → Digest → ℝ≥0∞} {g t : ι → ℝ≥0∞}
    (b : ∀ z, SliceBound d Q s (f z) (g z) (t z)) (ht : ∑' z, t z ≤ tr) :
    SliceBound d Q s (fun key => ∑' z, f z key) (∑' z, g z) tr := by
  unfold SliceBound at *
  have h := rpow_inv_two_tsum_le_of_le_add b
  rw [tsum_comm]
  simp only [tsum_add, ENNReal.tsum_mul_left] at h
  exact h.trans (add_le_add (ENNReal.rpow_le_rpow
    (add_le_add le_rfl (mul_le_mul_right ht _)) (by norm_num))
    (ENNReal.rpow_le_rpow (mul_le_mul_right (mul_le_mul_right ht _) _) (by norm_num)))

/-- Stop at a signing alias, adding its mass inside the reference square root. -/
theorem sign (nonce : Option Digest) (hs : 1 ≤ s)
    (b : SliceBound d Q (s - 1) mass ref tr) :
    SliceBound d Q s (fun key => if nonce = some key then tr else mass key) ref tr := by
  have step {x y z : ℝ≥0∞} (h : x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) + z ^ (2⁻¹ : ℝ)) :
      (tr + x) ^ (2⁻¹ : ℝ) ≤ (tr + y) ^ (2⁻¹ : ℝ) + z ^ (2⁻¹ : ℝ) := by
    have aux := rpow_inv_two_tsum_le_of_le_add (K := Bool)
      (t := fun i => if i then tr else x) (a := fun i => if i then tr else y)
      (b := fun i => if i then 0 else z) (by
        intro i
        cases i
        · exact h
        · exact le_self_add)
    simpa only [tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_add] using aux
  unfold SliceBound at *
  refine (ENNReal.rpow_le_rpow (stop_le nonce) (by norm_num)).trans ((step b).trans_eq ?_)
  have sub : ((s - 1 : ℕ) : ℝ≥0∞) + 1 = s := by exact_mod_cast Nat.sub_add_cancel hs
  rw [sub, add_mul (s : ℝ≥0∞) 1, one_mul, add_comm tr, add_assoc]

/-- A coherent direct batch pays once per lane and consumes one round. -/
theorem direct {k : ℕ} (hd : 1 ≤ d) (hk : k ≤ Q)
    {mid err : Digest → ℝ≥0∞} {t : ℝ≥0∞}
    (step : ∀ key, mass key ^ (2⁻¹ : ℝ) ≤ mid key ^ (2⁻¹ : ℝ) + err key ^ (2⁻¹ : ℝ))
    (cost : ∑' key, err key ≤ 4 * k * tr)
    (b : SliceBound (d - 1) (Q - k) s mid ref t) (ht : t ≤ tr) :
    SliceBound d Q s mass ref tr := by
  unfold SliceBound at *
  have tail := b.trans (add_le_add (ENNReal.rpow_le_rpow
    (add_le_add le_rfl (mul_le_mul_right ht _)) (by norm_num))
    (ENNReal.rpow_le_rpow (mul_le_mul_right (mul_le_mul_right ht _) _) (by norm_num)))
  refine (root_step hd (rpow_inv_two_tsum_le_of_le_add step) tail).trans ?_
  have sum : (k : ℝ≥0∞) + (Q - k : ℕ) = Q := by exact_mod_cast Nat.add_sub_of_le hk
  refine add_le_add le_rfl (ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by norm_num))
  refine (add_le_add cost le_rfl).trans_eq ?_
  rw [← add_mul, ← mul_add, sum]

end SliceBound
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
