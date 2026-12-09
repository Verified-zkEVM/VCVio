/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability

/-!
# Quantum gate budget for SHAKE-128s

The ideal-oracle comparison uses a lower gate charge for each reserved direct hash call.
A call is one use of the game's XOR oracle. A Grover phase step writes and then erases a
hash with two calls. The theorem takes the per-call charge as a model hypothesis.
The closed-form QROM bound supplies a half-success comparison for any gate budget
that implies the certified direct query cap.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s

/-- A direct query cap at which the closed-form QROM bound is below one half. -/
abbrev qromHalfSuccessQueryCap : ℕ := 3_173_500_000_000_000_000

private theorem root_le_of_le_sq {a b : ℝ≥0∞} (h : a ≤ b ^ (2 : ℕ)) :
    a ^ (2⁻¹ : ℝ) ≤ b := by
  have root := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at root

/-- The closed-form strong-forgery bound stays below one half at `qromHalfSuccessQueryCap` direct
queries and `2 ^ 64` classical signing attempts, for any finite direct-input window. -/
theorem slhDsa_qrom_sufCma_lt_half {B : ℕ} {E : QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hq : q ≤ qromHalfSuccessQueryCap) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage adv < (1 : ℝ≥0∞) / 2 := by
  let reserve : ℝ := 5 * (qromHalfSuccessQueryCap : ℝ) / 2 ^ 128
  let rate : ℝ := 2 * (20732504062 / 2 ^ 168) + 5 * (qromHalfSuccessQueryCap : ℝ) / 2 ^ 219
  let fors := (Real.sqrt reserve + ((qromHalfSuccessQueryCap : ℝ) * Real.sqrt 12 + 1) *
      Real.sqrt rate) ^ 2 + (2 / 2 ^ 60 + reserve)
  have reserveRoot : Real.sqrt reserve ≤ 216 / 10 ^ 12 :=
    Real.sqrt_le_iff.mpr (by norm_num [reserve, qromHalfSuccessQueryCap])
  have rateRoot : Real.sqrt rate ≤ 105275 / 10 ^ 25 :=
    Real.sqrt_le_iff.mpr (by norm_num [rate, qromHalfSuccessQueryCap])
  have twelveRoot : Real.sqrt 12 ≤ 346411 / 10 ^ 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have coverage : ENNReal.ofReal fors ≤ 13395 / 10 ^ 6 := by
    have estimate : fors ≤ 13395 / 10 ^ 6 := by
      calc
        _ ≤ (216 / 10 ^ 12 + ((qromHalfSuccessQueryCap : ℝ) * (346411 / 10 ^ 5) + 1) *
            (105275 / 10 ^ 25)) ^ 2 + (2 / 2 ^ 60 + reserve) := by
          dsimp [fors]
          gcongr
        _ ≤ _ := by norm_num [reserve, qromHalfSuccessQueryCap]
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal estimate
  have direct : 2 * (qromHalfSuccessQueryCap : ℝ≥0∞) / 2 ^ 64 ≤ 344072 / 10 ^ 6 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [qromHalfSuccessQueryCap]
  have verifier : ((3929 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 1 / 2 ^ 48 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have residual :
      (13395 / 10 ^ 6 + (1 / 2 ^ 48 + 344072 / 10 ^ 6) ^ (2 : ℕ) + 3929 / 2 ^ 128 +
        (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 36302 / 10 ^ 5 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num
  have bound := slhDsa_qrom_sufCma_le_closed adv (fun pk => (cap pk).mono hq hs) le_rfl
  dsimp only at bound
  refine bound.trans_lt ?_
  calc
    _ ≤ (36302 / 10 ^ 5 + 344072 / 10 ^ 6 : ℝ≥0∞) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
      refine add_le_add (pow_le_pow_left' (add_le_add ?_ direct) 2) le_rfl
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans residual
      exact add_le_add (add_le_add (add_le_add coverage
        (pow_le_pow_left' (add_le_add verifier direct) 2)) le_rfl) le_rfl
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

/-- A lower gate charge per reserved direct hash call gives a half-success bound
when the gate budget buys at most `qromHalfSuccessQueryCap` calls. The hypothesis
`charged` supplies the cost model, with `g` a charge per call to the XOR oracle. The
signing cap is `2 ^ 64` and the direct-input window is finite. -/
theorem slhDsa_qrom_sufCma_lt_half_of_gate_budget {B : ℕ} {E : QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hs : s ≤ 2 ^ 64)
    (charged : g * q ≤ G) (gates : G < g * (qromHalfSuccessQueryCap + 1)) :
    QuantumGame.advantage adv < (1 : ℝ≥0∞) / 2 := by
  have queryCap : q < qromHalfSuccessQueryCap + 1 := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left g h)) (charged.trans_lt gates)
  exact slhDsa_qrom_sufCma_lt_half adv cap (Nat.lt_succ_iff.mp queryCap) hs

end SLHDSA.SHAKE128s
