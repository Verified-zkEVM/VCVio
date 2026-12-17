/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetWitness
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierLeaf
import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedTerminal
import VCVio.Quantum.Oracle.Compressed.ReadoutDiagonal

/-!
# Structural hits at a projected terminal state

The first-read estimate controls the good subspace. The complementary
weight is part of the same potential used for adaptive projection loss.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime ForsCoverage

variable {A : QReg} {D : Finset Bytes}
local notation "DB" => Database D DigestBits

private theorem double_sum (a b : ℝ≥0∞) :
    (a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ)) ^ 2 ≤ 2 * (b + a) := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
    ENNReal.toReal_add hb ha, ENNReal.toReal_ofNat]
  simp only [inv_eq_one_div, ← Real.sqrt_eq_rpow]
  nlinarith [sq_nonneg (√a.toReal - √b.toReal), Real.sq_sqrt a.toReal_nonneg,
    Real.sq_sqrt b.toReal_nonneg]

/-- A structural terminal test costs the remaining potential and a verifier trace term. -/
theorem projectedTarget_le (cover : canonicalDomain ⊆ D) (setup : Setup)
    (y : Game.Forgery) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) :
    projectedTarget setup D A y c h log ρ.matrix ≤
      2 * (potential (projectedPotential D setup h) ρ.matrix +
        3824 / 2 ^ 128 * ENNReal.ofReal ρ.matrix.trace.re) := by
  classical
  let T := projectedTargets D setup h
  let read := firstWireRead D setup y
  let M := (1 : Matrix A A ℂ) ⊗ₖ readoutKraus (TargetRead T read)
  have dom : projectedTarget setup D A y c h log ρ.matrix ≤
      ENNReal.ofReal (MatrixMap.conj M ρ.matrix).trace.re := by
    unfold projectedTarget rowTest M
    apply ENNReal.ofReal_le_ofReal
    rw [re_trace_conj_readoutKraus_eq_sum, re_trace_conj_readoutKraus_eq_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    split
    · rename_i hit
      have r := available_target_read D setup y cover f h (of_decide_eq_true hit.2).2
      rw [ite_eq_left r]
    exact ite_nonneg (readoutDiag_nonneg ρ.posSemidef f) le_rfl
  refine dom.trans (le_trans ?_ (double_sum _ _))
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  have b := rpow_inv_two_trace_conj_readoutKraus_targetRead_le T (by positivity)
    (card_projectedTargets_le D setup h) read (firstWireRead_eq_some_of_agree D setup y)
    ρ.posSemidef
  refine b.trans (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  · rw [ENNReal.ofReal_mul (by positivity), Fintype.card_fin, Bridge.verifierCap_eq]
    rw [Nat.cast_ofNat, inv_pow, ← div_eq_mul_inv,
      ENNReal.ofReal_div_of_pos (by positivity : 0 < (2 : ℝ) ^ 128),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  · rw [potential_projectedPotential D setup h ρ.posSemidef]
    refine le_trans (le_of_eq ?_) le_self_add
    rw [potential, MatrixMap.amplifyLeft_conj]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
