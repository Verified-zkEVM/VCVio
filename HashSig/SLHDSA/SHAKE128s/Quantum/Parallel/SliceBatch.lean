/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalMean
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.FramedStock

/-!
# Framed randomizer queries in a coherent batch

A fixed signing tape determines the patched answers. Every lane names at
most one candidate key, even when the lanes share an entangled workspace.
The sum over keys charges four times the incoming trace per lane.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime AdditiveOracle.Parallel RandomizerGate ForsCoverage
noncomputable section

variable {B : ℕ} {D : Finset Bytes}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (key : Digest) (k : ℕ) (E : QReg)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B
local notation "Reg" => ((Fin k → Addr × DigestBits) × E)

/-- A direct batch with the signing tape on the secret framed slice. -/
@[expose] def sliceOp : Matrix (Reg × DB) (Reg × DB) ℂ :=
  routedKraus (baseAddress inside)
    (framedStockOverlay D (baseAddress inside) tape key setup []) k E

set_option synthInstance.maxSize 4096 in
/-- The coherent batch with the signing tape on the secret slice does not increase trace. -/
theorem sliceOp_tni : (MatrixMap.conj (sliceOp inside setup tape key k E)).IsTNI := by
  intro ρ hp
  refine (MatrixMap.re_trace_conj_le _ hp).trans (mul_le_of_le_one_left hp.trace_re_nonneg ?_)
  exact pow_le_one₀ (norm_nonneg _) (norm_routedKraus_le _ _ _ _)

private theorem agree (x : Addr) (miss : prfGuess x.bytes ≠ key) :
    fullOffsets setup x = framedStockOverlay D (baseAddress inside) tape key setup [] x := by
  have h : ¬ framedKeyInput key setup.publicSeed x.bytes := by
    rintro ⟨m, hm, _⟩
    exact miss (by rw [hm, prfGuess_randomizerInput])
  unfold fullOffsets framedStockOverlay
  simp only [baseAddress]
  cases setup.warm x.bytes <;> simp [h]

set_option synthInstance.maxSize 4096 in
private theorem diff_le {ρ : Matrix (Reg × DB) (Reg × DB) ℂ} (hp : ρ.PosSemidef) :
    (MatrixMap.conj (fullOp inside setup k E - sliceOp inside setup tape key k E) ρ).trace.re ≤
      4 * ∑ j, if ∃ i, prfGuess (j.1.1 i).1.bytes = key then (ρ j j).re else 0 := by
  let p := fun x : Addr => prfGuess x.bytes = key
  let P := rowProjector (fun j : Reg => ∃ i, p (j.1 i).1) ⊗ₖ (1 : Matrix DB DB ℂ)
  let U := fullOp inside setup k E
  let V := sliceOp inside setup tape key k E
  have off : U * (1 - P) = V * (1 - P) :=
    routedKraus_agree _ _ _ _ p _ (agree inside setup tape key)
  have support : U - V = (U - V) * P := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one] at off
    rw [Matrix.sub_mul]
    calc
      _ = (U - U * P) - (V - V * P) + (U * P - V * P) := by abel
      _ = _ := by rw [off, sub_self, zero_add]
  have norm : ‖U - V‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_routedKraus_le _ _ _ _) (norm_routedKraus_le _ _ _ _)).trans
      (by norm_num))
  have trace : (MatrixMap.conj P ρ).trace.re =
      ∑ j, if ∃ i, prfGuess (j.1.1 i).1.bytes = key then (ρ j j).re else 0 := by
    rw [MatrixMap.trace_conj_eq_trace_mul (isStarProjection_rowProjector_kronecker_one _)]
    unfold rowProjector
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum, mul_one, p]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  change (MatrixMap.conj (U - V) ρ).trace.re ≤ _
  conv_lhs => rw [support, MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [← trace]
  have h := hp.mul_mul_conjTranspose_same P
  exact (MatrixMap.re_trace_conj_le _ h).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (U - V)]) h.trace_re_nonneg)

/-- The reference input is common to every key. No independence among lanes is required. -/
theorem sum_sliceError_le {ρ : Matrix (Reg × DB) (Reg × DB) ℂ} (hp : ρ.PosSemidef) :
    (∑' key : Digest, ENNReal.ofReal (MatrixMap.conj
      (fullOp inside setup k E - sliceOp inside setup tape key k E) ρ).trace.re) ≤
        4 * k * ENNReal.ofReal ρ.trace.re := by
  have nn (j) : 0 ≤ (ρ j j).re := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := j))).1
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun key _ =>
    ((MatrixMap.isCP_conj _).posSemidef hp).trace_re_nonneg),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum fun key _ => diff_le inside setup tape key k E hp).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Matrix.trace, Complex.re_sum,
    Finset.mul_sum _ _ (k : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num : (0:ℝ) ≤ 4)
  let g := fun i : Fin k => prfGuess (j.1.1 i).1.bytes
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, diag_apply]
  have eq : (Finset.univ.filter fun key => ∃ i, g i = key) = Finset.univ.image g := by
    ext
    simp
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans (le_of_eq (congrArg
    Finset.card eq)) (Finset.card_image_le.trans (by simp)))) (nn j)

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
