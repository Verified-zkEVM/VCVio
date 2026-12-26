/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Correctness.CoefficientModel

/-!
# Decryption-failure certificate: parameter-independent part

This file holds the counting definitions shared by the three parameter-set certificates
(`FailureCertificate/MLKEM512.lean`, `MLKEM768.lean`, `MLKEM1024.lean`), together with the
exact-arithmetic lemma that turns a natural-number inequality into a bound by
`2 · fips203FailureBound E`.

The counts are for one coefficient of the K-PKE decryption noise. The model takes this coefficient
as a sum of `2·k·n + 1` independent terms (see `CoefficientModel`), and `packedNoise` computes the
packed distribution of the sum as one natural number. `failBitMass w b P` applies `rangeMass` to the
residues for which the one-bit decoder returns the wrong bit when the message bit is `b`.
`failMass w P` adds the results for the two bit values.

`noiseTotal` is the total mass of the noise. The certificate for a parameter set states
`(256 · failMass w P) ^ 5 · 2 ^ E ≤ (2 · noiseTotal) ^ 5`. Each parameter-set module checks it
by kernel evaluation, together with the no-carry condition `noiseTotal < 2 ^ w - 1` and the
consistency checks `P % (2 ^ w - 1) = noiseTotal` and `failMass w P ≤ noiseTotal`. The lemma
`div_le_two_mul_fips203FailureBound` turns the certificate into
`256 · failMass / noiseTotal ≤ 2 · fips203FailureBound E`, where `fips203FailureBound E = 2^(-E/5)`.
By the argument in `CoefficientModel`, the no-carry condition makes the digits of `P` the counts of
the model's noise distribution and the extraction of the failing mass exact. That argument is not
formalized in Lean.

`fips203FailureBound E` is a numerical threshold. FIPS 203, Table 1, lists these values as
decapsulation failure rates of ML-KEM. The certificates do not prove a decapsulation failure rate.
-/

public section

open scoped ENNReal

namespace MLKEM
namespace Correctness
namespace FailureCertificate

open MLKEM.Concrete MLKEM.Correctness.CoefficientModel

/-! ## Failure exponent -/

/-- The number `2^(-E/5)` as an extended nonnegative real. At `E = 694`, `824` and `874` it is the
numerical value in FIPS 203, Table 1, for ML-KEM-512, ML-KEM-768 and ML-KEM-1024. -/
@[expose] noncomputable def fips203FailureBound (E : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(E : ℝ) / 5)

/-- Certificate inequality to failure bound: if `(n · F)^5 · 2^E ≤ (2 · D)^5` in `ℕ`, then
`n · F / D ≤ 2 · 2^(-E/5)` in `ℝ≥0∞`. -/
theorem div_le_two_mul_fips203FailureBound {n F D E : ℕ}
    (h : (n * F) ^ 5 * 2 ^ E ≤ (2 * D) ^ 5) :
    (n : ℝ≥0∞) * F / D ≤ 2 * fips203FailureBound E := by
  have e1 : (fips203FailureBound E) ^ 5 = (2 : ℝ≥0∞) ^ (-(E : ℝ)) := by
    unfold fips203FailureBound
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have e2 : (2 : ℝ≥0∞) ^ (E : ℕ) = (2 : ℝ≥0∞) ^ (E : ℝ) := (ENNReal.rpow_natCast _ _).symm
  have h5 : (fips203FailureBound E) ^ 5 * (2 : ℝ≥0∞) ^ E = 1 := by
    rw [e1, e2, ENNReal.rpow_neg, ENNReal.inv_mul_cancel]
    · exact (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top
  have hcast : ((n : ℝ≥0∞) * F) ^ 5 * (2 : ℝ≥0∞) ^ E ≤ (2 * (D : ℝ≥0∞)) ^ 5 := by
    exact_mod_cast h
  have hsq : ((n : ℝ≥0∞) * F) ^ 5 ≤ (2 * fips203FailureBound E * D) ^ 5 := by
    calc ((n : ℝ≥0∞) * F) ^ 5
        = ((n : ℝ≥0∞) * F) ^ 5 * ((fips203FailureBound E) ^ 5 * (2 : ℝ≥0∞) ^ E) := by
          rw [h5, mul_one]
      _ = (((n : ℝ≥0∞) * F) ^ 5 * (2 : ℝ≥0∞) ^ E) * (fips203FailureBound E) ^ 5 := by ring
      _ ≤ (2 * (D : ℝ≥0∞)) ^ 5 * (fips203FailureBound E) ^ 5 := by gcongr
      _ = (2 * fips203FailureBound E * D) ^ 5 := by ring
  have hle : (n : ℝ≥0∞) * F ≤ 2 * fips203FailureBound E * D := by
    have key : ((n : ℝ≥0∞) * F) ^ ((5 : ℕ) : ℝ) ≤
        (2 * fips203FailureBound E * D) ^ ((5 : ℕ) : ℝ) := by
      rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
      exact hsq
    exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 key
  exact ENNReal.div_le_of_le_mul hle

/-! ## Counting -/

/-- Residues `r` of one coefficient of the decryption noise for which the one-bit decoder returns
the wrong bit when the message bit is `b`. The decoder is `compress 1 (decompress 1 b + r)` from
`Concrete/Encoding.lean`, written in `ℕ` modulo `modulus` with the same formulas at `d = 1`: the
`ZMod` operations there do not reduce under `decide` across the module boundary. -/
@[expose] def decodeFails (b r : ℕ) : Bool :=
  ((((b * modulus + 1) / 2 + r) % modulus * 2 + modulus / 2) / modulus % 2) != b

/-- Start of the failing residue interval for message bit `b`. -/
@[expose] def failStart (b : ℕ) : ℕ := if b = 0 then 833 else 832

/-- Length of the failing residue interval for message bit `b`: the failing residues are
`[failStart b, failStart b + failLen b)`, as `failInterval_bit0` and `failInterval_bit1` check. -/
@[expose] def failLen (b : ℕ) : ℕ := if b = 0 then 1664 else 1665

/-- Failing mass for message bit `b` in a packed distribution `P` with digit width `w`, computed by
`rangeMass`: the digit sum of the failing interval modulo `2^w − 1`. -/
@[expose] def failBitMass (w b P : ℕ) : ℕ := rangeMass w (failStart b) (failLen b) P

/-- Sum of the failing masses `failBitMass` for the two message bit values. -/
@[expose] def failMass (w P : ℕ) : ℕ := failBitMass w 0 P + failBitMass w 1 P

/-- The failing residues for message bit `0` are exactly `[833, 2497)`, for every `r < q`. -/
theorem failInterval_bit0 :
    (List.range modulus).all (fun r =>
      decodeFails 0 r == decide (failStart 0 ≤ r ∧ r < failStart 0 + failLen 0)) = true := by
  decide +kernel

/-- The failing residues for message bit `1` are exactly `[832, 2497)`, for every `r < q`. -/
theorem failInterval_bit1 :
    (List.range modulus).all (fun r =>
      decodeFails 1 r == decide (failStart 1 ≤ r ∧ r < failStart 1 + failLen 1)) = true := by
  decide +kernel

/-- Total mass of the coefficient-noise distribution: `D = (mass CBD_η1²)^{kn} ·
(mass CBD_η1 · mass(CBD_η2 ⊛ E_du))^{kn} · mass(CBD_η2) · mass(E_dv)` with `n = 256`. Each
factor is a product of term masses, so `D` is the mass of the full convolution. -/
@[expose] def noiseTotal (k η1 η2 du dv : ℕ) : ℕ :=
  let F1 := (cbdDist modulus η1).mass ^ 2
  let F2 := (cbdDist modulus η1).mass * ((cbdDist modulus η2).mass * (errorDist du).mass)
  let F3 := (cbdDist modulus η2).mass * (errorDist dv).mass
  F1 ^ (k * ringDegree) * F2 ^ (k * ringDegree) * F3

/-- The packed distribution of one coefficient of the decryption noise, with digit width `w`:
`(F1^{kn} ⊛ F2^{kn}) ⊛ F3`, where `F1 = CBD_η1 · CBD_η1`, `F2 = CBD_η1 · (−(CBD_η2 + E_du))` and
`F3 = CBD_η2 + E_dv`, all convolutions being cyclic on `Z_q`. -/
@[expose] def packedNoise (w k η1 η2 du dv : ℕ) : ℕ :=
  let q := modulus
  let kn := k * ringDegree
  let F1 := packSparse w (mulDist q (cbdDist q η1) (cbdDist q η1))
  let F2 := packSparse w (mulDist q (cbdDist q η1)
    (negDist q (addDist q (cbdDist q η2) (errorDist du))))
  let F3 := cycMul w q (packSparse w (cbdDist q η2)) (packSparse w (errorDist dv))
  cycMul w q (cycMul w q (cycPow w q F1 kn) (cycPow w q F2 kn)) F3

end FailureCertificate
end Correctness
end MLKEM
