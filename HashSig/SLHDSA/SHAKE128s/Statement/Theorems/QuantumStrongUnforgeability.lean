/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsSecurity

/-!
# Quantum strong unforgeability of SLH-DSA-SHAKE-128s

The deterministic pure-mode FIPS 205 byte game samples independent uniform key
seeds and uses one shared random oracle with 30-byte answers. The adversary has
coherent hash access and classical signing access. Each request carries its own
context. Strong freshness compares the full request and exact signature bytes.

The direct-query cap counts the adversary's classical and coherent hash calls.
Signing requests have a separate cap. The bound charges up to 3929 calls by the
final verifier and holds uniformly over the adversary's finite query window.

`slhDsa_qrom_sufCma_27` gives the concrete benchmark.
`slhDsa_qrom_sufCma_le` gives the full bound with the signing-dependent FORS mean.
`slhDsa_qrom_sufCma_le_closed` bounds that mean by its uniform moment estimate
and gives a formula in the query caps alone.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

private theorem root_le_of_le_sq {a b : ℝ≥0∞} (h : a ≤ b ^ (2 : ℕ)) :
    a ^ (2⁻¹ : ℝ) ≤ b := by
  have root := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at root

/-- At most `2⁴⁸` direct hash queries and `2⁶⁴` classical signing requests give
stock SHAKE-128s strong-forgery advantage below `2⁻²⁷` in every finite window. -/
theorem advantage_lt_at_loadGuard_benchmark {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  have coverage : ENNReal.ofReal (loadGuardEnvelope q s) ≤ 1 / 2 ^ 33 := by
    have cast : ENNReal.ofReal (1 / (2 : ℝ) ^ 33) = 1 / 2 ^ 33 := by
      rw [ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← cast]
    exact ENNReal.ofReal_le_ofReal (loadGuardEnvelope_lt_at_benchmark hq hs).le
  have direct : 2 * (q : ℝ≥0∞) / 2 ^ 64 ≤ 1 / 2 ^ 15 := by
    calc
      _ ≤ 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have verifier : ((3929 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 63 / 2 ^ 64 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have aliases : ((s : ℝ≥0∞) + 1) / 2 ^ 128 ≤ (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 := by
    gcongr
  have residual :
      (1 / 2 ^ 33 + (63 / 2 ^ 64 + 1 / 2 ^ 15) ^ (2 : ℕ) + 3929 / 2 ^ 128 +
        (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 3 / 2 / 2 ^ 15 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num
  refine (advantage_le_loadGuardEnvelope a cap hs).trans_lt ?_
  calc
    _ ≤ ((3 / 2 / 2 ^ 15 + 1 / 2 ^ 15 : ℝ≥0∞) ^ (2 : ℕ)) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
      refine add_le_add (pow_le_pow_left' (add_le_add ?_ direct) 2) le_rfl
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans residual
      exact add_le_add (add_le_add (add_le_add coverage
        (pow_le_pow_left' (add_le_add verifier direct) 2)) le_rfl) aliases
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay

namespace SLHDSA.SHAKE128s

/-- Parameterized strong-forgery bound for deterministic pure-mode SHAKE-128s
in the QROM. The direct cap is arbitrary and the signing cap is at most `2⁶⁴`.
The explicit bound includes the stopped FORS estimate, structural search,
and the joint oracle comparison. -/
alias slhDsa_qrom_sufCma_le := CanonicalOverlay.advantage_le_loadGuardEnvelope

/-- Closed-form strong-forgery bound for deterministic pure-mode SHAKE-128s
in the QROM. The FORS mean is bounded by `20732504062 / 2 ^ 168` over the
entire signing range. The resulting formula uses only the two query caps.
The fixed load-guard charge keeps this upper bound at or above `2⁻⁵⁹`
even at small budgets. -/
theorem slhDsa_qrom_sufCma_le_closed {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
      Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve)
    let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
    let verify := (3929 : ℝ≥0∞) / 2 ^ 128
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
          verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  dsimp only
  refine (slhDsa_qrom_sufCma_le a cap hs).trans ?_
  have fors := CanonicalOverlay.loadGuardEnvelope_le_moment q hs
  gcongr

/-- The stock SHAKE-128s strong-forgery advantage in the QROM is below `2⁻²⁷`
under syntactic caps of `2⁴⁸` direct hash calls and `2⁶⁴` classical signing
requests, for every finite direct-query window. See `slhDsa_qrom_sufCma_le`
for the bound at other budgets. -/
alias slhDsa_qrom_sufCma_27 := CanonicalOverlay.advantage_lt_at_loadGuard_benchmark

end SLHDSA.SHAKE128s
