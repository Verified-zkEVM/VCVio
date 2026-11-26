/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.SigningFrameDomain
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoVerifier
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment

/-!
# Conditional SHAKE-128s QROM benchmark

At the benchmark caps, the stock comparison yields a bound below `2⁻²⁶` when the
independent-memo winning mass is at most `(15 / 16) * 2⁻²⁸`.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

private theorem memo_root_budget_lt_at_benchmark {p : ℝ≥0∞} {q s : ℕ}
    (hp : p ≤ 15 / 16 / 2 ^ 28) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    (((p + (↑s + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64) +
      wireHiddenRootCharge q) ^ (2 : ℕ) + (1 / 2 ^ 128 + 1 / 2 ^ 165) < 1 / 2 ^ 26 := by
  have hd : ((q : ℝ≥0∞) * (q / 2 ^ 128)) ≤ (1 / 2 ^ 16 : ℝ≥0∞) ^ 2 := by
    calc
      _ ≤ ((2 ^ 48 : ℕ) : ℝ≥0∞) * (((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 128) := by
        gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have ht : (3929 : ℝ≥0∞) / 2 ^ 128 ≤ (63 / 2 ^ 64 : ℝ≥0∞) ^ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hs' : (s : ℝ≥0∞) ≤ ((2 ^ 64 : ℕ) : ℝ≥0∞) := by exact_mod_cast hs
  have hp' : p + (↑s + 1) / 2 ^ 128 ≤ (63 / 64 / 2 ^ 14 : ℝ≥0∞) ^ 2 := by
    calc
      _ ≤ 15 / 16 / 2 ^ 28 + (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 := by gcongr
      _ ≤ _ := by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hroot {a b : ℝ≥0∞} (h : a ≤ b ^ (2 : ℕ)) : a ^ (2⁻¹ : ℝ) ≤ b := by
    have hb := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hb
    norm_num at hb
    simpa only [one_div] using hb
  have hmemo : 2 * (q : ℝ≥0∞) / 2 ^ 64 ≤ (1 / 2 ^ 15 : ℝ≥0∞) := by
    calc
      _ ≤ 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  unfold wireHiddenRootCharge
  calc
    _ ≤ (63 / 64 / 2 ^ 14 + 1 / 2 ^ 15 + (2 * (1 / 2 ^ 16) + 63 / 2 ^ 64) : ℝ≥0∞) ^
          (2 : ℕ) + (1 / 2 ^ 128 + 1 / 2 ^ 165) := by
      exact add_le_add (pow_le_pow_left' (add_le_add (add_le_add (hroot hp') hmemo)
        (add_le_add (mul_le_mul le_rfl (hroot hd) bot_le bot_le) (hroot ht))) 2) le_rfl
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

/-- The stock comparison and its covered memo domain give the conditional benchmark bound. -/
theorem coveredAdvantage_lt_at_benchmark {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedIndependentMemoWireWinMass a (signingFrameDomain a) ≤
      15 / 16 / 2 ^ 28) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 26 := by
  refine (advantage_le_coveredPrefixSeparatedIndependentMemoWireWinMass a q s cap).trans_lt ?_
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using memo_root_budget_lt_at_benchmark hp hq hs

/-- A bound of 2⁻²⁹ + 2⁻³³ on full-verifier wins without an unopened match
suffices for the conditional benchmark. -/
theorem coveredAdvantage_lt_of_fullVerifierNoHit_bound {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64)
    (hp : meanPrefixSeparatedFullVerifierNoHitWinMass a (signingFrameDomain a) ≤
      1 / 2 ^ 29 + 1 / 2 ^ 33) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 26 := by
  apply coveredAdvantage_lt_at_benchmark a cap hq hs
  refine (meanPrefixSeparatedIndependentMemoWireWinMass_le_fullVerifierNoHit a
    (signingFrameDomain a)).trans ((add_le_add hp le_rfl).trans ?_)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay
