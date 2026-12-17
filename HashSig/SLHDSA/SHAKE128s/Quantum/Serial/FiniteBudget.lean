/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Rational bounds for serial SHAKE-128s queries

At κ = 2⁻¹⁰ the two terms under the square roots admit rational upper bounds
at every direct budget up to 2⁶⁴. The ledger contribution uses the twenty-eighth
Touchard moment. The verifier contributes its own small amplitude in the cross
term with the final potential.
-/

public section

open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial
open AdaptiveFors

private theorem potential_le (q : ℕ) : potentialTerm q ≤ 4 * q / 2 ^ 128 := by
  have h := sqrt_two_le
  unfold potentialTerm transitionConstant releaseConstant
  rw [sqrt_density_eq, mul_div_right_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (14143 / 10000 + 2 * (2 : ℝ)⁻¹ ^ 64) ^ 2 * (2 : ℝ)⁻¹ ^ 128 /
        (1 - (2 : ℝ)⁻¹ ^ 128) + (2 : ℝ)⁻¹ ^ 128 / (1 - (2 : ℝ)⁻¹ ^ 128) := by gcongr
    _ ≤ _ := by norm_num

private theorem harmonic_le {q : ℕ} (hq : q ≤ 2 ^ 64) : (harmonic q : ℝ) ≤ 65 := by
  by_cases h : q = 0
  · simp [h]
  have := Nat.pos_of_ne_zero h
  refine (harmonic_le_one_add_log _).trans ?_
  have hlog : Real.log (q : ℝ) ≤ 64 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
      _ ≤ Real.exp 1 ^ 64 := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp 64 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

/-- Rational upper bound on the additive term at full signing lifetime. -/
@[expose] noncomputable def additiveBudget (q : ℕ) : ℝ :=
  let κ := (2 : ℝ)⁻¹ ^ 10
  let r := (2 : ℝ) * (1 / 2 ^ 157) + 5 * (1 / 2 ^ 91) * q / 2 ^ 128
  let guard := (1 + (1 + κ) ^ 2 / κ) / 2 ^ 128
  ((2 : ℝ) * 3824 + (2 ^ 64 + 1) + 8 * q + 63 ^ 2) / 2 ^ 128 +
    (((q : ℝ) + 1) * (6 * (1 + κ) * q * r + guard * 65 + 1 / 2 ^ 91) +
      (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128))

/-- At κ = 2⁻¹⁰ and q, s ≤ 2^64, `additiveBudget q` bounds the serial additive term. -/
theorem additiveTerm_le_budget {q s : ℕ} (hq : q ≤ 2 ^ 64) (hs : s ≤ 2 ^ 64) :
    additiveTerm ((2 : ℝ)⁻¹ ^ 10) q s ≤ additiveBudget q := by
  unfold additiveTerm additiveBudget
  apply add_le_add
  · have h := potential_le q
    have ht : (s : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hs
    rw [referenceTerm, Bridge.verifierCap_eq, Nat.cast_ofNat]
    have cross : 2 * (63 / 2 ^ 64) * √(potentialTerm q) ≤
        (63 / 2 ^ 64) ^ 2 + potentialTerm q := by
      linarith [sq_nonneg ((63 : ℝ) / 2 ^ 64 - √(potentialTerm q)),
        Real.sq_sqrt (potentialTerm_nonneg q)]
    linarith
  · have hcard : (Fintype.card Digest : ℝ) = 2 ^ 128 := by
      rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
      norm_num
    have hvar := sqrt_ledgerVariance_le_touchard hs
    have hH := harmonic_le hq
    unfold forsTerm deviationRate
    rw [kappaGuardRate_eq, hcard, liveScale_eq, kappaReserve_one, kappaReserve_eq]
    gcongr

/-- Rational upper bound on the direct charge at κ = 2⁻¹⁰. -/
@[expose] noncomputable def chargeBudget (q : ℕ) : ℝ :=
  ((6 + (2 : ℝ)⁻¹ ^ 60) * q + 6 * (1 + (2 : ℝ)⁻¹ ^ 10) *
    (20732504062 / 2 ^ 168) * 2 ^ 128 * ((q : ℝ) + 1)) * q / 2 ^ 128 *
    (1 + 4 / (2 ^ 8 * 6))

/-- At κ = 2⁻¹⁰, `chargeBudget q` bounds the serial charge term for every direct call cap q. -/
theorem chargeTerm_le_budget (q : ℕ) :
    chargeTerm ((2 : ℝ)⁻¹ ^ 10) q ≤ chargeBudget q := by
  have hle := averagedChargeCoefficient_le
  have hge := six_le_averagedChargeCoefficient
  unfold chargeTerm chargeBudget forsMoment
  gcongr

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
