/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsAdaptive
import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Sides
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Finite adaptive coverage certificates for the public parallel experiment

The price uses the fourteenth moment bound for the ideal mean and the
Touchard bound for the standard deviation. It includes guard crossings and
exceptional public prefixes at the full signing horizon.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open AdaptiveFors ForsCoverage

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Rational majorant with proof clock m and direct depth q. -/
@[expose] noncomputable def adaptivePrice (κ : ℝ) (m q Q : ℕ) : ℝ≥0∞ :=
  let n := ((m + q : ℕ) : ℝ≥0∞) + 1
  let r := (1 + (1 + κ) ^ 2 / κ) / 2 ^ 128
  n * ENNReal.ofReal (r * 65 + 1 / 2 ^ 91) +
    (Q * (n * (ENNReal.ofReal (6 * (1 + κ)) * ENNReal.ofReal (20732504062 / 2 ^ 168) +
      ENNReal.ofReal r / ((m : ℝ≥0∞) + 1))) + n * ENNReal.ofReal (6 * (1 + κ)) *
        ENNReal.ofReal (Q * (2 * (1 / 2 ^ 157) + 5 * (1 / 2 ^ 91) * Q / 2 ^ 128))) +
    (2 / 2 ^ 60 + 5 * Q / 2 ^ 128) + 1 / 2 ^ 165

/-- A closed estimate for any signing horizon through 2⁶⁴. -/
theorem meanMass_le_adaptivePrice {q Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds q)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + q ≤ 5183219916972321704) :
    meanMass p initial ≤ adaptivePrice κ m q Q := by
  refine (meanMass_le_adaptive p initial depth work sign cap hκ m).trans ?_
  have hh : (harmonic (m + q) : ℝ) ≤ 65 :=
    (Rat.cast_le.mpr (harmonic_mono hm)).trans Serial.harmonic_queryCap_le
  have hμ := Serial.liveMean_empty_le cap
  unfold Serial.forsMoment at hμ
  have hv := sqrt_ledgerVariance_le_touchard cap
  have hk := hκ.1
  have hr : kappaGuardRate κ = (1 + (1 + κ) ^ 2 / κ) / 2 ^ 128 := by
    rw [kappaGuardRate_eq, kappaReserve_eq,
      show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
    norm_num
  unfold adaptivePrice adaptiveEnvelope meanPrice excessRate
  rw [hr, liveScale_eq, kappaReserve_one]
  dsimp only
  gcongr

/-- Mean projected fresh FORS coverage is below `173478 / 10^23` for at most `2^40` direct
evaluations, `2^16` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work40_depth16
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 16))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 173478 / 10 ^ 23 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 4) (by constructor <;> norm_num) (2 ^ 11) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

/-- Mean projected fresh FORS coverage is below `264476 / 10^16` for at most `2^64` direct
evaluations, `2^32` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work64_depth32
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 32))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 264476 / 10 ^ 16 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 10) (by constructor <;> norm_num) (2 ^ 23) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

/-- Mean projected fresh FORS coverage is below `172828 / 10^11` for at most `2^72` direct
evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work72_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 72))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 172828 / 10 ^ 11 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 12) (by constructor <;> norm_num) (2 ^ 28) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

/-- Mean projected fresh FORS coverage is below `499463 / 10^9` for at most `2^80` direct
evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work80_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 499463 / 10 ^ 9 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 13) (by constructor <;> norm_num) (2 ^ 28) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

/-- Mean projected fresh FORS coverage is below `127797 / 10^6` for at most `2^80` direct
evaluations, `2^48` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work80_depth48
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 48))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 127797 / 10 ^ 6 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 15) (by constructor <;> norm_num) (2 ^ 33) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
