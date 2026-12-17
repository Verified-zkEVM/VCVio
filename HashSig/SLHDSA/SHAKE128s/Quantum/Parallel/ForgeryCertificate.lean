/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForgeryBound
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireBench

/-!
# Concrete parallel strong forgery bounds for SHAKE-128s

Each certificate allows 2^64 signing attempts. Integer witnesses bound
the four square roots from above at a common scale of 10^21.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open ForsCoverage RandomizerGate

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

private theorem certify {d Q : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64))
    {price limit : ℝ≥0∞} (cov : meanMass p initial < price)
    (a b x y : ℕ) (finite : price ≠ ⊤) (hl : limit ≠ ⊤)
    (ha : price.toReal + (2 * (2000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 3824 / 2 ^ 128) +
        (3824 / 2 ^ 128 + 1 / 2 ^ 165)) ≤ ((a : ℝ) / 10 ^ 21) ^ 2)
    (hb : (d : ℝ) * (6000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 1 / 2 ^ 165) ≤
      ((b : ℝ) / 10 ^ 21) ^ 2)
    (hx : (2 ^ 128 : ℝ)⁻¹ * (2 ^ 64 + 1 + 1) + ((a : ℝ) / 10 ^ 21 + b / 10 ^ 21) ^ 2 ≤
      ((x : ℝ) / 10 ^ 21) ^ 2)
    (hy : (2 ^ 128 : ℝ)⁻¹ * (d * (4 * (Q : ℝ))) ≤ ((y : ℝ) / 10 ^ 21) ^ 2)
    (sum : ((x : ℝ) / 10 ^ 21 + y / 10 ^ 21) ^ 2 + 1 / 2 ^ 165 < limit.toReal) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < limit := by
  let w (n : ℕ) : ℝ≥0∞ := n / 10 ^ 21
  have ca : (price + verifierAllowance Q) ^ (2⁻¹ : ℝ) ≤ w a := by
    rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    unfold w verifierAllowance
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add finite (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simpa using ha
  have cb : graphCharge d Q ^ (2⁻¹ : ℝ) ≤ w b := by
    rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    unfold graphCharge w
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simpa using hb
  have cx : ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((2 ^ 64 + 1 : ℕ) + 1 : ℝ≥0∞) +
      (w a + w b) ^ 2) ^ (2⁻¹ : ℝ) ≤ w x := by
    rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    unfold w
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num at hx ⊢
    exact hx
  have cy : ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) ≤ w y := by
    rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    unfold w
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa using hy
  have last : (w x + w y) ^ 2 + 1 / 2 ^ 165 < limit := by
    unfold w
    apply (ENNReal.toReal_lt_toReal (by finiteness) hl).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simpa using sum
  refine (publicForgery_le_of_coverage p initial depth work sign cov.le).trans_lt
    (lt_of_le_of_lt ?_ last)
  exact add_le_add (pow_le_pow_left₀ zero_le (add_le_add
    ((ENNReal.rpow_le_rpow (add_le_add le_rfl
      (pow_le_pow_left₀ zero_le (add_le_add ca cb) 2)) (by norm_num)).trans cx) cy) 2) le_rfl

/-- The single-key strong-forgery probability in the ideal-hash FIPS byte game is below `1964903 /
10^24` for at most `2^40` direct evaluations, `2^16` rounds and `2^64` signing attempts. -/
theorem publicForgery_work40_depth16
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 16))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 1964903 / 10 ^ 24 := by
  refine certify p initial depth work sign
    (meanMass_adaptive_work40_depth16 p initial depth work sign)
    1317110481087 35644767090 1372645937631 29103830457
    (by finiteness) (by finiteness) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The single-key strong-forgery probability in the ideal-hash FIPS byte game is below `5334338 /
10^15` for at most `2^64` direct evaluations, `2^32` rounds and `2^64` signing attempts. -/
theorem publicForgery_work64_depth32
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 32))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 5334338 / 10 ^ 15 := by
  refine certify p initial depth work sign
    (meanMass_adaptive_work64_depth32 p initial depth work sign)
    5142723045747337 37376247295885897 42518970342270716 30517578125000001
    (by finiteness) (by finiteness) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The single-key strong-forgery probability in the ideal-hash FIPS byte game is below `1365265 /
10^12` for at most `2^64` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem publicForgery_work64_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 1365265 / 10 ^ 12 := by
  refine certify p initial depth work sign
    (meanMass_adaptive_work64_depth40 p initial depth work sign)
    82144324212481417 598019956734174341 680164280946695609 488281250000000001
    (by finiteness) (by finiteness) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The single-key strong-forgery probability in the ideal-hash FIPS byte game is below `3495203 /
10^10` for at most `2^72` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem publicForgery_work72_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 72))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 3495203 / 10 ^ 10 := by
  refine certify p initial depth work sign
    (meanMass_adaptive_work72_depth40 p initial depth work sign)
    1314640635338519709 9568319307746789447 10882959943085311647 7812500000000000001
    (by finiteness) (by finiteness) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The single-key strong-forgery probability in the ideal-hash FIPS byte game is below `9026527 /
10^8` for at most `2^80` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem publicForgery_work80_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 9026527 / 10 ^ 8 := by
  refine certify p initial depth work sign
    (meanMass_adaptive_work80_depth40 p initial depth work sign)
    22348668864639707870 153093108923948631151 175441777788588339176 125000000000000000001
    (by finiteness) (by finiteness) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
