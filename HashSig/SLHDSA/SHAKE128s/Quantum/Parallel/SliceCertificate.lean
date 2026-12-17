/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceMean
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalCertificate

/-!
# Coverage and alias certificates with the framed randomizer slice

Each estimate permits 2⁶⁴ adaptive signing requests. The rational
witnesses upper-bound the two square roots separately before squaring.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)
    (outside : Bytes → HashOutput)

private theorem certificate {d Q : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64))
    {price limit : ℝ≥0∞} (h : canonicalCoverage p initial < price)
    (x y : ℕ) (finite : price ≠ ⊤)
    (hx : (2 ^ 128 : ℝ)⁻¹ * (2 ^ 64 + 1 + 1) + price.toReal ≤ ((x : ℝ) / 10 ^ 14) ^ 2)
    (hy : (2 ^ 128 : ℝ)⁻¹ * (d * (4 * (Q : ℝ))) ≤
      ((y : ℝ) / 10 ^ 14) ^ 2)
    (sum : ((x : ℝ) / 10 ^ 14 + y / 10 ^ 14) ^ 2 < limit.toReal) :
    sliceCoverage p initial outside < limit := by
  let a := (x : ℝ≥0∞) / 10 ^ 14
  let b := (y : ℝ≥0∞) / 10 ^ 14
  have ha : (2 ^ 128 : ℝ≥0∞)⁻¹ * ((2 ^ 64 + 1 : ℕ) + 1 : ℝ≥0∞) + price ≤ a ^ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by unfold a; finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) finite, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    unfold a
    norm_num at hx ⊢
    exact hx
  have hb : (2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q)) ≤ b ^ 2 := by
    unfold b
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa using hy
  have hab : (a + b) ^ 2 < limit := by
    unfold a b
    have hl : limit ≠ ⊤ := by
      intro eq
      rw [eq, ENNReal.toReal_top] at sum
      exact (sq_nonneg _).not_gt sum
    apply (ENNReal.toReal_lt_toReal (by finiteness) hl).mp
    rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simpa using sum
  refine lt_of_le_of_lt ?_ hab
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  refine (sliceCoverage_root_le p initial outside depth work sign).trans (add_le_add ?_ ?_)
  · rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact (add_le_add le_rfl h.le).trans ha
  · rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact hb

/-- The probability of coverage or an alias stop in the framed experiment is below `53344 / 10^13`
for at most `2^64` direct evaluations, `2^32` rounds and `2^64` signing attempts. -/
theorem sliceCoverage_work64_depth32
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 32))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 53344 / 10 ^ 13 := by
  refine certificate p initial outside depth work sign
    (canonicalCoverage_work64_depth32 p initial depth work sign)
    4251905456 3051757813 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- The probability of coverage or an alias stop in the framed experiment is below `136527 /
10^11` for at most `2^64` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem sliceCoverage_work64_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 136527 / 10 ^ 11 := by
  refine certificate p initial outside depth work sign
    (canonicalCoverage_work64_depth40 p initial depth work sign)
    68016468595 48828125001 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- The probability of coverage or an alias stop in the framed experiment is below `34953 / 10^8`
for at most `2^72` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem sliceCoverage_work72_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 72))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 34953 / 10 ^ 8 := by
  refine certificate p initial outside depth work sign
    (canonicalCoverage_work72_depth40 p initial depth work sign)
    1088296834508 781250000001 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- The probability of coverage or an alias stop in the framed experiment is below `90266 / 10^6`
for at most `2^80` direct evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem sliceCoverage_work80_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 90266 / 10 ^ 6 := by
  refine certificate p initial outside depth work sign
    (canonicalCoverage_work80_depth40 p initial depth work sign)
    17544201321235 12500000000001 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
