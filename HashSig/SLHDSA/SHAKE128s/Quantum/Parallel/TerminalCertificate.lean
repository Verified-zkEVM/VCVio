/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalMean
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireBench

/-!
# Fresh FORS coverage in the full canonical graph

Each estimate permits 2⁶⁴ adaptive signing requests. The rational
witnesses upper-bound the two square roots separately before squaring.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

private theorem certificate {d Q : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    {price limit : ℝ≥0∞} (h : meanMass p initial < price)
    (x y : ℕ) (finite : price ≠ ⊤)
    (hx : price.toReal ≤ ((x : ℝ) / 10 ^ 14) ^ 2)
    (hy : (d : ℝ) * (6000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 1 / 2 ^ 165) ≤
      ((y : ℝ) / 10 ^ 14) ^ 2)
    (sum : ((x : ℝ) / 10 ^ 14 + y / 10 ^ 14) ^ 2 < limit.toReal) :
    canonicalCoverage p initial < limit := by
  let a := (x : ℝ≥0∞) / 10 ^ 14
  let b := (y : ℝ≥0∞) / 10 ^ 14
  have ha : price ≤ a ^ 2 := by
    apply (ENNReal.toReal_le_toReal finite (by unfold a; finiteness)).mp
    simpa [a] using hx
  have hb : graphCharge d Q ≤ b ^ 2 := by
    unfold graphCharge b
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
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
  refine (canonicalCoverage_root_le p initial depth work).trans (add_le_add ?_ ?_)
  · rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact h.le.trans ha
  · rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact hb

/-- Canonical fresh FORS coverage is below `180787 / 10^14` for at most `2^64` direct evaluations,
`2^32` rounds and `2^64` signing attempts. -/
theorem canonicalCoverage_work64_depth32
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 32))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 180787 / 10 ^ 14 := by
  refine certificate p initial depth work
    (meanMass_adaptive_work64_depth32 p initial depth work sign)
    514272302 3737624730 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- Canonical fresh FORS coverage is below `462624 / 10^12` for at most `2^64` direct evaluations,
`2^40` rounds and `2^64` signing attempts. -/
theorem canonicalCoverage_work64_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 462624 / 10 ^ 12 := by
  refine certificate p initial depth work
    (meanMass_adaptive_work64_depth40 p initial depth work sign)
    8214432422 59801995674 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- Canonical fresh FORS coverage is below `118439 / 10^9` for at most `2^72` direct evaluations,
`2^40` rounds and `2^64` signing attempts. -/
theorem canonicalCoverage_work72_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 72))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 118439 / 10 ^ 9 := by
  refine certificate p initial depth work
    (meanMass_adaptive_work72_depth40 p initial depth work sign)
    131464063531 956831930775 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

/-- Canonical fresh FORS coverage is below `307799 / 10^7` for at most `2^80` direct evaluations,
`2^40` rounds and `2^64` signing attempts. -/
theorem canonicalCoverage_work80_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 307799 / 10 ^ 7 := by
  refine certificate p initial depth work
    (meanMass_adaptive_work80_depth40 p initial depth work sign)
    2234866886417 15309310892395 (by finiteness) (by norm_num) (by norm_num) (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
