/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsFull
import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Unstopped public-program certificate at independent work and depth caps

This estimate includes the load guard and applies to the fresh FORS coverage
test in the projected deferred experiment.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open AdaptiveFors ForsCoverage

/-- For a separated setup the projected coverage mass is below `1.7479619 × 10⁻¹⁰` at `2^40`
direct evaluations, `2^16` rounds and `2^64` signing attempts. -/
theorem fullMass_work40_depth16 {B : ℕ} {A : QReg} (setup : Setup) (p : Program B A)
    (initial : SubState A)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (depth : p.IsQueryChargeBound rounds (2 ^ 16))
    (work : p.IsQueryChargeBound points (2 ^ 40))
    (sign : p.IsQueryChargeBound requests (2 ^ 64)) :
    fullMass setup p initial < 17479619 / 10 ^ 17 := by
  refine lt_of_le_of_lt (fullMass_le setup p initial separated work sign le_rfl depth
    (κ := 1 / 1024) (by constructor <;> norm_num)) ?_
  have hh : (harmonic (2 ^ 16) : ℝ) ≤ 65 :=
    (Rat.cast_le.mpr (harmonic_mono (by norm_num : 2 ^ 16 ≤ 5183219916972321704))).trans
      Serial.harmonic_queryCap_le
  have hr := kappaGuardRate_nonneg (by norm_num : (0 : ℝ) < 1 / 1024)
  refine lt_of_le_of_lt (add_le_add (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul_of_nonneg_left hh hr) le_rfl)) _) le_rfl) le_rfl) ?_
  unfold forsPointPrice
  rw [kappaGuardRate_eq, kappaReserve_eq, liveScale_eq,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
