/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsAdaptiveCertificate
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireTarget

/-!
# Two intermediate events at work 2⁶⁴ and depth 2⁴⁰

Both experiments take the same public program. The projected deferred coverage
experiment and the independent memo target experiment use different oracle laws.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Mean projected fresh FORS coverage is below `674769 / 10^14` for at most `2^64` direct
evaluations, `2^40` rounds and `2^64` signing attempts. -/
theorem meanMass_adaptive_work64_depth40
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 674769 / 10 ^ 14 := by
  refine lt_of_le_of_lt (meanMass_le_adaptivePrice p initial depth work sign le_rfl
    (κ := 1 / 2 ^ 12) (by constructor <;> norm_num) (2 ^ 28) (by norm_num)) ?_
  unfold adaptivePrice
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal]
  norm_num

/-- The separated structural target mass on a domain containing the canonical inputs is below
`238419 / 10^12` for at most `2^64` direct evaluations and `2^40` rounds. -/
theorem structuralMass_work64_depth40 (D : Finset Bytes) (domain : canonicalDomain ⊆ D)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64)) :
    structuralMass p initial D < 238419 / 10 ^ 12 := by
  refine lt_of_le_of_lt (structuralMass_le p initial D domain depth work (b := 2 ^ 52)
    (by norm_num)) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
