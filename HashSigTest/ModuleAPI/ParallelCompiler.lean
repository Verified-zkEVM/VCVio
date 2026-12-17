/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsAdaptiveCertificate
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireTarget

/-!
# Public parallel program regressions

The same source computation and point and round limits feed both estimates.
The tests keep the event spaces separate.

Charging a separate round per evaluation would invalidate these independent caps.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg}

example (y : Game.Forgery) :
    frames (QuantumComp.pure y : Program B A) = y.message.frame.toList.toFinset := rfl

example (m : Message) :
    (rounds (.inl 0), points (.inl 0), requests (.inl 0)) = (1, 0, 0) ∧
    (rounds (.inr m), points (.inr m), requests (.inr m)) = (0, 0, 1) := ⟨rfl, rfl⟩

example (p : PublicKey → Program B A) (initial : SubState A)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 16))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 1 / 2 ^ 32 ∧
      structuralMass p initial canonicalDomain < 1 / 2 ^ 69 := by
  constructor
  · refine (meanMass_work40_depth16 p initial depth work sign).trans ?_
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num
  · refine lt_of_le_of_lt (structuralMass_le p initial _ (Finset.Subset.refl _) depth work
      (b := 2 ^ 28) (by norm_num)) ?_
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

example (p : PublicKey → Program B A) (initial : SubState A)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 1 / 2000 ∧
      structuralMass p initial canonicalDomain < 15626 / 10 ^ 6 := by
  constructor
  · refine (meanMass_adaptive_work80_depth40 p initial depth work sign).trans ?_
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num
  · refine lt_of_le_of_lt (structuralMass_le p initial _ (Finset.Subset.refl _) depth work
      (b := 2 ^ 60) (by norm_num)) ?_
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
