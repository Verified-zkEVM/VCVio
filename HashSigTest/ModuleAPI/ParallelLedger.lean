/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWork
import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Parallel ledger regressions

At one lane there is no extra occupancy charge. The finite calculation
concerns the live fresh-coverage event in the deferred ledger only.

An extra charge for a one-lane batch would break the serial specialization.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay AdaptiveFors ForsCoverage
open scoped ENNReal

example (κ : ℝ) (q s t : ℕ) (h : List HashOutput) (T : ℝ) :
    forsRoundCharge κ q s t 1 h T = ((q : ℝ≥0∞) + 1) *
      ENNReal.ofReal (6 * (1 + κ) * liveMean (s - h.length) h * T) := by
  simp [forsRoundCharge]

example {B : ℕ} {D S : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {A : QReg} (initial : SubState A) {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope (1 / 1024) (2 ^ 16) (2 ^ 64) A 0 (2 ^ 40)
      (fun _ => none) []
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))) p a) :
    p < 1 / 2 ^ 32 := by
  refine lt_of_le_of_lt (run.work_depth_le inside setup scope _ _ _
    (by constructor <;> norm_num) separated le_rfl initial) ?_
  have hh : (harmonic (2 ^ 16) : ℝ) ≤ 65 :=
    (Rat.cast_le.mpr (harmonic_mono (by norm_num : 2 ^ 16 ≤ 5183219916972321704))).trans
      Serial.harmonic_queryCap_le
  have hr := kappaGuardRate_nonneg (by norm_num : (0 : ℝ) < 1 / 1024)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul_of_nonneg_left hh hr) le_rfl)) _) le_rfl) ?_
  unfold forsPointPrice
  rw [kappaGuardRate_eq, kappaReserve_eq, liveScale_eq,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
