/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsMean
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsDeviation
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Adaptive mean and variance on the public projected FORS experiment

An offset m increases the harmonic horizon by m and discounts additional
occupancy in every batch by at least m + 1. The public program and its
three limits are independent of the proof clock.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp AdaptiveFors ForsCoverage

/-- Live charge envelope for an accounting horizon n and initial clock m. -/
@[expose] noncomputable def adaptiveEnvelope (κ : ℝ) (n Q s m : ℕ) : ℝ≥0∞ :=
  ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (kappaGuardRate κ * harmonic n + liveScale) +
    (Q * meanPrice κ n s m + excessRate κ n *
      ENNReal.ofReal (Q * (2 * √(ledgerVariance s) +
        kappaReserve 1 * (1 / 2 ^ 91) * Q / 2 ^ 128)))

/-- For a separated setup, 0 < κ ≤ 1 and s ≤ 2^64 signing attempts, the adaptive envelope
bounds the mass of a ledger run starting with an empty database, cache and history. -/
theorem LedgerRun.adaptive_le {B : ℕ} {D S : Finset Bytes}
    {inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D}
    {setup : Setup} {scope : SigningScope D setup.pk S} {κ : ℝ} {n Q s m : ℕ}
    (hκ : κ ∈ Set.Ioc 0 1) (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (cap : s ≤ 2 ^ 64) {A : QReg} (initial : SubState A) {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ n s A m Q (fun _ => none) []
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))) p a) :
    p ≤ adaptiveEnvelope κ n Q s m := by
  refine (run.mass_le inside setup scope κ n s hκ sep cap).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (forsHarmonicValue_init_le D setup scope κ n s hκ initial)
    rw [forsHarmonicValue_of_live D setup scope κ n s _ _ servedLoadGuard_nil,
      forsHarmonicValue_of_live D setup scope κ n s _ _ servedLoadGuard_nil,
      forsHarmonicBound_eq, forsHarmonicBound_eq]
    have hr := kappaGuardRate_nonneg hκ.1
    have hm : (harmonic 0 : ℝ) ≤ harmonic m := Rat.cast_le.mpr (harmonic_mono (Nat.zero_le _))
    gcongr
    simp
  · refine (run.charge_le_mean inside setup scope κ n s hκ sep cap (m := m) le_rfl).trans
      (add_le_add ?_ (mul_le_mul_right (deviationValue_init_le D scope Q s cap initial) _))
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).trace_re_le_one)

namespace Wire

variable {A : QReg} {B : ℕ} {q Q s : ℕ}

/-- The offset changes only the charge observable of the public compiler. -/
theorem liveMass_le_adaptive (setup : Setup) (p : Program B A) (initial : SubState A)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (depth : p.IsQueryChargeBound rounds q) (work : p.IsQueryChargeBound points Q)
    (sign : p.IsQueryChargeBound requests s) (cap : s ≤ 2 ^ 64)
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (m : ℕ) :
    liveMass setup p initial ≤ adaptiveEnvelope κ (m + q) Q s m := by
  unfold liveMass
  rw [coverage_eq_at _ setup κ (m + q) s _ _ 0 m]
  exact LedgerRun.adaptive_le hκ sep cap initial
    (compile (inside setup.pk p) setup (scope setup.pk p) κ (m + q) s sep p
      (Finset.Subset.refl _) depth work sign le_rfl (by simp) nonceLogTracks_empty
      (recordedSigningHistory_init _ setup initial))

/-- Adaptive estimate including all load-guard crossings and exceptional prefixes. -/
theorem meanMass_le_adaptive (p : PublicKey → Program B A) (initial : SubState A)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds q)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (m : ℕ) :
    meanMass p initial ≤ adaptiveEnvelope κ (m + q) Q s m +
        (2 / 2 ^ 60 + 5 * Q / 2 ^ 128) + 1 / 2 ^ 165 :=
  meanMass_le_add_prefix p initial fun setup sep =>
    (fullMass_le_liveMass setup _ initial sep (work _) (sign _) cap).trans
      (add_le_add (liveMass_le_adaptive setup _ initial sep (depth _) (work _) (sign _)
        cap hκ m) le_rfl)

end Wire
end SLHDSA.SHAKE128s.CanonicalOverlay
