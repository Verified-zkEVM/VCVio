/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsGuard
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedDeviation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedDeviation

/-!
# Positive ledger deviations across simultaneous queries

The serial deviation potential uses the remaining work budget as its horizon.
A batch spends one copy of the incoming potential per lane. The remaining
copies carry forward because masked occupancy grows by at most the width
times the incoming trace.
-/

public section
open Quantum QuantumRuntime
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame AdaptiveFors ForsCoverage NonceCache

variable {B : ℕ} {D S : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)

local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)

open Classical in
/-- Paying the excess on every lane leaves a valid reserve for the next round. -/
theorem deviation_overlay_le
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (Q : ℕ) (c : NonceCache) (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) :
    let A := QReg.of ((lanes k) × E)
    k * (ENNReal.ofReal (deviationScore s h) * ENNReal.ofReal ρ.matrix.trace.re) +
      deviationValue D scope Q s A 0 c h (overlayPost inside setup h k E ρ) ≤
        deviationValue D scope (Q + k) s A 0 c h ρ := by
  intro A
  have occ := Wire.occupancy_overlay_le inside setup scope sep c h k E ρ
  have tr := ENNReal.ofReal_le_ofReal (overlayPost_trace_le inside setup h k E ρ)
  have drop : deviationPotential D scope Q s (A := A) c h (overlayPost inside setup h k E ρ) ≤
      deviationPotential D scope (Q + k) s (A := A) c h ρ := by
    unfold deviationPotential
    refine add_le_add (mul_le_mul_right tr _) (mul_le_mul_right ?_ _)
    exact (add_le_add occ (mul_le_mul_right tr _)).trans_eq (by rw [Nat.cast_add]; ring)
  simp only [deviationValue, Nat.sub_zero, Nat.cast_add, add_mul]
  rw [add_comm]
  exact add_le_add (mul_le_mul_right drop _) (mul_le_mul_right le_self_add _)

/-- Per-lane ideal mean and reserve charge if the harmonic clock starts at m. -/
@[expose] noncomputable def meanPrice (m : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * (ENNReal.ofReal (6 * (1 + κ)) * ENNReal.ofReal (liveMean s []) +
    ENNReal.ofReal (kappaGuardRate κ) / ((m : ℝ≥0∞) + 1))

/-- Multiplier for the sum of positive deviations. -/
@[expose] noncomputable def excessRate : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (1 + κ))

/-- On a live history with 0 < κ ≤ 1 and s ≤ 2^64, the mean price and the deviation
surcharge bound the round charge for k lanes whenever the clock t is at least m. -/
theorem forsRoundCharge_le_mean (hκ : κ ∈ Set.Ioc 0 1) (cap : s ≤ 2 ^ 64)
    {m t : ℕ} (ht : m ≤ t) (k : ℕ) (h : List HashOutput) (live : servedLoadGuard h = false)
    {T : ℝ} :
    forsRoundCharge κ q s t k h T ≤ k * meanPrice κ q s m * ENNReal.ofReal T +
      excessRate κ q * (k * (ENNReal.ofReal (deviationScore s h) * ENNReal.ofReal T)) := by
  have hμ : liveMean (s - h.length) h ≤ liveMean s [] + deviationScore s h := by
    have e := (max_meanCandidatePotential_sub_le_ledgerExcess s (s - h.length)
      (servedDisclosures h)).trans (le_scaledKappaScore_one (ledgerExcess_nonneg ..)
        (ledgerExcess_le_of_live s (by omega) live))
    rw [liveMean_eq, deviationScore]
    linarith [le_trans (le_max_left _ _) e]
  have a : ENNReal.ofReal (6 * (1 + κ) * liveMean (s - h.length) h * k * T) ≤
      ENNReal.ofReal (6 * (1 + κ)) *
        (ENNReal.ofReal (liveMean s []) + ENNReal.ofReal (deviationScore s h)) *
        k * ENNReal.ofReal T := by
    have hk := hκ.1
    rw [← ENNReal.ofReal_add (liveMean_nonneg _ _) (deviationScore_nonneg cap live),
      ENNReal.ofReal_mul (by have := liveMean_nonneg (s - h.length) h; positivity),
      ENNReal.ofReal_mul (by have := liveMean_nonneg (s - h.length) h; positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    gcongr
  have b : ENNReal.ofReal (kappaGuardRate κ) * ((k - 1 : ℕ) * ENNReal.ofReal T) /
      ((t : ℝ≥0∞) + 1) ≤ ENNReal.ofReal (kappaGuardRate κ) * (k * ENNReal.ofReal T) /
        ((m : ℝ≥0∞) + 1) := by
    gcongr
    omega
  unfold forsRoundCharge meanPrice excessRate
  exact (mul_le_mul_right (add_le_add a b) _).trans_eq (by simp only [div_eq_mul_inv]; ring)

/-- Adaptive parallel charge, split into the ideal mean and the deviation reserve. -/
theorem LedgerRun.charge_le_mean (hκ : κ ∈ Set.Ioc 0 1)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) (cap : s ≤ 2 ^ 64)
    {A : QReg} {m t Q : ℕ} (ht : m ≤ t) {c : NonceCache} {h : List HashOutput}
    {ρ : SubState (A × DB)} {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ q s A t Q c h ρ p a) :
    a ≤ Q * meanPrice κ q s m * ENNReal.ofReal ρ.matrix.trace.re +
      excessRate κ q * deviationValue D scope Q s A 0 c h ρ := by
  induction run with
  | finish | stop => exact zero_le
  | act o t Q c h ρ p a _ ih =>
    refine (tsum_le_tsum fun z => ih z ht).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine add_le_add (mul_le_mul_right (tsum_ofReal_trace_post_le _ ρ) _)
      (mul_le_mul_right ?_ _)
    simp only [deviationValue, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_deviationPotential_frame_le D scope Q s _ c h ρ) _
  | batch t k Q depth c h E ρ live p a _ ih =>
    refine (add_le_add (forsRoundCharge_le_mean κ q s hκ cap ht k h live)
      (ih (by omega))).trans ?_
    rw [add_add_add_comm, ← mul_add, Nat.cast_add, add_mul, add_mul, add_comm
      ((Q : ℝ≥0∞) * meanPrice κ q s m * _)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (overlayPost_trace_le inside setup h k E ρ)) _))
      (mul_le_mul_right (deviation_overlay_le inside setup scope s sep Q c h k E ρ) _)
  | reuse W e t Q c h h' ρ live valid same longer p a _ ih =>
    exact (ih ht).trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (DSubInstrument.trace_re_branch_apply_le ((SubInstrument.relabel e).frame DB) ()
        ρ.posSemidef)) _) (mul_le_mul_right
          (deviationValue_relabel_le D scope cap W e 0 c h h' ρ live same longer) _))
  | fresh msg W e t Q c h ρ f valid absent hs live p a _ ih =>
    have tr := withSigningNonce_tsum_post_trace_le S c (some f.val)
      (fun c' => (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c'.installed (.inr msg) W e h)) ρ
    have dev := deviationValue_fresh_le D inside setup scope (q := Q) cap
      msg W e 0 c h ρ f valid absent hs live
    refine le_trans ?_ (add_le_add (mul_le_mul_right tr _) (mul_le_mul_right dev _))
    rw [← withSigningNonce_mul_left, ← withSigningNonce_mul_left, ← withSigningNonce_add,
      withSigningNonce_fresh (scope.tape f.property) absent,
      withSigningNonce_fresh (scope.tape f.property) absent]
    refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
    erw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    have hz := ih v z ht
    erw [deferredPortPost_eq inside setup (.inr msg) W e _ h ρ z] at hz ⊢
    exact hz

end SLHDSA.SHAKE128s.CanonicalOverlay
