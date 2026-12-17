/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsLedger

/-!
# Total point reserve for parallel FORS histories

The maximum live mean bounds the accumulated harmonic charge. This
coarse bound uses only the two resource caps and the incoming trace.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame AdaptiveFors ForsCoverage NonceCache

variable {B : ℕ} {D S : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)

local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B

/-- Worst-case price per lane on a live ledger. -/
@[expose] noncomputable def forsPointPrice : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * (ENNReal.ofReal (6 * (1 + κ) * liveScale) +
    ENNReal.ofReal (kappaGuardRate κ))

/-- For a live history, 0 < κ ≤ 1 and s ≤ 2^64, the round charge is at most the point price
times the batch width and the nonnegative incoming trace. -/
theorem forsRoundCharge_le (hκ : κ ∈ Set.Ioc 0 1) (cap : s ≤ 2 ^ 64)
    (t k : ℕ) (h : List HashOutput) (live : servedLoadGuard h = false) {T : ℝ} (ht : 0 ≤ T) :
    forsRoundCharge κ q s t k h T ≤ k * forsPointPrice κ q * ENNReal.ofReal T := by
  have hm : liveMean (s - h.length) h ≤ liveScale := by
    rw [liveMean_eq, liveScale_eq, liveParse_eq]
    exact meanCandidatePotential_served_le_of_live bitsEquiv.symm _ (by omega) h live
  have hk := hκ.1
  have hl : 0 ≤ liveScale := by rw [liveScale_eq]; positivity
  unfold forsRoundCharge forsPointPrice
  have a : ENNReal.ofReal (6 * (1 + κ) * liveMean (s - h.length) h * k * T) ≤
      ENNReal.ofReal (6 * (1 + κ) * liveScale) * k * ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    gcongr
  have b : ENNReal.ofReal (kappaGuardRate κ) * ((k - 1 : ℕ) * ENNReal.ofReal T) /
      ((t : ℝ≥0∞) + 1) ≤ ENNReal.ofReal (kappaGuardRate κ) * (k * ENNReal.ofReal T) := by
    refine (ENNReal.div_le_div_left (show (1 : ℝ≥0∞) ≤ t + 1 by simp) _).trans ?_
    rw [div_one]
    gcongr
    omega
  exact (mul_le_mul_right (add_le_add a b) _).trans (le_of_eq (by ring))

/-- Work is charged on subnormalized input states across adaptive branches. -/
theorem LedgerRun.charge_le (hκ : κ ∈ Set.Ioc 0 1) (cap : s ≤ 2 ^ 64)
    {A : QReg} {t Q : ℕ} {c : NonceCache} {h : List HashOutput}
    {ρ : SubState (A × DB)} {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ q s A t Q c h ρ p a) :
    a ≤ Q * forsPointPrice κ q * ENNReal.ofReal ρ.matrix.trace.re := by
  induction run with
  | finish | stop => exact zero_le
  | act o t Q c h ρ p a _ ih =>
    refine (tsum_le_tsum ih).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_ofReal_trace_post_le _ ρ) _
  | batch t k Q ht c h E ρ live p a _ ih =>
    rw [Nat.cast_add, add_mul, add_mul, add_comm]
    exact add_le_add (ih.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (overlayPost_trace_le inside setup h k E ρ)) _))
      (forsRoundCharge_le κ q s hκ cap t k h live ρ.posSemidef.trace_re_nonneg)
  | reuse W e t Q c h h' ρ live valid same longer p a _ ih =>
    exact ih.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (DSubInstrument.trace_re_branch_apply_le ((SubInstrument.relabel e).frame DB) ()
        ρ.posSemidef)) _)
  | fresh m W e t Q c h ρ f valid absent hs live p a _ ih =>
    have tr := withSigningNonce_tsum_post_trace_le S c (some f.val)
      (fun c' => (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c'.installed (.inr m) W e h)) ρ
    refine le_trans ?_ (mul_le_mul_right tr _)
    rw [← withSigningNonce_mul_left, withSigningNonce_fresh (scope.tape f.property) absent,
      withSigningNonce_fresh (scope.tape f.property) absent]
    refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
    erw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    have hz := ih v z
    erw [deferredPortPost_eq inside setup (.inr m) W e _ h ρ z] at hz
    exact hz

/-- Separate round and point caps suffice for a coarse live fresh-coverage estimate. -/
theorem LedgerRun.work_depth_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (cap : s ≤ 2 ^ 64) {A : QReg} {Q : ℕ} (initial : SubState A) {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ q s A 0 Q (fun _ => none) []
      (initial.prod (SubState.basis (Database.empty : DB))) p a) :
    p ≤ ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) +
      Q * forsPointPrice κ q := by
  refine (run.initial_le inside setup scope κ q s hκ separated cap initial).trans
    (add_le_add le_rfl ((run.charge_le inside setup scope κ q s hκ cap).trans ?_))
  exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
    (initial.prod (SubState.basis (Database.empty : DB))).trace_re_le_one)

end SLHDSA.SHAKE128s.CanonicalOverlay
