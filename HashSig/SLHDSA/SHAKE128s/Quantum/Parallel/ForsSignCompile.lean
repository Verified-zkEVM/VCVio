/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsEvaluate
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.NonceLog

/-!
# Compiling classical signing requests to the parallel ledger

The cache decides whether to use a fresh draw. Invalid and repeated requests
have exactly one possible reply. All three cases update the public log.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage NonceCache

variable {B : ℕ} {D S : Finset Bytes} {A : QReg}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B

/-- One compiled signing step. Only actual nonzero branches need a continuation.
Every such branch supplies the cache, log and history invariants to the caller. -/
theorem certify_sign (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (next : Option Bytes → Payoff D (QReg.of (Unit × W)))
    (t Q : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) (records : SigningRecords)
    (history : RecordedSigningHistory D setup records c h ρ.matrix)
    (track : NonceLogTracks c log) (hs : h.length + 1 ≤ s)
    (covered : ∀ f, m.frame = some f → f ∈ scope.frames)
    (cont : ∀ (z : SigningResult) c' recs,
      cacheReplyAllowed setup (B := B) (.inr m) z c →
      RecordedSigningHistory D setup recs c' (referenceLedger X (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix →
      NonceLogTracks c' (log ++ [⟨m, z.2⟩]) →
      Certified inside setup scope κ q s Q t c' (referenceLedger X (.inr m) z h)
        (log ++ [⟨m, z.2⟩]) (deferredPortPost inside setup (.inr m) W e c' h ρ z) (next z.2)) :
    Certified inside setup scope κ q s Q t c h log ρ (signStep inside setup S m W e next) := by
  classical
  let post := fun c' (z : SigningResult) => deferredPortPost inside setup (.inr m) W e c' h ρ z
  let pay := fun mode c' (z : SigningResult) =>
    if (post c' z).matrix = 0 then (0 : ℝ≥0∞) else
      next z.2 mode t c' (referenceLedger X (.inr m) z h) (log ++ [⟨m, z.2⟩]) (post c' z)
  unfold Certified signStep
  by_cases stopped : servedLoadGuard h = true
  · simp only [Observable.stop, stopped, ↓reduceIte]
    exact LedgerRun.stop _ _ _ _ _
  have live := Bool.eq_false_iff.mpr stopped
  simp only [Observable.stop, stopped]
  change LedgerRun inside setup scope κ q s A t Q c h ρ
    (withSigningNonce S c m.frame fun c' => ∑' z, pay .coverage c' z)
    (withSigningNonce S c m.frame fun c' => ∑' z, pay .charge c' z)
  have descend (z : SigningResult) (c' : NonceCache)
      (step : (post c' z).matrix ≠ 0 →
        cacheReplyAllowed setup (B := B) (.inr m) z c ∧
        cacheAfterReply (B := B) (.inr m) z c = c' ∧
        ∃ r, RecordedSigningHistory D setup r c' (referenceLedger X (.inr m) z h)
          (post c' z).matrix) :
      LedgerRun inside setup scope κ q s (QReg.of (Unit × W)) t Q c'
        (referenceLedger X (.inr m) z h) (post c' z) (pay .coverage c' z) (pay .charge c' z) := by
    unfold pay
    by_cases hz : (post c' z).matrix = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact .stop _ _ _ _ _
    rw [ite_eq_right hz, ite_eq_right hz]
    obtain ⟨ok, eq, recs, kept⟩ := step hz
    have log' := track.append_reply setup m z ok
    rw [eq] at log'
    exact cont z c' recs ok kept log'
  have idle (z₀ : SigningResult)
      (same : ∀ z, (post c z).matrix =
        (SubInstrument.pure z₀ : SubInstrument ((Unit × W) × DB) _ SigningResult).branch z
          (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch () ρ.matrix))
      (allow : cacheReplyAllowed setup (B := B) (.inr m) z₀ c)
      (cache : cacheAfterReply (B := B) (.inr m) z₀ c = c)
      (disc : servedDisclosures (referenceLedger X (.inr m) z₀ h) = servedDisclosures h)
      (kept : RecordedSigningHistory D setup records c (referenceLedger X (.inr m) z₀ h)
        (post c z₀).matrix) :
      LedgerRun inside setup scope κ q s A t Q c h ρ
        (∑' z, pay .coverage c z) (∑' z, pay .charge c z) := by
    have single (mode : Observable) : ∑' z, pay mode c z = pay mode c z₀ := by
      apply tsum_eq_single
      intro z ne
      have gone : (post c z).matrix = 0 := by erw [same z, SubInstrument.branch_pure_of_ne ne]; rfl
      exact ite_eq_left gone
    rw [single, single]
    have lengths := length_referenceLedger_le (B := B) (.inr m) z₀ h
    refine LedgerRun.reuse W e t Q c h _ ρ live (lengths.2.trans hs) disc lengths.1 _ _ ?_
    have eq : post c z₀ = ((SubInstrument.relabel e).frame DB).post ρ () := by
      apply SubState.ext
      erw [same z₀, SubInstrument.branch_pure_self]
      rfl
    exact eq ▸ descend z₀ c (fun _ => ⟨allow, cache, records, kept⟩)
  cases hv : m.frame with
  | none =>
    rw [withSigningNonce_none, withSigningNonce_none]
    obtain ⟨same, allow, cache, ledger, kept⟩ := history.invalidPort inside m W e hv
    exact idle _ same allow cache (by rw [ledger]) (by rwa [ledger])
  | some f =>
    cases hc : c f with
    | some nonce =>
      rw [withSigningNonce_repeat hc, withSigningNonce_repeat hc]
      obtain ⟨z, same, allow, cache, disc, kept⟩ := history.repeatPortStep inside m W e hv hc
      exact idle z same allow cache disc kept
    | none =>
      refine LedgerRun.fresh m W e t Q c h ρ ⟨f, covered f hv⟩ hv hc hs live
        (pay .coverage) (pay .charge) ?_
      intro v z
      exact descend z _ (history.freshPortStep inside m W e hv hc v
        (scope.raw f (covered f hv) v) z)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
