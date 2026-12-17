/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsEvaluate
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget

/-!
# Guard comparison at a signing request

A fresh frame spends one disclosure in the guard potential, summed over the actual
nonce and branches. Every other request leaves the disclosed set unchanged.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage NonceCache

variable {B : ℕ} {D S : Finset Bytes} {A : QReg}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B

/-- The difference between full and guarded coverage at a live request is paid
by the guard budget with one more available signing request. -/
theorem sign_guard (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (next : Option Bytes → Payoff D (QReg.of (Unit × W)))
    (t Q n : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) (records : SigningRecords)
    (history : RecordedSigningHistory D setup records c h ρ.matrix)
    (live : servedLoadGuard h = false) (cap : n + 1 ≤ 2 ^ 64)
    (covered : ∀ f, m.frame = some f → f ∈ scope.frames)
    (cont : ∀ (z : SigningResult) c' recs,
      cacheReplyAllowed setup (B := B) (.inr m) z c →
      let l := referenceLedger X (.inr m) z h
      let σ := deferredPortPost inside setup (.inr m) W e c' h ρ z
      let f := fun mode => next z.2 mode t c' l (log ++ [⟨m, z.2⟩]) σ
      RecordedSigningHistory D setup recs c' l σ.matrix →
      f .full ≤ f .coverage + guardBudget Q n (scope.unsigned c') l σ) :
    signStep inside setup S m W e next .full t c h log ρ ≤
      signStep inside setup S m W e next .coverage t c h log ρ +
        guardBudget Q (n + 1) (scope.unsigned c) h ρ := by
  classical
  let post := fun c' (z : SigningResult) => deferredPortPost inside setup (.inr m) W e c' h ρ z
  let pay := fun mode c' (z : SigningResult) =>
    if (post c' z).matrix = 0 then (0 : ℝ≥0∞) else
      next z.2 mode t c' (referenceLedger X (.inr m) z h) (log ++ [⟨m, z.2⟩]) (post c' z)
  let res := fun c' (z : SigningResult) => guardBudget Q n (scope.unsigned c')
    (referenceLedger X (.inr m) z h) (post c' z)
  have bound (c' : NonceCache) (z : SigningResult)
      (step : (post c' z).matrix ≠ 0 →
        cacheReplyAllowed setup (B := B) (.inr m) z c ∧
        ∃ r, RecordedSigningHistory D setup r c' (referenceLedger X (.inr m) z h)
          (post c' z).matrix) :
      pay .full c' z ≤ pay .coverage c' z + res c' z := by
    unfold pay
    split
    · exact zero_le
    next hz =>
      obtain ⟨ok, r, kept⟩ := step hz
      exact cont z c' r ok kept
  have idle (z₀ : SigningResult)
      (same : ∀ z, (post c z).matrix =
        (SubInstrument.pure z₀ : SubInstrument ((Unit × W) × DB) _ SigningResult).branch z
          (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch () ρ.matrix))
      (ok : cacheReplyAllowed setup (B := B) (.inr m) z₀ c)
      (disc : servedDisclosures (referenceLedger X (.inr m) z₀ h) = servedDisclosures h)
      (kept : RecordedSigningHistory D setup records c (referenceLedger X (.inr m) z₀ h)
        (post c z₀).matrix) :
      (∑' z, pay .full c z) ≤ (∑' z, pay .coverage c z) +
        guardBudget Q (n + 1) (scope.unsigned c) h ρ := by
    have single (mode : Observable) : ∑' z, pay mode c z = pay mode c z₀ := by
      apply tsum_eq_single
      intro z ne
      have gone : (post c z).matrix = 0 := by erw [same z, SubInstrument.branch_pure_of_ne ne]; rfl
      exact ite_eq_left gone
    rw [single, single]
    refine (bound c z₀ (fun _ => ⟨ok, records, kept⟩)).trans (add_le_add le_rfl ?_)
    have eq : post c z₀ = ((SubInstrument.relabel e).frame DB).post ρ () := by
      apply SubState.ext
      erw [same z₀, SubInstrument.branch_pure_self]
      rfl
    unfold res
    rw [eq]
    exact (guardBudget_relabel_le (U := QReg.of (Unit × W)) e Q n _ h _ disc ρ).trans
      (guardBudget_le_of_horizon_le _ (Nat.le_succ _) _ _ _)
  simp only [signStep, Observable.stop, live, Bool.false_eq_true, ↓reduceIte]
  change (withSigningNonce S c m.frame fun c' => ∑' z, pay .full c' z) ≤
    (withSigningNonce S c m.frame fun c' => ∑' z, pay .coverage c' z) + _
  cases hv : m.frame with
  | none =>
    rw [withSigningNonce_none, withSigningNonce_none]
    obtain ⟨same, ok, _, ledger, kept⟩ := history.invalidPort inside m W e hv
    exact idle _ same ok (by rw [ledger]) (by rwa [ledger])
  | some f =>
    cases hc : c f with
    | some nonce =>
      rw [withSigningNonce_repeat hc, withSigningNonce_repeat hc]
      obtain ⟨z, same, ok, _, disc, kept⟩ := history.repeatPortStep inside m W e hv hc
      exact idle z same ok disc kept
    | none =>
      let frame : scope.frames := ⟨f, covered f hv⟩
      have budget : (withSigningNonce S c (some f) fun c' => ∑' z, res c' z) ≤
          guardBudget Q (n + 1) (scope.unsigned c) h ρ :=
        (guardContinuationBudget inside setup scope).fresh_le m W e Q n c h ρ frame hv hc cap live
      refine le_trans ?_ (add_le_add le_rfl budget)
      rw [← withSigningNonce_add, withSigningNonce_fresh (scope.tape frame.property) hc,
        withSigningNonce_fresh (scope.tape frame.property) hc]
      refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
      erw [← tsum_add]
      refine tsum_le_tsum fun z => bound _ z fun nz => ?_
      obtain ⟨ok, _, kept⟩ := history.freshPortStep inside m W e hv hc v
        (scope.raw f frame.property v) z nz
      exact ⟨ok, kept⟩

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
