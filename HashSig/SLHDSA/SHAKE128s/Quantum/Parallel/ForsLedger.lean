/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsOverlay

/-!
# Adaptive parallel FORS ledger

A derivation records the terminal mass and the sum of direct charges separately.
Each reply and local outcome can select its own continuation, including the next
batch width. The terminal rule records the compressed-table and log invariants
needed by the stock fresh-coverage test.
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
local notation "lanes" k => (Fin k → X × DigestBits)

open Classical in
/-- Branchwise accounting for the guarded deferred experiment. The clock counts completed
rounds and the point index counts remaining lanes. The final two
indices are the fresh-coverage mass and the accumulated harmonic charge. -/
inductive LedgerRun : (A : QReg) → ℕ → ℕ → NonceCache → List HashOutput →
    SubState (A × DB) → ℝ≥0∞ → ℝ≥0∞ → Prop where
  | finish {A W : QReg} (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) A)
      (t Q : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) (ht : t ≤ q)
      (total : CompressedTotalTable ρ.matrix) (track : NonceLogTracks c y.2.2)
      (domain : ∀ f sig, y.2.1.message.frame = some f →
        Signature.fromBytes? y.2.1.signature = some sig →
        Hashing.messageInput sig.randomizer setup.pk f ∈ D) :
      LedgerRun A t Q c h ρ (if servedLoadGuard h then 0 else
        freshCoveredFinish D setup A y h ρ.matrix) 0
  | stop {A : QReg} (t Q : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
      LedgerRun A t Q c h ρ 0 0
  | act {A : QReg} (o : LocalSig.instruments.{0}.Op A) (t Q : ℕ) (c : NonceCache)
      (h : List HashOutput) (ρ : SubState (A × DB)) (p a : _ → ℝ≥0∞)
      (next : ∀ z, LedgerRun _ t Q c h
        (((LocalSig.Interp.instruments o).frame DB).post ρ z) (p z) (a z)) :
      LedgerRun A t Q c h ρ (∑' z, p z) (∑' z, a z)
  | batch (t k Q : ℕ) (ht : t + 1 ≤ q) (c : NonceCache) (h : List HashOutput)
      (E : QReg) (ρ : SubState (((lanes k) × E) × DB)) (live : servedLoadGuard h = false)
      (p a : ℝ≥0∞)
      (next : LedgerRun (QReg.of ((lanes k) × E)) (t + 1) Q c h
        (overlayPost inside setup h k E ρ) p a) :
      LedgerRun (QReg.of ((lanes k) × E)) t (Q + k) c h ρ p
        (forsRoundCharge κ q s t k h ρ.matrix.trace.re + a)
  | reuse {A : QReg} (W : QReg) (e : A ≃ Unit × W) (t Q : ℕ) (c : NonceCache)
      (h h' : List HashOutput) (ρ : SubState (A × DB))
      (live : servedLoadGuard h = false) (valid : h'.length ≤ s)
      (same : servedDisclosures h' = servedDisclosures h) (longer : h.length ≤ h'.length)
      (p a : ℝ≥0∞) (next : LedgerRun (QReg.of (Unit × W)) t Q c h'
        (((SubInstrument.relabel e).frame DB).post ρ ()) p a) :
      LedgerRun A t Q c h ρ p a
  | fresh {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W) (t Q : ℕ)
      (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) (f : scope.frames)
      (valid : m.frame = some f.val) (absent : c f.val = none) (hs : h.length + 1 ≤ s)
      (live : servedLoadGuard h = false) (p a : NonceCache → SigningResult → ℝ≥0∞)
      (next : ∀ (v : Digest) z, LedgerRun _ t Q (Function.update c f.val (some v))
        (referenceLedger X (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e (Function.update c f.val (some v)) h ρ z)
        (p (Function.update c f.val (some v)) z) (a (Function.update c f.val (some v)) z)) :
      LedgerRun A t Q c h ρ (withSigningNonce S c (some f.val) fun c' => ∑' z, p c' z)
        (withSigningNonce S c (some f.val) fun c' => ∑' z, a c' z)

/-- Amortize the terminal test through all adaptive outcomes and direct batches. -/
theorem LedgerRun.mass_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (cap : s ≤ 2 ^ 64) {A : QReg} {t Q : ℕ} {c : NonceCache} {h : List HashOutput}
    {ρ : SubState (A × DB)} {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ q s A t Q c h ρ p a) :
    p ≤ forsHarmonicValue D setup scope κ q s A t c h ρ + a := by
  have budget := forsHarmonicBudget D (baseAddress inside) setup scope κ q s inside hκ separated cap
  induction run with
  | finish y t Q c h ρ ht total track domain =>
    rw [add_zero]
    exact guardedFreshCoveredFinish_le_forsHarmonicValue D setup scope κ q s hκ cap
      _ y t c h ρ ht total track domain
  | stop => exact zero_le
  | act o t Q c h ρ p a _ ih =>
    refine (tsum_le_tsum ih).trans ?_
    rw [tsum_add]
    exact add_le_add (budget.local_le o t c h ρ) le_rfl
  | batch t k Q ht c h E ρ live p a _ ih =>
    rw [← add_assoc, forsHarmonicValue_of_live D setup scope κ q s _ c live]
    rw [forsHarmonicValue_of_live D setup scope κ q s _ c live] at ih
    exact ih.trans (add_le_add (forsHarmonicBound_overlay_le inside setup scope κ q s
      hκ separated t k ht c h E ρ) le_rfl)
  | reuse W e t Q c h h' ρ live valid same longer p a _ ih =>
    exact ih.trans (add_le_add (budget.relabel_le W e t c h h' ρ live valid same longer) le_rfl)
  | fresh m W e t Q c h ρ f valid absent hs live p a _ ih =>
    refine le_trans ?_ (add_le_add (budget.fresh_le m W e t c h ρ f valid absent hs live) le_rfl)
    rw [← withSigningNonce_add,
      withSigningNonce_fresh (scope.tape f.property) absent,
      withSigningNonce_fresh (scope.tape f.property) absent]
    refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
    erw [← tsum_add]
    exact tsum_le_tsum (ih v)

/-- Initial ledger with empty database and no installed nonces. -/
theorem LedgerRun.initial_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (cap : s ≤ 2 ^ 64) {A : QReg} {Q : ℕ} (initial : SubState A) {p a : ℝ≥0∞}
    (run : LedgerRun inside setup scope κ q s A 0 Q (fun _ => none) []
      (initial.prod (SubState.basis (Database.empty : DB))) p a) :
    p ≤ ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) + a :=
  (run.mass_le inside setup scope κ q s hκ separated cap).trans
    (add_le_add (forsHarmonicValue_init_le D setup scope κ q s hκ initial) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay
