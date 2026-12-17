/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsCompile

/-!
# Work and depth for live fresh coverage of a public parallel program

All table domains, signing frames and histories are constructed internally.
The event belongs to the guarded, projected, deferred experiment at a
fixed separated setup. The score parameter and resource caps affect only
the proof's charge observable.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

variable {B : ℕ} {A : QReg}

/-- The terminal coverage observable is independent of the accounting parameters. -/
theorem coverage_eq_at {D : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (κ : ℝ) (q s : ℕ) (S : Finset Bytes) (p : Program B A)
    (t u : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × Database D DigestBits)) :
    evaluate inside setup 0 0 0 S p .coverage t c h log ρ =
      evaluate inside setup κ q s S p .coverage u c h log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing t u c h log with
  | pure => rfl
  | primBind A o next ih =>
    let post := fun z => ((LocalSig.Interp.instruments o.val).frame
      (Database D DigestBits)).post ρ z
    exact tsum_congr fun z => ih z t u c h log (post z)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let cont := fun a b d => evaluate inside setup a b d S (next ())
      change batchStep inside setup 0 0 0 k E e (cont 0 0 0) .coverage t c h log ρ =
        batchStep inside setup κ q s k E e (cont κ q s) .coverage u c h log ρ
      unfold batchStep
      dsimp only
      split
      · rfl
      exact ih () _ _ _ _ _ _
    | inr m =>
      let cont := fun a b d z => evaluate inside setup a b d S (next z)
      change signStep inside setup S m E e (cont 0 0 0) .coverage t c h log ρ =
        signStep inside setup S m E e (cont κ q s) .coverage u c h log ρ
      unfold signStep
      split
      · rfl
      apply congrArg (withSigningNonce S c m.frame)
      funext c'
      refine tsum_congr fun z : SigningResult => ?_
      dsimp only
      split
      · rfl
      exact ih z.2 _ _ _ _ _ _

/-- The terminal coverage observable is independent of the accounting parameters. -/
theorem coverage_eq {D : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (κ : ℝ) (q s : ℕ) (S : Finset Bytes) (p : Program B A)
    (t : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × Database D DigestBits)) :
    evaluate inside setup 0 0 0 S p .coverage t c h log ρ =
      evaluate inside setup κ q s S p .coverage t c h log ρ :=
  coverage_eq_at inside setup κ q s S p t t c h log ρ

variable (setup : Setup) (p : Program B A) (initial : SubState A)
noncomputable section

/-- Live fresh-coverage mass in the projected experiment from an empty private database. -/
@[expose] def liveMass : ℝ≥0∞ :=
  evaluate (inside setup.pk p) setup 0 0 0 (frames p) p .coverage 0 (fun _ => none) [] []
    (initial.prod (SubState.basis Database.empty))

/-- Accumulated harmonic charges evaluated on the actual private states. -/
@[expose] def liveCharge (κ : ℝ) (q s : ℕ) : ℝ≥0∞ :=
  evaluate (inside setup.pk p) setup κ q s (frames p) p .charge 0 (fun _ => none) [] []
    (initial.prod (SubState.basis Database.empty))

variable {q Q s : ℕ} (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
  (depth : p.IsQueryChargeBound rounds q) (work : p.IsQueryChargeBound points Q)
  (sign : p.IsQueryChargeBound requests s)
include separated depth work sign

/-- The public program induces a ledger derivation with the same work and depth limits. -/
theorem ledger (κ : ℝ) :
    LedgerRun (inside setup.pk p) setup (scope setup.pk p) κ q s A 0 Q (fun _ => none) []
      (initial.prod (SubState.basis Database.empty))
      (liveMass setup p initial) (liveCharge setup p initial κ q s) := by
  unfold liveMass
  rw [coverage_eq _ setup κ q s]
  exact compile (inside setup.pk p) setup (scope setup.pk p) κ q s separated p
    (Finset.Subset.refl _) depth work sign (by simp) (by simp) nonceLogTracks_empty
    (recordedSigningHistory_init _ setup initial)

/-- Retaining the ledger mean and the elapsed round gives a data-dependent estimate. -/
theorem liveMass_le_charge {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (cap : s ≤ 2 ^ 64) :
    liveMass setup p initial ≤ ((q : ℝ≥0∞) + 1) *
      ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) +
        liveCharge setup p initial κ q s :=
  (ledger setup p initial separated depth work sign κ).initial_le _ _ _ _ _ _
    hκ separated cap initial

/-- A uniform bound with independent work, round and signing caps. -/
theorem liveMass_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (cap : s ≤ 2 ^ 64) :
    liveMass setup p initial ≤ ((q : ℝ≥0∞) + 1) *
      ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) + Q * forsPointPrice κ q :=
  (ledger setup p initial separated depth work sign κ).work_depth_le _ _ _ _ _ _
    hκ separated cap initial

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
