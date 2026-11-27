/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.CoverageTransport
import all HashSig.SLHDSA.SHAKE128s.Quantum.CoverageTransport
import all HashSig.SLHDSA.SHAKE128s.Quantum.CoverageCalls
import VCVio.Quantum.Oracle.Overlay

/-!
# Source budgets for the compiled FORS coverage experiment

Each direct port spends one unit of the adversary budget. Honest signing reads
use the signing budget. The terminal observer can make one additional basis read.
-/

public section

open Quantum

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ShareGame QuantumGame ForsCoverage QuantumComp

variable {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (memo : Bytes → Digest)

private theorem coveragePort_bound {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port)
    (E : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (h : List HashOutput) :
    (coveragePort D inside setup memo i E e h).IsQueryBoundAt () 1 := by
  cases i with
  | inl u =>
    cases u
    unfold coveragePort
    apply (QComp.isQueryBoundAt_act_bind_iff ..).mpr
    intro _
    exact (QuantumComp₂.isQueryBoundAt_bind (n := 1) (m := 0)
      (AdditiveOracle.isQueryBound_overlayCall _ _ ())
      (fun _ => QComp.isQueryBound_act (spec := qromSpec D DigestBits) _ (fun _ => 0) ())
      ).mono (by decide)
  | inr request =>
    unfold coveragePort
    apply (QComp.isQueryBoundAt_act_bind_iff ..).mpr
    intro _
    unfold coverageSign
    cases request.frame with
    | none => exact QuantumComp₂.isQueryBound_pure (spec := qromSpec D DigestBits) _ (fun _ => 1) ()
    | some f => exact isQueryBound_coverageRead D _ _ _ ()

/-- Each continuation of a direct call spends one direct unit, and each continuation
of a signing request spends one signing unit. The finishing observer has its own cap. -/
theorem isQueryBoundAt_compileCoverage {S : QReg → Type} {A W : QReg} {α : Type}
    (finish : ∀ U, S U → List HashOutput → QComp (qromSpec D DigestBits) U W α)
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A)
    (h : List HashOutput) {q s t : ℕ}
    (direct : x.IsQueryBoundAt (.inl ()) q) (sign : x.IsQueryChargeBound signingCharge s)
    (last : ∀ U y ledger, (finish U y ledger).IsQueryBoundAt () t) :
    (compileCoverage D inside setup memo finish x h).IsQueryBoundAt () (q + s + t) := by
  induction x using QuantumComp.inductionOn generalizing q s h with
  | pure A y => exact (last A y h).mono (by omega)
  | primBind A o k ih =>
    rw [isQueryBoundAt_primBind_iff] at direct
    rw [isQueryChargeBound_primBind_iff] at sign
    change (QuantumComp₂.primBind o (fun b => compileCoverage D inside setup memo finish
      (k b) h)).IsQueryBoundAt () _
    exact (isQueryBoundAt_primBind_iff ..).mpr (fun b => ih b h (direct b) (sign b))
  | queryBind A i E e k ih =>
    rw [isQueryBoundAt_queryBind_iff] at direct
    rw [isQueryChargeBound_queryBind_iff] at sign
    change ((coveragePort D inside setup memo i E e h).bind fun r => compileCoverage D inside
      setup memo finish (k r) (referenceLedger _ i r h)).IsQueryBoundAt () _
    cases i with
    | inl unit =>
      cases unit
      obtain ⟨pos, after⟩ := direct.1 rfl
      exact (QuantumComp₂.isQueryBoundAt_bind (coveragePort_bound D inside setup memo _ E e h)
        (fun r => ih r _ (after r) (by simpa [signingCharge] using sign.2 r))).mono (by omega)
    | inr request =>
      have pos : 1 ≤ s := sign.1
      exact (QuantumComp₂.isQueryBoundAt_bind (coveragePort_bound D inside setup memo _ E e h)
        (fun r => ih r _ (direct.2 (by simp) r) (sign.2 r))).mono (by
          change 1 + (q + (s - 1) + t) ≤ q + s + t
          omega)

/-- The stock wire caps yield at most `q + s + 1` total base calls, including the
terminal read. Signing and direct calls consume their respective source budgets. -/
theorem wireCoverageProgram_queryBound {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    (wireCoverageProgram D inside setup memo a).IsQueryBoundAt () (q + s + 1) := by
  apply isQueryBoundAt_compileCoverage D inside setup memo
    (finishCoverage D setup memo) _ [] (wireProgram_queryBound _ [] (cap _))
    (wireProgram_signingBound _ [] (cap _))
  rintro U ⟨rfl, forge, log⟩ ledger
  change (terminalCoverageCall D _ setup memo ledger forge log).IsQueryBoundAt () 1
  unfold terminalCoverageCall
  cases forge.message.frame <;> cases Signature.fromBytes? forge.signature
  all_goals first
    | exact QuantumComp₂.isQueryBound_pure (spec := qromSpec D DigestBits) _ (fun _ => 1) ()
    | exact isQueryBound_coverageRead D _ _ _ ()

end SLHDSA.SHAKE128s.CanonicalOverlay
