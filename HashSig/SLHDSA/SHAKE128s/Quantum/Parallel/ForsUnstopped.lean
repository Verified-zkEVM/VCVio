/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsOverlay
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsPublic

/-!
# Trace budget of the unstopped projected experiment

The accepting mass of any continuation after a load-guard crossing is at most
the trace on that branch, even when the continuation can make further calls.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup)
local notation "DB" => Database D DigestBits

/-- The full coverage test pays at most the input mass, with no query cap needed. -/
theorem full_le_trace (S : Finset Bytes) (p : Program B A)
    (t : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) :
    evaluate inside setup 0 0 0 S p .full t c h log ρ ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  classical
  induction p using QuantumComp.inductionOn generalizing t c h log with
  | pure A y =>
    have tr := DSubInstrument.trace_re_branch_apply_le
      ((compressedRuntime D DigestBits).run₂ .instruments
        (loggedCoverageFinish D setup A (W := A) ⟨rfl, y, log⟩ h)) true ρ.posSemidef
    exact ENNReal.ofReal_le_ofReal tr
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    exact (tsum_le_tsum fun z => ih z t c h log (op.post ρ z)).trans
      (tsum_ofReal_trace_post_le op ρ)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let cont := evaluate inside setup 0 0 0 S (next ())
      change batchStep inside setup 0 0 0 k E e cont .full t c h log ρ ≤ _
      unfold batchStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      refine (ih () _ _ _ _ _).trans (ENNReal.ofReal_le_ofReal
        ((overlayPost_trace_le inside setup h k E _).trans ?_))
      exact localPost_trace (A := A) (C := QReg.of
        ((Fin k → QuantumGame.Address B × DigestBits) × E)) (SubInstrument.relabel e) ρ
    | inr m =>
      let cont := fun z => evaluate inside setup 0 0 0 S (next z)
      change signStep inside setup S m E e cont .full t c h log ρ ≤ _
      unfold signStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      have tr := withSigningNonce_tsum_post_trace_le S c m.frame
        (fun c' => (compressedRuntime D DigestBits).run₂ .instruments
          (coveragePort D inside setup c'.installed (.inr m) E e h)) ρ
      refine le_trans ?_ tr
      apply withSigningNonce_mono
      intro c'
      refine tsum_le_tsum fun z => ?_
      split
      · exact zero_le
      have b := ih z.2 t c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (log ++ [⟨m, z.2⟩]) (deferredPortPost inside setup (.inr m) E e c' h ρ z)
      erw [deferredPortPost_eq] at b ⊢
      exact b

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
