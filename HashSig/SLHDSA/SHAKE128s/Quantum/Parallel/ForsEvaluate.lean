/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWire

/-!
# Evaluating public programs in the projected experiment

The fold computes full and live terminal mass and the accumulated harmonic charge. A
classical signing call draws a nonce through the deferred cache, updates
the hidden ledger and appends only the public reply to the signing log.
A signing branch with zero post-state contributes zero to all three observables.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

variable {B : ℕ} {D S : Finset Bytes} {A : QReg}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)

noncomputable section

/-- Terminal coverage, its live component, and the accumulated charge. -/
inductive Observable where
  | coverage
  | charge
  | full

/-- Only the live coverage and its comparison charge stop at the load guard. -/
@[expose] def Observable.stop (h : List HashOutput) : Observable → Bool
  | .full => false
  | _ => servedLoadGuard h

/-- A continuation on the private state, public signing log and elapsed round count. -/
abbrev Payoff (D : Finset Bytes) (A : QReg) :=
  Observable → ℕ → NonceCache → List HashOutput → Game.SigningLog →
    SubState (A × Database D DigestBits) → ℝ≥0∞

open Classical in
/-- The signing branch uses the compiled port and sends only the byte reply to the program. -/
@[expose] def signStep (S : Finset Bytes) (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (next : Option Bytes → Payoff D (QReg.of (Unit × W))) : Payoff D A :=
  fun mode t c h log ρ => if mode.stop h then 0 else
    withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
      let σ := deferredPortPost inside setup (.inr m) W e c' h ρ z
      if σ.matrix = 0 then 0 else
        next z.2 mode t c' (referenceLedger X (.inr m) z h) (log ++ [⟨m, z.2⟩]) σ

open Classical in
/-- A width-k call consumes one round, regardless of its port layout. -/
@[expose] def batchStep (k : ℕ) (E : QReg) (e : A ≃ (lanes k) × E)
    (next : Payoff D (QReg.of ((lanes k) × E))) : Payoff D A :=
  fun mode t c h log ρ => if mode.stop h then 0 else
    let input := ((SubInstrument.relabel e).frame DB).post ρ ()
    let post := overlayPost inside setup h k E input
    let tail := next mode (t + 1) c h log post
    match mode with
    | .coverage | .full => tail
    | .charge => forsRoundCharge κ q s t k h input.matrix.trace.re + tail

/-- Evaluate a public computation, with no certificate of admissible histories as input. -/
@[expose] def evaluate (S : Finset Bytes) (p : Program B A) : Payoff D A :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := Payoff D)
    (fun U y mode _ _ h log ρ => match mode with
      | .coverage => if servedLoadGuard h then 0 else
          freshCoveredFinish D setup U (W := U) ⟨rfl, y, log⟩ h ρ.matrix
      | .full => freshCoveredFinish D setup U (W := U) ⟨rfl, y, log⟩ h ρ.matrix
      | .charge => 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun mode t c h log ρ => ∑' z, next (.up z) mode t c h log
          (((LocalSig.Interp.instruments o.val).frame DB).post ρ z)
      | .query (.inl k) E e =>
          batchStep inside setup κ q s k E e (next (.up ()))
      | .query (.inr m) W e =>
          signStep inside setup S m W e fun z => next (.up z)) p

/-- A ledger certificate for two observables evaluated on the same inputs. -/
abbrev Certified (Q t : ℕ) (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) (f : Payoff D A) :=
  LedgerRun inside setup scope κ q s A t Q c h ρ
    (f .coverage t c h log ρ) (f .charge t c h log ρ)

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
