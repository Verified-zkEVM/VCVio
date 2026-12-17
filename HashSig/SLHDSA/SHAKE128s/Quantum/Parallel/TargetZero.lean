/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierLeaf
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierLeaf
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Structural target test on exceptional public prefixes

The structural test rejects on the whole exceptional fibre, including
histories with adaptive signing calls.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- The public prefix exception is already accounted for by the hidden-read bound. -/
theorem projectedTarget_zero (setup : Setup)
    (bad : HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (S : Finset Bytes) (p : Program B A)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog) (ρ : SubState (A × DB)) :
    graphRun inside setup S .projected (projectedTarget setup D)
      p c h log ρ.matrix = 0 := by
  classical
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure A y =>
    change projectedTarget setup D A y c h log ρ.matrix = 0
    unfold projectedTarget
    rw [read_sum]
    simp [rowPredicate, bad]
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    exact (tsum_congr fun z => ih z c h log (op.post ρ z)).trans tsum_zero
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      have b := ih () c h log (overlayPost inside setup h k E input)
      erw [overlayPost_eq_conj inside setup h k E input] at b
      exact b
    | inr m =>
      let cost := fun c' => ∑' z : SigningResult,
        graphRun inside setup S .projected (projectedTarget setup D) (next z.2) c'
          (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
          (deferredPortPost inside setup (.inr m) E e c' h ρ z).matrix
      change withSigningNonce S c m.frame cost = 0
      rw [show cost = fun _ => 0 from funext fun c' => (tsum_congr fun z : SigningResult =>
        ih z.2 c' (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
           (deferredPortPost inside setup (.inr m) E e c' h ρ z)).trans tsum_zero,
        withSigningNonce_const]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
