/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Completing the deferred canonical signing tape

Conditionally on the current cache, unused signing frames can be filled
independently before executing any remaining coherent batches.
-/

public section
open Quantum IPFunctor Matrix OracleComp OracleSpec
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage NonceCache

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- A test can inspect the signing log and digest history without reading the private
nonce cache. In particular it cannot distinguish a deferred cache from a complete one. -/
@[expose] def Terminal.IgnoresCache (test : Terminal D) : Prop :=
  ∀ U y c c' h log, test U y c h log = test U y c' h log

/-- Completing the signing memo preserves the mean of any test that ignores the cache. -/
theorem graphRun_eq_completed_of_ignoresCache (test : Terminal D)
    (stable : Terminal.IgnoresCache test) (S : Finset Bytes) (p : Program B A)
    (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) (ρ : Matrix (A × DB) (A × DB) ℂ) :
    graphRun inside setup S .canonical test p c h log ρ =
      expectMass ($ᵗ (S → HashOutput)) fun t =>
        graphRun inside setup S .canonical test p
          (ofMemo (complete S c t)) h log ρ := by
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure A y =>
    exact (tsum_prEvent_mul_of_const_on_support _ (fun _ _ =>
      congrFun (stable A y _ c h log) ρ)).symm
  | primBind A o next ih =>
    let post := fun z => ((LocalSig.Interp.instruments o.val).frame DB).branch z ρ
    refine (tsum_congr (fun z => ih z c h log (post z))).trans ?_
    exact (expectMass_tsum _ _).symm
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      exact ih () c h log (MatrixMap.conj (fullOp inside setup k E)
        (((SubInstrument.relabel e).frame DB).branch () ρ))
    | inr m =>
      let after := fun z => referenceLedger Addr (.inr m) z h
      let post := fun memo z => ((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup memo (.inr m) E e h)).branch z ρ
      let g := fun memo future => ∑' z : SigningResult,
        graphRun inside setup S .canonical test (next z.2)
          (ofMemo future) (after z) (log ++ [⟨m, z.2⟩]) (post memo z)
      change withSigningNonce S c m.frame (fun c' => ∑' z : SigningResult,
        graphRun inside setup S .canonical test (next z.2)
          c' (after z) (log ++ [⟨m, z.2⟩]) (post (installed c') z)) = _
      calc
        _ = withSigningNonce S c m.frame (fun c' => expectMass ($ᵗ (S → HashOutput))
              (fun t => g (installed c') (complete S c' t))) := by
          apply congrArg (withSigningNonce S c m.frame)
          funext c'
          exact (tsum_congr (fun z : SigningResult => ih z.2 c' (after z)
            (log ++ [⟨m, z.2⟩]) (post (installed c') z))).trans (expectMass_tsum _ _).symm
        _ = _ := by
          rw [withSigningNonce_expectMass_complete S c m.frame g (by
            intro n n' future agree
            simp only [g, post, coveragePort_congr D inside setup (.inr m) E e h n n' agree])]
          apply congrArg (expectMass _)
          funext t
          exact (graphRun_memo_sign inside setup test S
            (complete S c t) m E e next h log ρ).symm

/-- Canonical coverage is unchanged by completing the signing memo in advance. -/
theorem graphRun_eq_completed (S : Finset Bytes) (p : Program B A) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) (ρ : Matrix (A × DB) (A × DB) ℂ) :
    graphRun inside setup S .canonical (coverageTest setup D) p c h log ρ =
      expectMass ($ᵗ (S → HashOutput)) fun t =>
        graphRun inside setup S .canonical (coverageTest setup D) p
          (ofMemo (complete S c t)) h log ρ :=
  graphRun_eq_completed_of_ignoresCache inside setup (coverageTest setup D)
    (fun _ _ _ _ _ _ => rfl) S p c h log ρ

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
