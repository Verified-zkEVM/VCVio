/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceBatch

/-!
# Stopped parallel randomizer experiment

The direct oracle has the complete canonical graph and a framed randomizer
slice. The signing memo may depend on the tape. Before a signing digest could alias
the slice the experiment accepts with the full incoming trace. It also
accepts a terminal submission whose parsed nonce guesses the slice key.
-/

public section
open Quantum IPFunctor Matrix
open scoped ENNReal ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage
noncomputable section

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (memo : Bytes → Digest) (key : Digest) (test : Terminal D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- A malformed signature has no parsed randomizer. -/
@[expose] def submittedNonce (y : Game.Forgery) : Option Digest :=
  (Signature.fromBytes? y.signature).map Signature.randomizer

/-- A single independent key selects the same slice throughout the computation. -/
@[expose] def sliceRun (p : Program B A) :
    List HashOutput → Game.SigningLog → Matrix (A × DB) (A × DB) ℂ → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => List HashOutput → Game.SigningLog →
      Matrix (U × DB) (U × DB) ℂ → ℝ≥0∞)
    (fun U y h log ρ => if submittedNonce y = some key then ENNReal.ofReal ρ.trace.re
      else test U y (NonceCache.ofMemo memo) h log ρ)
    (fun _ cmd next => match cmd with
      | .prim o => fun h log ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame DB
          ∑' z, next (.up z) h log (op.branch z ρ)
      | .query (.inl k) E e => fun h log ρ =>
          let input := ((SubInstrument.relabel e).frame DB).branch () ρ
          next (.up ()) h log (MatrixMap.conj (sliceOp inside setup tape key k E) input)
      | .query (.inr m) E e => fun h log ρ =>
          if m.frame.map memo = some key then ENNReal.ofReal ρ.trace.re
          else
            let op := (compressedRuntime D DigestBits).run₂ .instruments
              (coveragePort D inside setup memo (.inr m) E e h)
            ∑' z : SigningResult, next (.up z.2) (referenceLedger Addr (.inr m) z h)
              (log ++ [⟨m, z.2⟩]) (op.branch z ρ)) p

private theorem stop_comparison {X : Type} [Fintype X] (p : Prop) [Decidable p]
    {f : Matrix X X ℂ → ℝ≥0∞} (hf : RootComparison f) :
    RootComparison (fun σ => if p then ENNReal.ofReal σ.trace.re else f σ) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact RootComparison.trace (T := LinearMap.id) MatrixMap.IsCP.id MatrixMap.IsTNI.id
  · simpa only [hp, ↓reduceIte] using hf

/-- Any suffix, including the two alias exits, is a valid continuation. -/
theorem sliceRun_comparison (valid : ∀ U y c h log, RootComparison (test U y c h log))
    (p : Program B A) (h : List HashOutput) (log : Game.SigningLog) :
    RootComparison (sliceRun inside setup tape memo key test p h log) := by
  induction p using QuantumComp.inductionOn generalizing h log with
  | pure A y =>
    exact stop_comparison (submittedNonce y = some key)
      (valid A y (NonceCache.ofMemo memo) h log)
  | primBind A o next ih =>
    exact RootComparison.instrument ((LocalSig.Interp.instruments o.val).frame DB)
      (fun z => ih z h log)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let pre := (SubInstrument.relabel e).frame DB
      let K := sliceOp inside setup tape key k E
      exact RootComparison.comp (T := pre.branch ())
        (f := fun σ => sliceRun inside setup tape memo key test (next ()) h log
          (MatrixMap.conj K σ))
        (RootComparison.comp (T := MatrixMap.conj K) (ih () h log)
          (MatrixMap.isCP_conj _) (sliceOp_tni inside setup tape key k E)) (pre.isCP_branch ())
        (fun _ hp => pre.trace_re_branch_apply_le () hp)
    | inr m =>
      have b := RootComparison.instrument ((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup memo (.inr m) E e h)) fun z : SigningResult =>
          ih z.2 (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
      exact stop_comparison (m.frame.map memo = some key) b

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
