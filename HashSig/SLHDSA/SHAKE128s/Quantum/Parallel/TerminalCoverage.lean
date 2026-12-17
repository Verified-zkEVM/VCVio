/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalRun
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsBalance
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Fresh coverage as a terminal graph test

The test reads the forged digest in the retained compressed database.
The projected graph run agrees exactly with the unstopped coverage
interpreter, including its convention for zero-mass signing branches.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- The final digest read uses the actual signing log to recover the randomizers. -/
@[expose] noncomputable def coverageTest (D : Finset Bytes) : Terminal D :=
  fun U y _ h log => freshCoveredFinish D setup U (W := U) ⟨rfl, y, log⟩ h

/-- The compiled fresh-coverage test is a trace-decreasing quantum effect. -/
theorem coverageTest_comparison (U : QReg) (y : Game.Forgery) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) :
    RootComparison (coverageTest setup D U y c h log) := by
  let op := (compressedRuntime D DigestBits).run₂ .instruments
    (loggedCoverageFinish D setup U (W := U) ⟨rfl, y, log⟩ h)
  exact RootComparison.trace (op.isCP_branch true) fun _ hp => op.trace_re_branch_apply_le true hp

/-- The projected terminal run computes the unstopped coverage mass at any history. -/
theorem graphRun_projected_eq (S : Finset Bytes) (p : Program B A) (t : ℕ)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog) (ρ : SubState (A × DB)) :
    graphRun inside setup S .projected (coverageTest setup D) p c h log ρ.matrix =
      evaluate inside setup 0 0 0 S p .full t c h log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing t c h log with
  | pure => rfl
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    exact tsum_congr fun z => ih z t c h log (op.post ρ z)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let cont := evaluate inside setup 0 0 0 S (next ())
      have b := ih () (t + 1) c h log (overlayPost inside setup h k E input)
      erw [overlayPost_eq_conj inside setup h k E input] at b
      change _ = batchStep inside setup 0 0 0 k E e cont .full t c h log ρ
      unfold batchStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      erw [ite_eq_right Bool.false_ne_true]
      refine b.trans ?_
      apply congrArg (cont .full (t + 1) c h log)
      exact congrArg (overlayPost inside setup h k E) (relabel_post_eq e ρ)
    | inr m =>
      let cont := fun z => evaluate inside setup 0 0 0 S (next z)
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' z => deferredPortPost inside setup (.inr m) E e c' h ρ z
      let f := fun z => graphRun inside setup S .projected (coverageTest setup D) (next z)
      change (withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
        f z.2 c' (hist z) (log ++ [⟨m, z.2⟩]) (post c' z).matrix) =
        signStep inside setup S m E e cont .full t c h log ρ
      unfold signStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      erw [ite_eq_right Bool.false_ne_true]
      refine congrArg (withSigningNonce S c m.frame) (funext fun c' => ?_)
      refine tsum_congr fun z => ?_
      have b := ih z.2 t c' (hist z) (log ++ [⟨m, z.2⟩]) (post c' z)
      refine b.trans ?_
      split
      · rename_i hz
        have tr := full_le_trace inside setup S (next z.2) t c' (hist z)
          (log ++ [⟨m, z.2⟩]) (post c' z)
        erw [show (post c' z).matrix = 0 from hz, Matrix.trace_zero,
          Complex.zero_re, ENNReal.ofReal_zero] at tr
        exact le_antisymm tr zero_le
      · rfl

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
