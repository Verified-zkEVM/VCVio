/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SerialSteps
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Signer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Observer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Transport

/-!
# Serial and singleton-batch winning mass

On each canonical table the compiled program has the same strong-forgery
mass as the serial adversary. Classical blocks preserve the signing log
through private random draws, hash reads and signing requests.
-/

public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire.Serial
open QuantumGame.Runtime

variable {B : ℕ} {A E : QReg} (setup : Setup) (base : Bytes → HashOutput)
local notation "H" => full setup base

private theorem stockRun_coin (n : ℕ) (k : Fin (n + 1) → Program B A)
    (log : Game.SigningLog) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    stockRun setup base (step (A := A) (SubInstrument.uniform (Fin (n + 1)) A) k) log ρ =
      ∑' i, Pr{let x ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[x = i] *
        stockRun setup base (k i) log ρ := by
  rw [stockRun_step]
  refine tsum_congr fun i => ?_
  have coin : ((SubInstrument.uniform (Fin (n + 1)) A).frame Unit).branch i ρ =
      (((Fintype.card (Fin (n + 1)) : ℝ)⁻¹ : ℝ) : ℂ) • ρ := by
    rw [DSubInstrument.branch_frame_apply]
    ext x y
    simp [SubInstrument.branch_uniform_apply]
  have hp : Pr{let x ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[x = i] =
      (Fintype.card (Fin (n + 1)) : ℝ≥0∞)⁻¹ := by
    simpa [Finset.filter_eq'] using
      (prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun x ↦ x = i))
  rw [coin, stockRun_smul _ _ _ _ _ _ (by positivity), hp,
    ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

attribute [local irreducible] FIPS205.scheme

private theorem stockRun_block {α : Type}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α)
    (fits : QuantumGame.Fits B p) (next : α → Program B A) (log : Game.SigningLog)
    (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    stockRun setup base (block p fits next) log ρ =
      ∑' z, Pr{let y ← (simulateQ (wireReads H)
        (Game.runPhase FIPS205.scheme (Bridge.skMap setup.sk) p log))}[y = z] *
          stockRun setup base (next z.1.1) z.2 ρ := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure a =>
    rw [Game.runPhase_pure, simulateQ_pure, tsum_prEvent_pure_mul]
    rfl
  | query_bind i k ih =>
    have hall := (allQueriesSatisfy_query_bind_iff ..).mp fits
    rcases i with (n | raw) | m
    · have hq : simulateQ (wireReads H) (query (spec := Game.World FIPS205.Answer) (.inl n)) =
          (liftM (unifSpec.query n) : ProbComp _) := rfl
      rw [Game.runPhase_query_bind_world, simulateQ_bind, hq, tsum_prEvent_bind_mul]
      refine (stockRun_coin setup base n (fun i => block (k i) (hall.2 i) next) log ρ).trans ?_
      apply tsum_congr
      intro i
      simp only [simulateQ_bind, simulateQ_pure, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul]
      exact congrArg (_ * ·) (ih i _ _)
    · have hq : simulateQ (wireReads H) (query (spec := Game.World FIPS205.Answer) (.inr raw)) =
          pure (Bridge.answerEquiv (H raw)) := rfl
      let a := (QuantumGame.Address.exists_bytes (B := B) raw hall.1).choose
      have ha : a.bytes = raw := (QuantumGame.Address.exists_bytes (B := B) raw hall.1).choose_spec
      refine (stockRun_read setup base a (fun i => block (k i) (hall.2 i) next) log ρ).trans ?_
      simp only [ha, Game.runPhase_query_bind_world, simulateQ_bind, hq, simulateQ_pure,
        pure_bind, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul]
      exact ih _ _ _
    · have hq : simulateQ (wireReads H) (FIPS205.scheme.sign (Bridge.skMap setup.sk) m) =
          pure (stockReply setup base m).2 :=
        wireSign_full_eq_assemble setup base (stockMemo setup base) m (fun _ => rfl)
      refine (stockRun_sign setup base m (fun i => block (k i) (hall.2 i) next) log ρ).trans ?_
      simp only [Game.runPhase_query_bind_sign, simulateQ_bind, hq, simulateQ_pure, pure_bind,
        tsum_prEvent_bind_mul, tsum_prEvent_pure_mul]
      exact ih _ _ _

private theorem stockRun_observe (E : QReg) (p : QuantumGame.Program B E)
    (log : Game.SigningLog) (ρ : SubState (QuantumGame.Workspace B E × Unit)) :
    let R := fullWireRuntime (B := B) H (stockReply setup base)
    stockRun setup base (compile E p) log ρ.matrix =
      observeResult (R.run₂ .instruments
        (fixedWireAdversary FIPS205.scheme (Bridge.skMap setup.sk) H p log))
        ρ (accept H setup.pk) := by
  classical
  dsimp only
  let R := fullWireRuntime (B := B) H (stockReply setup base)
  induction p generalizing log ρ with
  | finish g =>
    simp only [fixedWireAdversary, run_pure, observe_pure']
    change (if Game.Fresh log g ∧ HiddenVerifier.wireVerifyResult (QueryCache.ofFn (some ∘ H))
      setup.pk g.message g.signature = true then ENNReal.ofReal ρ.matrix.trace.re else 0) = _
    simp [accept, and_comm]
  | block calls fits next ih =>
    simp only [compile, stockRun_block, fixedWireAdversary, run_bind]
    erw [observe_coin_bind (W := QReg.of (QuantumGame.Workspace B E)) R]
    exact tsum_congr fun z => congrArg (_ * ·) (ih z.1.1 z.2 ρ)
  | hash next ih =>
    simp only [stockRun_hash, fixedWireAdversary, run_bind, QuantumRuntime.run₂_act,
      SubInstrument.bind_pure, observe_bind', tsum_fintype, Fintype.sum_unique]
    rw [← ih, DSubInstrument.matrix_post]
  | act op next ih =>
    simp only [compile, stockRun_step, fixedWireAdversary, run_bind, QuantumRuntime.run₂_act,
      SubInstrument.bind_pure, observe_bind']
    refine tsum_congr fun z => ?_
    rw [← ih, DSubInstrument.matrix_post]

/-- Serial and parallel programs have the same acceptance mass at every canonical table,
without work, depth or signing caps. -/
theorem stockRun_compile (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) :
    stockRun setup base (compile E (a.main (Bridge.pkMap setup.pk))) []
      (a.initial.prod (SubState.basis ())).matrix = fullWireWinMass a setup base := by
  rw [fullWireWinMass_eq_observe]
  exact stockRun_observe setup base E _ [] (a.initial.prod (SubState.basis ()))

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire.Serial
