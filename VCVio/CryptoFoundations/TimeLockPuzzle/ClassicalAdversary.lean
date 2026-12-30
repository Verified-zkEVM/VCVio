/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.TimeLockPuzzle.QuantumClassical
import VCVio.OracleComp.EvalDist.Sum

/-!
# Classical two-phase adversaries in the quantum time-lock delay game

The embedding retains the classical preprocessing state and preserves the success probability
under both fixed and uniformly sampled tables.
-/

public section

open MeasureTheory OracleComp Quantum
open scoped ENNReal

namespace TimeLockPuzzle

variable {ι α : Type} {S : OracleSpec.{0, 0} ι}

/-- Serve each preprocessing query by a width-one batch. Private coins pass through. -/
@[expose, simps -isSimp]
def singletonBatchImpl (S : OracleSpec.{0, 0} ι) :
    QueryImpl (unifSpec + S) (OracleComp (unifSpec + S.batch)) where
  toFun
    | .inl n => liftM ((unifSpec + S.batch).query (.inl n))
    | .inr t => queryPoint t

/-- Sequentializing singleton batches recovers the original preprocessing program. -/
theorem simulateQ_unbatch_singletonBatchImpl (p : OracleComp (unifSpec + S) α) :
    simulateQ S.unbatch (simulateQ (singletonBatchImpl S) p) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
    simp only [ih]
    cases t with
    | inl n => simp [singletonBatchImpl]
    | inr t =>
      change (simulateQ S.unbatch (queryPoint t) >>= k) = _
      have h := simulateQ_add_batch_queryPoint
        (⟨fun n => liftM ((unifSpec + S).query (.inl n))⟩ :
          QueryImpl unifSpec (OracleComp (unifSpec + S)))
        (⟨fun x => liftM ((unifSpec + S).query (.inr x))⟩ :
          QueryImpl S (OracleComp (unifSpec + S))) t
      rw [show simulateQ S.unbatch (queryPoint t) = _ from h]

/-- Each preprocessing lookup consumes one point and one round. -/
theorem isOnlineQueryBound_singletonBatchImpl (p : OracleComp (unifSpec + S) α) {Q : ℕ}
    (hp : IsPreprocessingQueryBound p Q) :
    IsOnlineQueryBound (simulateQ (singletonBatchImpl S) p) (Q, Q) := by
  induction p using OracleComp.inductionOn generalizing Q with
  | pure a => exact isOnlineQueryBound_pure _ _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    obtain ⟨ht, hk⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).mp hp
    cases t with
    | inl n =>
      apply (isOnlineQueryBound_query_bind_inl_iff _ _ _).mpr
      exact fun u => ih u (by simpa using hk u)
    | inr t =>
      have hQ : 0 < Q := by simpa using ht
      have step := isOnlineQueryBound_bind (isOnlineQueryBound_queryPoint (free := unifSpec)
        (spec := S) t) (fun u => ih u (by simpa using hk u))
      have he : (1, 1) + (Q - 1, Q - 1) = (Q, Q) := by ext <;> simp <;> omega
      exact he ▸ step

variable {X Y Puzzle Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- Embed a classical delay adversary, carrying its preprocessing output to the online phase. -/
@[expose, reducible]
noncomputable def TwoPhaseAdversary.toQuantum
    (adv : TimeLockPuzzle.TwoPhaseAdversary unifSpec (X →ₒ Y) Puzzle Out) :
    Quantum.TimeLockPuzzle.TwoPhaseAdversary (qromBatchSpec X Y) Puzzle Out where
  initialReg := QReg.of Unit
  initialState := SubState.basis ()
  State := QuantumComp₂.Leaf (QReg.of Unit) adv.State
  preprocess := (simulateQ (singletonBatchImpl _) adv.preprocess).toQuantumBatch
  online _ state puzzle := by
    rcases state with ⟨rfl, s⟩
    exact (adv.online s puzzle).toQuantumBatch.forgetReg

/-- The online point budget also bounds the width of each individual batch. -/
theorem TwoPhaseAdversary.isQueryBound_toQuantum
    {adv : TimeLockPuzzle.TwoPhaseAdversary unifSpec (X →ₒ Y) Puzzle Out}
    {Q r q : ℕ} (h : adv.IsQueryBound Q (r, q)) :
    adv.toQuantum.IsQueryBound ⟨Q, Q, r, q, q⟩ := by
  have pre := isOnlineQueryBound_singletonBatchImpl _ h.1
  refine ⟨pre.isTotalQueryBound_toQuantumBatch, pre.isPointBound_toQuantumBatch, ?_⟩
  intro M state puzzle
  rcases state with ⟨rfl, s⟩
  have online := h.2 s puzzle
  have rounds := online.isTotalQueryBound_toQuantumBatch
  have points := online.isPointBound_toQuantumBatch
  change (adv.online s puzzle).toQuantumBatch.forgetReg.IsTotalQueryBound r ∧
    (adv.online s puzzle).toQuantumBatch.forgetReg.IsPointBound q ∧
    (adv.online s puzzle).toQuantumBatch.forgetReg.IsWidthBound q
  have hr : (adv.online s puzzle).toQuantumBatch.forgetReg.IsTotalQueryBound (r + 0) :=
    rounds.bind (fun _ _ => QuantumComp.isTotalQueryBound_pure _ _)
  have hp : (adv.online s puzzle).toQuantumBatch.forgetReg.IsPointBound (q + 0) :=
    points.bind (fun _ _ => QuantumComp.isPointBound_pure _ _)
  exact ⟨hr, hp, hp.isWidthBound⟩

variable (adv : TimeLockPuzzle.TwoPhaseAdversary unifSpec (X →ₒ Y) Puzzle Out)

private abbrev phases (puzzle : Puzzle) :=
  simulateQ (singletonBatchImpl _) adv.preprocess >>= fun s => adv.online s puzzle

private theorem phases_program (puzzle : Puzzle) :
    (adv.toQuantum.preprocess.bind fun M state => adv.toQuantum.online M state puzzle) =
      (phases adv puzzle).toQuantumBatch.forgetReg := by
  have seq : (phases adv puzzle).toQuantumBatch =
      ((simulateQ (singletonBatchImpl _) adv.preprocess).toQuantumBatch.bind fun s =>
        (adv.online s puzzle).toQuantumBatch) := by
    exact simulateQ_bind _ _ _
  rw [seq, QuantumComp₂.forgetReg]
  change _ = (QuantumComp.bind _ _).bind _
  erw [QuantumComp.bind_assoc]
  apply congrArg (QuantumComp.bind _)
  funext M st
  rcases st with ⟨rfl, s⟩
  rfl

private theorem phases_fixed (H : X → Y) (puzzle : Puzzle) {β : Type} [MeasurableSpace β]
    (f : Out → β) :
    (parallelOracleRuntime H).evalDistMap .instruments
      (adv.toQuantum.preprocess.bind fun M st => adv.toQuantum.online M st puzzle)
      adv.toQuantum.initialState (fun out => f out.2) =
    𝒟[f <$> (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) adv.preprocess >>= fun s =>
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' (adv.online s puzzle))] := by
  rw [phases_program, QuantumRuntime.outcomeLawWith_forgetReg]
  change (parallelOracleRuntime H).evalDistMap _ (phases adv puzzle).toQuantumBatch
    (SubState.basis ()) (fun p => f ((QuantumComp₂.leafEquiv _ Out).symm p)) = _
  rw [← QuantumRuntime.evalDist₂_map_eq_evalDistMap]
  have mapq : (phases adv puzzle).toQuantumBatch.map f =
      (f <$> phases adv puzzle).toQuantumBatch := by
    exact (simulateQ_map (classicalBatchImpl (X := X) (Y := Y)) (phases adv puzzle) f).symm
  rw [mapq, evalDist_parallelOracleRuntime_toQuantumBatch, simulateQ_map]
  congr 2
  rw [phases, simulateQ_bind, ← QueryImpl.simulateQ_simulateQ_unbatch,
    simulateQ_unbatch_singletonBatchImpl]

private theorem fixed_gen (H : X → Y) {Key Secret : Type} [DecidableEq Key]
    (a : TimeLockPuzzle.TwoPhaseAdversary unifSpec (X →ₒ Y) Puzzle Key)
    (gen : OracleComp (unifSpec + (X →ₒ Y).batch) (Puzzle × Key × Secret))
    (solve : Puzzle → QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) (Option Key)) :
    Quantum.TimeLockPuzzle.delayAdvantage (parallelOracleRuntime H)
      (Quantum.TimeLockPuzzle.ofClassicalGenerator gen solve) a.toQuantum =
    Pr{let win ← (do
      let s ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) a.preprocess
      let z ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' gen
      let out ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' (a.online s z.1)
      return decide (out = z.2.1) : ProbComp Bool)}[win = true] := by
  rw [Quantum.TimeLockPuzzle.delayAdvantage_ofClassicalGenerator]
  have term (z : Puzzle × Key × Secret) :
      (parallelOracleRuntime H).evalDistMap .instruments
          (a.toQuantum.preprocess.bind fun M st => a.toQuantum.online M st z.1)
          a.toQuantum.initialState (fun out => out.2 = z.2.1) {True} = _ :=
    congrArg (fun μ : Measure Prop => μ {True})
      (phases_fixed a H z.1 (fun out => out = z.2.1))
  simp_rw [term]
  simp only [← prEvent_eq_evalDist_singleton, prEvent_map, eq_iff_iff, iff_true]
  simp only [OracleComp.prEvent_bind_eq_tsum, bind_pure_comp, prEvent_map, decide_eq_true_eq,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro s
  apply tsum_congr
  intro z
  ac_rfl

/-- The two delay experiments have the same success probability at each fixed table. -/
theorem delayAdvantage_toQuantum_fixed (H : X → Y) {Key : Type} [DecidableEq Key]
    (tlp : _root_.TimeLockPuzzle (X →ₒ Y) Puzzle Key)
    (a : TimeLockPuzzle.Adversary (X →ₒ Y) Puzzle Key) :
    Quantum.TimeLockPuzzle.delayAdvantage (parallelOracleRuntime H) tlp.toQuantum a.toQuantum =
      Pr{let win ←
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) (tlp.delayExperiment a)}[win = true] := by
  rw [show tlp.toQuantum = Quantum.TimeLockPuzzle.ofClassicalGenerator
    ((fun pk : Puzzle × Key => (pk.1, pk.2, ())) <$> tlp.gen)
    (fun z => (tlp.solve z).toQuantumBatch) from rfl, fixed_gen]
  simp only [TimeLockPuzzle.delayExperiment, simulateQ_bind, simulateQ_pure,
    simulateQ_map, map_bind, QueryImpl.simulateQ_simulateQ_unbatch]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

/-- Averaging over one shared table recovers the classical lazy random-oracle advantage. -/
theorem qromDelayAdvantage_toQuantum {Key : Type} [SampleableType Y] [DecidableEq Key]
    (tlp : _root_.TimeLockPuzzle (X →ₒ Y) Puzzle Key)
    (a : TimeLockPuzzle.Adversary (X →ₒ Y) Puzzle Key) :
    Quantum.TimeLockPuzzle.qromDelayAdvantage tlp.toQuantum a.toQuantum = tlp.delayAdvantage a := by
  rw [Quantum.TimeLockPuzzle.qromDelayAdvantage,
    Quantum.TimeLockPuzzle.sampledDelayAdvantage_eq_sum,
    TimeLockPuzzle.delayAdvantage_eq, ProbCompRuntime.rom_evalDist,
    evalDist_simulateQ_romImpl_run'_eq_completeTable, ← prEvent_eq_evalDist_singleton,
    prEvent_bind_eq_sum_fintype]
  simp only [delayAdvantage_toQuantum_fixed, completeTable_empty,
    SampleableType.prEvent_uniformSample_eq_singleton]

/-- A quantum delay-security bound applies to classical adversaries with the given phase budgets. -/
theorem delaySecure_of_qromDelaySecure {Key : Type} [SampleableType Y] [DecidableEq Key]
    (tlp : _root_.TimeLockPuzzle (X →ₒ Y) Puzzle Key) {Q r q : ℕ} {ε : ℝ≥0∞}
    (h : tlp.toQuantum.QROMDelaySecure ⟨Q, Q, r, q, q⟩ ε) : tlp.DelaySecure Q (r, q) ε := by
  intro a ha
  rw [← qromDelayAdvantage_toQuantum tlp a]
  exact h _ (TwoPhaseAdversary.isQueryBound_toQuantum ha)

end TimeLockPuzzle
