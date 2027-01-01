/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Schemes.PointerChainPuzzle.QuantumCoupling.Scheme
import VCVio.Quantum.Foundations.Hybrid

/-!
# Key recovery at the pointer-chain deadline

The honest key derivation is a two-phase adversary with empty preprocessing.
Only the accumulator and mask share a round, so two slots suffice. At the key-receipt
round its success probability is one for each fixed oracle and hence in the QROM game.
-/

public section

open OracleSpec OracleComp Quantum MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PointerChainPuzzle.LeanSeal

variable {b n B : ℕ}

private abbrev WidthTwo (hB : hashInputBound b ≤ B) {α : Type}
    (oa : OracleComp (unifSpec + (typedSpec b n).batch) α) : Prop :=
  (simulateQ (windowRoundImpl hB) oa).toQuantumBatch.IsWidthBound 2

private theorem widthTwo_of_points {hB : hashInputBound b ≤ B} {α : Type}
    {oa : OracleComp (unifSpec + (typedSpec b n).batch) α} {r q : ℕ}
    (h : IsOnlineQueryBound oa (r, q)) (hq : q ≤ 2) : WidthTwo hB oa :=
  (isOnlineQueryBound_simulateQ_windowRoundImpl hB h).isPointBound_toQuantumBatch.isWidthBound.mono
    hq

private theorem widthTwo_bind {hB : hashInputBound b ≤ B} {α β : Type}
    {oa : OracleComp (unifSpec + (typedSpec b n).batch) α}
    {f : α → OracleComp (unifSpec + (typedSpec b n).batch) β}
    (h : WidthTwo hB oa) (hf : ∀ a, WidthTwo hB (f a)) : WidthTwo hB (oa >>= f) := by
  unfold WidthTwo
  rw [simulateQ_bind, toQuantumBatch, toQuantumAt, simulateQ_bind]
  apply QuantumComp.IsWidthBound.bind h
  rintro M ⟨rfl, a⟩
  exact hf a

/-- Every round of the honest derivation uses at most two raw hash points. -/
theorem isWidthBound_quantumWindowDerive {b n B : ℕ} (hB : hashInputBound b ≤ B)
    (m : ℕ) [NeZero n] (puzzle : Puzzle b n) :
    (quantumWindowDerive hB m puzzle).IsWidthBound 2 := by
  have point (t : TypedPoint b n) : WidthTwo hB (queryPoint t) :=
    widthTwo_of_points (isOnlineQueryBound_queryPoint t) (by decide)
  have steps (i : Fin n) (s : Bytes 32) (k : ℕ) :
      WidthTwo hB (stepsFrom puzzle.salt i k s) := by
    induction k generalizing s with
    | zero => exact widthTwo_of_points (isOnlineQueryBound_pure _ (0, 0)) (by decide)
    | succ k ih => exact widthTwo_bind (point _) ih
  have chain (i : Fin n) (x : Bytes b) :
      WidthTwo hB (runChain m (ctx b n m puzzle.salt) puzzle.salt i x) :=
    widthTwo_bind (point _) (fun s => steps i s m)
  have masked (r k : ℕ) (st : Bytes 32 × Bytes b) :
      WidthTwo hB (maskedChains m (ctx b n m) puzzle r k st) := by
    induction r generalizing k st with
    | zero => exact widthTwo_of_points (isOnlineQueryBound_pure _ (0, 0)) (by decide)
    | succ r ih =>
      rw [maskedChains]
      split
      · refine widthTwo_bind (chain _ _) fun y => widthTwo_bind ?_ fun am => ih _ _
        exact widthTwo_of_points (isOnlineQueryBound_queryRound₂ _ _) (by decide)
      · exact widthTwo_of_points (isOnlineQueryBound_pure _ (0, 0)) (by decide)
  change WidthTwo hB (PointerChainPuzzle.derive m (ctx b n m) id puzzle)
  exact widthTwo_bind (masked _ _ _) fun st => widthTwo_bind (chain _ _) fun y =>
    widthTwo_bind (point _) fun a => point _

/-- An adversary that takes the key from the last derivation call on the public puzzle. -/
@[expose]
noncomputable def keyRoundAdversary (hB : hashInputBound b ≤ B) (m : ℕ) [NeZero n] :
    WindowAdversary b n B :=
  Quantum.TimeLockPuzzle.TwoPhaseAdversary.withoutPreprocessing (QReg.of Unit) (SubState.basis ())
    fun puzzle => (quantumWindowDerive hB m puzzle).forgetReg

/-- The witness needs no preprocessing and finishes within the honest round and point budgets. -/
theorem isQueryBound_keyRoundAdversary (hB : hashInputBound b ≤ B) (m : ℕ) [NeZero n] :
    (keyRoundAdversary (n := n) hB m).IsQueryBound ⟨0, 0, keyRound n m, n * (m + 3), 2⟩ := by
  refine ⟨QuantumComp.isTotalQueryBound_pure _ _, QuantumComp.isPointBound_pure _ _, ?_⟩
  intro M state puzzle
  rcases state with ⟨rfl⟩
  exact ⟨(isTotalQueryBound_quantumWindowDerive hB m puzzle).bind
      (m := 0) (fun _ _ => QuantumComp.isTotalQueryBound_pure _ _),
    (isPointBound_quantumWindowDerive hB m puzzle).bind
      (m := 0) (fun _ _ => QuantumComp.isPointBound_pure _ _),
    (isWidthBound_quantumWindowDerive hB m puzzle).bind
      (fun _ _ => QuantumComp.isWidthBound_pure _ _)⟩

private theorem windowRecoveryAt_keyRoundAdversary (hB : hashInputBound b ≤ B) (m : ℕ)
    [NeZero n] (H : ByteArray.Bounded B → Bytes 32) (salt : Bytes 16) (xs : Fin n → Bytes b) :
    windowRecoveryAt (keyRoundAdversary hB m) H
      (genWith (extendWindowOracle H) m salt xs).1
      (genWith (extendWindowOracle H) m salt xs).2 = 1 := by
  let : MeasurableSpace (Bytes 32) := ⊤
  let pk := genWith (extendWindowOracle H) m salt xs
  let x := quantumWindowDerive hB m pk.1
  let f := fun k : Bytes 32 => k = pk.2
  change (parallelOracleRuntime H).evalDistMap .instruments x.forgetReg (SubState.basis ())
    (fun out => f out.2) {True} = 1
  rw [QuantumRuntime.outcomeLawWith_forgetReg]
  change (parallelOracleRuntime H).evalDistMap .instruments x (SubState.basis ())
    (fun p => f ((QuantumComp₂.leafEquiv _ _).symm p)) {True} = 1
  rw [← QuantumRuntime.evalDist₂_map_eq_evalDistMap]
  have hm : (parallelOracleRuntime H).evalDist₂ .instruments (x.map f) (SubState.basis ()) =
      ((parallelOracleRuntime H).evalDist₂ .instruments x (SubState.basis ())).map f := by
    rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map,
      SubInstrument.outcomeMeasure_map_eq_map Measurable.of_discrete]
    rfl
  rw [hm, evalDist_quantumWindowDerive_genWith hB H m ⊤ salt xs,
    Measure.map_dirac' Measurable.of_discrete]
  simp [f, pk]

/-- At every fixed oracle the witness recovers the key of an honestly generated puzzle. -/
theorem delayAdvantage_keyRoundAdversary (hB : hashInputBound b ≤ B) (m : ℕ) [NeZero n]
    (H : ByteArray.Bounded B → Bytes 32) :
    Quantum.TimeLockPuzzle.delayAdvantage (parallelOracleRuntime H)
      (quantumWindowScheme (n := n) hB m) (keyRoundAdversary hB m) = 1 := by
  let : MeasurableSpace (Bytes b) := ⊤
  rw [delayAdvantage_quantumWindowScheme_eq_lintegral ⊤]
  simp only [honestPuzzle_oracles, honestKey_oracles, windowRecoveryAt_keyRoundAdversary,
    lintegral_const, measure_univ, mul_one]

/-- Under the single shared random oracle, recovery at the key-receipt deadline succeeds surely. -/
theorem qromDelayAdvantage_keyRoundAdversary (hB : hashInputBound b ≤ B) (m : ℕ) [NeZero n] :
    Quantum.TimeLockPuzzle.qromDelayAdvantage (quantumWindowScheme (n := n) hB m)
      (keyRoundAdversary hB m) = 1 := by
  rw [Quantum.TimeLockPuzzle.qromDelayAdvantage,
    Quantum.TimeLockPuzzle.sampledDelayAdvantage_eq_sum]
  simpa only [delayAdvantage_keyRoundAdversary] using
    (Quantum.average_const (Ω := ByteArray.Bounded B → Bytes 32) 1)

end PointerChainPuzzle.LeanSeal
