/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
import all HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
import all HashSig.GXMSS.Chain
import all HashSig.GXMSS.Scheme
import HashSig.GXMSS.Security.Interval.Auxiliary.Interaction

/-!
# Registered chain collision orientation controls

The first chain step is the identity and later steps return false. Honest and forged paths can
therefore differ at the designated cut and merge at the next registered target. The tests retain
the actual encoding, complete signature history and honest-first native target orientation.
-/

public section
namespace GXMSS.ChainCollisionProbe
open GXMSS.Reductions GXMSS.Interval.Reductions.Chain GXMSS.IntervalMerkle
open IncomparableEncoding OracleComp OracleSpec SyncSignatureAlg TweakableHash

/-- Identity at the first chain step and a constant hash at every later step. -/
@[expose] def hash : HashInstance Unit ((Fin 1 × Fin 2 × Fin 3) ⊕ (Fin 1 × Fin 1))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 2 → Bool))) Bool 0 2 2 where
  thf := ⟨pure (), fun _ tweak input => match tweak, input with
    | .inl (_, _, position), .inl x => if position.val = 0 then x else false
    | _, _ => false⟩
  digestInput := ⟨Sum.inl, Sum.inl_injective⟩
  pairInput := ⟨fun pair => Sum.inr (Sum.inl pair),
    Function.Injective.comp Sum.inr_injective Sum.inl_injective⟩
  vectorInput := ⟨fun vector => Sum.inr (Sum.inr vector),
    Function.Injective.comp Sum.inr_injective Sum.inr_injective⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)

private def honestWord : Codeword 2 4 := fun i => if i = 0 then 1 else 0

private def forgedWord : Codeword 2 4 := fun i => if i = 0 then 0 else 1

private def encoding {R : Type} : IncomparableEncoding Unit Bool R (Fin 1) 2 4 where
  code := {honestWord, forgedWord}
  incomparable := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · rcases hy with rfl | rfl
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
      · exact (hne rfl).elim
  encode := fun _ msg _ _ => if msg then some honestWord else some forgedWord
  mem_code_of_encode_eq_some := by
    intro _ msg _ _ word h
    cases msg <;> simp_all [eq_comm]

private def whole : NonemptyInterval (Fin (2 ^ 0)) := ⟨(0, 0), by decide⟩

/-- Two independently chosen start cells for the single epoch. -/
@[expose] def starts (a b : Bool) (_ : Fin 1) (i : Fin 2) : Bool :=
  if i = 0 then a else b

private def fillers : Fillers whole Bool := fun _ => false

private def honest (a b : Bool) : GXMSS.Signature Unit Bool 0 2 :=
  GXMSS.Interval.signatureOfWord hash whole
    (GXMSS.Interval.intervalKeys hash whole () (starts a b) fillers).2 0 (honestWord, ())

private def flip (sig : GXMSS.Signature Unit Bool 0 2) : GXMSS.Signature Unit Bool 0 2 :=
  { sig with ots := fun i => if i = 0 then !sig.ots 0 else sig.ots 1 }

private def source (a b msg changeOTS : Bool) :
    ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 1) Bool (GXMSS.Signature Unit Bool 0 2) :=
  let (pk, _) := GXMSS.Interval.intervalKeys hash whole () (starts a b) fillers
  (pk, (0, msg, if changeOTS then flip (honest a b) else honest a b),
    Function.update emptyHistory 0 (some (true, some (honest a b))))

/-- All six positive targets fit within the original eight-target chain capacity. -/
theorem registered_capacity :
    (endpointTargets hash () (starts false false)).length = 6 ∧
      (chainTCRProblem hash).numTargets = 8 := by
  rw [length_endpointTargets]
  exact ⟨rfl, rfl⟩

/-- Equal message and randomizer retain the unequal OTS collision at target one. -/
private theorem same_message_candidate (a b : Bool) :
    firstChainCandidate hash encoding (endpointTargets hash () (starts a b)) false ()
      (source a b true true) =
      (1, Sum.inl (!a)) := by
  cases a <;> cases b <;> decide

/-- The same-message witness also wins with its honest input registered first. -/
private theorem same_message_wins (a b : Bool) :
    SM_DT_TCR_IsCollision (chainTCRProblem hash) () (endpointTargets hash () (starts a b))
      (firstChainCandidate hash encoding (endpointTargets hash () (starts a b)) false ()
      (source a b true true)) = true := by
  cases a <;> cases b <;> decide

/-- The designated cut is non-aligned, and the merge is at registered target one. -/
private theorem cut_candidate (a b : Bool) :
    secondChainCandidate hash encoding (endpointTargets hash () (starts a b)) false ()
      (source a b false true) =
      (1, Sum.inl (!a)) := by
  cases a <;> cases b <;> decide

/-- The exact registered honest-first target accepts the different forged input. -/
private theorem cut_wins (a b : Bool) :
    SM_DT_TCR_IsCollision (chainTCRProblem hash) () (endpointTargets hash () (starts a b))
      (secondChainCandidate hash encoding (endpointTargets hash () (starts a b)) false ()
      (source a b false true)) = true := by
  cases a <;> cases b <;> decide

/-- On the other message, the same-payload candidate loses, but the cut candidate wins
at the second registered input. Replaying the original signature wins with neither candidate. -/
private theorem combined_candidate_branches (a b msg changed : Bool) :
    let targets := endpointTargets hash () (starts a b)
    let out := source a b msg changed
    let wins := SM_DT_TCR_IsCollision (chainTCRProblem hash) () targets
    (wins (firstChainCandidate hash encoding targets false () out),
      wins (secondChainCandidate hash encoding targets false () out),
      wins (combinedChainCandidate hash encoding targets false () out)) =
      (msg && changed, !msg && changed, changed) := by
  cases a <;> cases b <;> cases msg <;> cases changed <;> decide

/-- At index one the registered input is the honest chain value. -/
private theorem target_orientation (a b : Bool) :
    (endpointTargets hash () (starts a b))[1]? =
      some (hash.chainTweak (0, 0, ⟨1, by decide⟩), hash.digestInput a) := by
  cases a <;> cases b <;> decide

private def adversary (msg changeOTS : Bool) :
    UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 1) Bool
    (GXMSS.Signature Unit Bool 0 2) where
  forge _ := do
    let sig ← (unifSpec + signingSpec (Fin 1) Bool (GXMSS.Signature Unit Bool 0 2)).query
      (.inr (0, true))
    let answer := sig.getD ⟨(), fun _ => false, fun _ => false⟩
    pure (0, msg, if changeOTS then flip answer else answer)

/-- The constructed full collision witness is the actual one-request signing view. -/
private theorem actual_source (a b msg changeOTS : Bool) :
    GXMSS.Interval.viewFromKeys hash encoding 1 whole (adversary msg changeOTS) ()
        (starts a b) fillers =
      (do
        let _ ← ($ᵗ Unit : ProbComp Unit)
        pure (source a b msg changeOTS)) := by
  cases a <;> cases b <;>
    dsimp only [GXMSS.Interval.viewFromKeys, SyncSignatureAlg.interactionWithKeys, adversary,
      Forgery, ExperimentResult] <;>
    simp only [runWithSigningOracle, runWithSigningKernel,
      run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure] <;>
    dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle] <;>
    simp [GXMSS.Interval.intervalScheme, GXMSS.Interval.intervalSign,
      IncomparableEncoding.retry_one, IncomparableEncoding.attempt, encoding, emptyHistory,
      record, NonemptyInterval.mem_def, whole, source, honest, flip,
      GXMSS.Interval.intervalKeys, map_eq_bind_pure_comp, bind_assoc] <;> rfl

/-- Altering the signed OTS vector triggers the same-payload branch on the signed message
and the cut branch on the other message. Exact replay triggers neither. -/
private theorem collision_branches (a b msg changeOTS : Bool) :
    let sk := (GXMSS.Interval.intervalKeys hash whole () (starts a b) fillers).2
    (fun out => (sameMessageRandomizerChainCollisionEvent hash encoding 1 whole sk out,
      chainCutCollisionEvent hash encoding 1 whole sk out)) <$>
        GXMSS.Interval.viewFromKeys hash encoding 1 whole (adversary msg changeOTS) ()
          (starts a b) fillers = (do
      let _ ← ($ᵗ Unit : ProbComp Unit)
      pure (msg && changeOTS, !msg && changeOTS)) := by
  dsimp only
  rw [actual_source, map_bind]
  apply bind_congr
  intro _
  rw [map_pure]
  apply congrArg pure
  cases a <;> cases b <;> cases msg <;> cases changeOTS <;> decide

/-- Equal codewords for one message with two different randomizers trigger the encoding
collision even when the forged OTS vector differs from the signed vector. -/
private theorem changed_randomizer (a b : Bool) :
    let (pk, sk) := GXMSS.Interval.intervalKeys hash whole () (starts a b) fillers
    let signed := GXMSS.Interval.signatureOfWord hash whole sk 0 (honestWord, false)
    let altered := { signed with
      randomizer := true
      ots := fun i => if i = 0 then Bool.not (signed.ots 0) else signed.ots 1 }
    let out : ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 1) Bool
        (GXMSS.Signature Bool Bool 0 2) :=
      (pk, (0, true, altered), Function.update emptyHistory 0 (some (true, some signed)))
    GXMSS.Interval.Unforgeability.activeMatchingEvent hash encoding 1 whole sk out = true ∧
      GXMSS.Interval.Reductions.intervalEncodingCollision (w := 2) encoding whole out = true ∧
      sameMessageRandomizerChainCollisionEvent hash encoding 1 whole sk out = false ∧
      chainCutCollisionEvent hash encoding 1 whole sk out = false := by
  cases a <;> cases b <;> decide

private def constantHash :=
  { hash with thf := ⟨pure (), fun _ _ _ => false⟩ }

private def noQueries : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 1) Bool
    (GXMSS.Signature Unit Bool 0 2) where
  forge _ := pure (0, true, ⟨(), fun _ => false, fun _ => false⟩)

private noncomputable def fallbackProgram : ProbComp Bool := do
  let fallback ← ($ᵗ Bool)
  let starts ← GXMSS.sampleStarts Bool 0 2
  let _ ← sampleFillers whole Bool
  pure (decide (fallback ≠ starts 0 0))

private theorem noQueries_run (pk : GXMSS.PublicKey Unit Bool)
    (sk : GXMSS.Interval.IntervalSecretKey Unit Bool 0 2 whole) :
      (GXMSS.Interval.intervalScheme constantHash encoding 1 whole).interactionWithKeys noQueries
          pk sk =
        pure (pk, (0, true, ⟨(), fun _ => false, fun _ => false⟩), emptyHistory) := by
  simp only [interactionWithKeys, noQueries, Forgery, ExperimentResult, runWithSigningOracle,
    runWithSigningKernel, simulateQ_pure, StateT.run_pure, pure_bind]

/-- All three registered games return whether the fallback differs from the first start. -/
private theorem fallback_games :
    SM_DT_TCR_Experiment
        (sameMessageRandomizerChainTargetCollisionReduction constantHash encoding 1 whole noQueries)
      = fallbackProgram ∧
    SM_DT_TCR_Experiment (chainCutTargetCollisionReduction constantHash encoding 1 whole noQueries)
      = fallbackProgram ∧
    SM_DT_TCR_Experiment
        (combinedChainTargetCollisionReduction constantHash encoding 1 whole noQueries)
      = fallbackProgram := by
  have win (fallback : Bool) (starts : Fin 1 → Fin 2 → Bool) :
      SM_DT_TCR_IsCollision (chainTCRProblem constantHash) ()
        (endpointTargets constantHash () starts) (0, constantHash.digestInput fallback) =
        decide (fallback ≠ starts 0 0) := by
    change decide (Sum.inl fallback ≠ (Sum.inl (starts 0 0) :
      Bool ⊕ ((Bool × Bool) ⊕ (Fin 2 → Bool))) ∧ false = false) = _
    simp
  refine ⟨?_, ?_, ?_⟩ <;>
    unfold SM_DT_TCR_Experiment fallbackProgram <;>
    simp only [sameMessageRandomizerChainTargetCollisionReduction, chainCutTargetCollisionReduction,
      combinedChainTargetCollisionReduction, chainCollisionReduction, chainSetup_run, bind_assoc,
      pure_bind] <;>
    rw [show (chainTCRProblem constantHash).th.seedGen = pure () from rfl, pure_bind] <;>
    apply bind_congr <;> intro fallback <;> apply bind_congr <;> intro starts <;>
    apply bind_congr <;> intro fs <;>
    erw [noQueries_run, pure_bind] <;>
    apply congrArg pure <;>
    simp only [combinedChainCandidate, firstChainCandidate, secondChainCandidate, emptyHistory]
  case refine_1 => exact win fallback starts
  case refine_2 => exact win fallback starts
  let targets := endpointTargets constantHash () starts
  let candidate : ℕ × _ := (0, constantHash.digestInput fallback)
  let wins := SM_DT_TCR_IsCollision (chainTCRProblem constantHash) () targets
  change wins (if wins candidate then candidate else candidate) = _
  exact (congrArg wins (ite_self (c := wins candidate = true) candidate)).trans
    (win fallback starts)

private theorem fallback_mass : 𝒟[fallbackProgram] {true} = 1 / 2 := by
  let other : ProbComp Bool := do
    let starts ← GXMSS.sampleStarts Bool 0 2
    let _ ← sampleFillers whole Bool
    pure (!(starts 0 0))
  have h := ProbComp.evalDist_decide_eq_uniformBool_half (fun _ => other) rfl
  have bit (a b : Bool) : decide (a ≠ b) = decide (a = !b) := by
    cases a <;> cases b <;> rfl
  simpa only [other, fallbackProgram, bind_assoc, pure_bind, bit] using h

/-- Empty signing history makes both source collision branches impossible. The independent
fallback differs from the first registered input with probability one half. -/
private theorem empty_history_fallback :
    𝒟[sameMessageRandomizerChainCollisionExperiment constantHash encoding 1 whole noQueries]
        {true} = 0 ∧
    𝒟[chainCutCollisionExperiment constantHash encoding 1 whole noQueries] {true} = 0 ∧
    SM_DT_TCR_Advantage
        (sameMessageRandomizerChainTargetCollisionReduction constantHash encoding 1 whole noQueries)
      = 1 / 2 ∧
    SM_DT_TCR_Advantage (chainCutTargetCollisionReduction constantHash encoding 1 whole noQueries)
      = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_3 => rw [SM_DT_TCR_Advantage, fallback_games.1, fallback_mass]
  case refine_4 => rw [SM_DT_TCR_Advantage, fallback_games.2.1, fallback_mass]
  all_goals
    simp only [sameMessageRandomizerChainCollisionExperiment, chainCutCollisionExperiment,
      ← prEvent_eq_evalDist_singleton, prEvent_map]
    apply prEvent_eq_zero_of_forall_mem_support
    intro p hp
    rw [GXMSS.Interval.interactionWithSecretKey_eq_viewFromKeys] at hp
    simp only [mem_support_bind_iff, GXMSS.Interval.viewFromKeys, noQueries_run] at hp
    obtain ⟨pp, _, starts, _, fs, _, hp⟩ := hp
    erw [pure_bind, mem_support_pure_iff] at hp
    subst p
    simp [sameMessageRandomizerChainCollisionEvent, chainCutCollisionEvent, emptyHistory]

/-- The same successful fallback is charged once by the combined adversary and twice separately. -/
private theorem strict_collision_saving :
    SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction constantHash encoding 1 whole
      noQueries) <
    SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction constantHash encoding
      1 whole noQueries) +
    SM_DT_TCR_Advantage
      (chainCutTargetCollisionReduction constantHash encoding 1 whole noQueries) := by
  rw [empty_history_fallback.2.2.1, empty_history_fallback.2.2.2, SM_DT_TCR_Advantage,
    fallback_games.2.2, fallback_mass]
  exact ENNReal.lt_add_right (by norm_num) (by norm_num)

end GXMSS.ChainCollisionProbe
