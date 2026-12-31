/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.EncodingSimulation
public import HashSigTest.GXMSS.SplicedView
import all HashSig.GXMSS.Security.Interval.Reductions.EncodingSimulation
import all HashSigTest.GXMSS.SplicedView
import HashSig.GXMSS.Chain

/-!
# Active encoding records and all-request budget controls

Seven signing requests produce two eligible records, including one returned exhausted retry.
The recorded successful message and a distinct candidate message share a codeword. Sampling,
first-message history and the native encoding collision observation are retained explicitly.
-/

public section
namespace GXMSS.EncodingSimulationProbe
open GXMSS.IntervalMerkle GXMSS.Interval.Reductions GXMSS.Reductions GXMSS.SplicedViewProbe
open SyncSignatureAlg IncomparableEncoding OracleComp OracleSpec

/-- Epoch four exhausts; every message at every other epoch shares one incomparable word. -/
@[expose] def encoding : IncomparableEncoding Unit Bool Unit (Fin 8) 1 2 where
  code := {fun _ => 1}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)).elim
  encode := fun _ _ _ ep =>
    if ep = 4 then none else some (fun _ => 1)
  mem_code_of_encode_eq_some := by
    intro _ _ _ ep x hx
    split at hx <;> simp_all [eq_comm]

/-- Every issued request counts, including three repeats and two fresh inactive epochs. -/
theorem seven_requests : SigningQueryBound 7 adversary := by
  intro pk
  suffices ∀ a b c d e f g : Option (GXMSS.Signature Unit Bool 3 1),
      IsQueryBoundP (pure (3,
        a.isNone && b.isNone && c.isSome && d.isNone && e.isNone && f.isNone && g.isNone &&
          (c.map fun sig => sig.ots 0).getD false,
        c.getD (signature false)) :
        OracleComp
          (unifSpec + signingSpec (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1))
          (Forgery (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1)))
        (fun q => q.isRight = true) 0 by
    simpa [adversary, signingQuery] using this
  intro a b c d e f g
  exact isQueryBoundP_pure _ _ _

/-- Fewer than seven calls does not bound this program, despite its two eligible records. -/
theorem not_six_requests : ¬ SigningQueryBound 6 adversary := by
  let : Nonempty (GXMSS.PublicKey Unit Bool) := ⟨⟨false, ()⟩⟩
  simp [SigningQueryBound, adversary, signingQuery]

/-- The actual configured target problem keeps the admitted all-request budget. -/
theorem actual_capacity : (encodingTCRProblem hash encoding 7 1).numRecords = 7 := rfl

/-- The first active record succeeds and the second consumes its epoch with returned failure. -/
@[expose] def expectedRecords : TargetCollisionResistance.Transcript Bool Unit (Fin 8) 1 2 :=
  [⟨3, true, some ((fun _ => 1), ())⟩, ⟨4, false, none⟩]

/-- The ordinary complete signature uses the fixed source keys and their actual interval path. -/
@[expose] def successSignature : GXMSS.Signature Unit Bool 3 1 :=
  GXMSS.Interval.signatureOfWord hash middle
    (GXMSS.Interval.intervalKeys hash middle () starts fillers).2 3 ((fun _ => 1), ())

/-- All four first messages remain, including both inactive epochs and exhausted epoch four. -/
@[expose] def sourceHistory : History (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) :=
  let h₁ := Function.update emptyHistory 2 (some (false, none))
  let h₂ := Function.update h₁ 3 (some (true, some successSignature))
  let h₃ := Function.update h₂ 4 (some (false, none))
  Function.update h₃ 6 (some (true, none))

/-- The candidate's distinct message retains the exact successful signature and complete history. -/
@[expose] def sourceOutput : ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
    (GXMSS.Signature Unit Bool 3 1) :=
  ((GXMSS.Interval.intervalKeys hash middle () starts fillers).1,
    (3, false, successSignature), sourceHistory)

private theorem source_program :
    (simulateQ (intervalEncodingSourceImpl hash encoding 1 middle
      (GXMSS.Interval.intervalKeys hash middle () starts fillers).2)
      (adversary.forge (GXMSS.Interval.intervalKeys hash middle () starts fillers).1)).run
        (emptyHistory, []) = (do
          let _ ← ($ᵗ Unit : ProbComp Unit)
          let _ ← ($ᵗ Unit : ProbComp Unit)
          pure ((3, false, successSignature), (sourceHistory, expectedRecords))) := by
  have hots (i : Fin 1) : hash.chain () 3 i 0 1 (starts 3 i) = false := by
    simpa only [GXMSS.SplicedViewProbe.hash] using
      (hash.chain_succ () 3 i 0 0 (starts 3 i) (by decide))
  dsimp only [adversary, signingQuery, Forgery]
  simp only [run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure]
  dsimp only [StateT.run, StateT.bind, StateT.pure, intervalEncodingSourceImpl]
  simp [IncomparableEncoding.retry_one, IncomparableEncoding.attempt, encoding,
    emptyHistory, Function.update, NonemptyInterval.mem_def, middle,
    successSignature, sourceHistory, expectedRecords, GXMSS.Interval.intervalKeys,
    GXMSS.Interval.signatureOfWord, GXMSS.signatureOfWord, hots,
    map_eq_bind_pure_comp, bind_assoc]

/-- The actual source observation recognizes the distinct-message encoding collision. -/
private theorem source_collision :
    intervalEncodingCollision (w := 1) encoding middle sourceOutput = true := by
  simp [intervalEncodingCollision, sourceOutput, sourceHistory, successSignature,
    encoding, NonemptyInterval.mem_def, middle, Function.update,
    GXMSS.Interval.signatureOfWord, GXMSS.signatureOfWord, GXMSS.Interval.intervalKeys]

/-- The native target predicate accepts the successful first record and exact pair freshness. -/
theorem target_collision :
    TargetCollisionResistance.valid encoding () expectedRecords (false, (), 3) = true := by
  simp [TargetCollisionResistance.valid, TargetCollisionResistance.witnesses,
    expectedRecords, encoding]

/-- Both randomizers give the same word for the same message. -/
private def pairEncoding : IncomparableEncoding Unit Unit Bool (Fin 8) 1 2 where
  code := {fun _ => 1}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  encode := fun _ _ _ _ => some (fun _ => 1)
  mem_code_of_encode_eq_some := by
    intro _ _ _ _ x hx
    simpa using hx.symm

/-- Change either the encoded input's randomizer or the one-time signature at epoch three. -/
private noncomputable def collisionAtThree (randomizer ots : Bool) : Bool :=
  let signed : GXMSS.Signature Bool Bool 3 1 := ⟨false, fun _ => false, fun _ => false⟩
  let candidate := {signed with randomizer := randomizer, ots := fun _ => ots}
  let history := Function.update emptyHistory (3 : Fin 8) (some ((), some signed))
  intervalEncodingCollision (w := 1) pairEncoding middle (⟨false, ()⟩, (3, (), candidate), history)

/-- Changing only the randomizer hits the signed word at the same epoch. -/
example : collisionAtThree true false = true := by decide

/-- Replaying the recorded pair loses, even with a different one-time signature. -/
example : collisionAtThree false false = false ∧ collisionAtThree false true = false := by decide

end GXMSS.EncodingSimulationProbe
