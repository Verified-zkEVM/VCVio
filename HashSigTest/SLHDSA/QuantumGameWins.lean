/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game

/-!
# Strong freshness in the quantum signature game

A deterministic test scheme accepts both submitted signatures on the same request. The game
gives probability zero to replaying the signer's reply and probability one to the other signature.
-/

public section

open Quantum OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

private def testRequest : Message := ⟨[], []⟩

/-- The fixture returns one fixed signature and accepts both submitted byte strings. -/
def freshnessTestScheme : Game.ExternalScheme FIPS205.Answer Unit Unit where
  keygen := pure ((), ())
  sign _ _ := pure (some [0])
  verify _ _ _ := pure true

/-- Ask for a signature and then submit the supplied bytes for the same request. -/
noncomputable def freshnessTestAdversary (signature : Bytes) : Adversary 0 Unit Unit where
  initial := SubState.basis ((⟨0, fun i => Fin.elim0 i⟩, Vector.replicate _ 0), ())
  main _ := .sign testRequest (fun _ => .finish ⟨testRequest, signature⟩)

private theorem experiment_freshnessTestAdversary (signature : Bytes) :
    experiment freshnessTestScheme (freshnessTestAdversary signature)
      (fun result => if Game.Wins result.1 then 1 else 0) =
        if signature = [0] then 0 else 1 := by
  simp [experiment, freshnessTestScheme, freshnessTestAdversary, countHashes_pure, observe_pure,
    Program.eval_sign, Program.eval, Game.countQueries,
    Game.Wins, Game.Fresh]

/-- Replaying the signer's exact reply has probability zero of winning. -/
theorem replayWinProbability :
    experiment freshnessTestScheme (freshnessTestAdversary [0])
      (fun result => if Game.Wins result.1 then 1 else 0) = 0 := by
  simpa using experiment_freshnessTestAdversary [0]

/-- A different verifying signature on the same request wins with probability one. -/
theorem freshWinProbability :
    experiment freshnessTestScheme (freshnessTestAdversary [1])
      (fun result => if Game.Wins result.1 then 1 else 0) = 1 := by
  simpa using experiment_freshnessTestAdversary [1]

-- One coherent query exceeds a zero direct-query budget.
example (forgery : Game.Forgery) :
    ¬ (Program.hash (.finish forgery) : Program 0 Unit).Within 0 0 := by
  simp [Program.Within]

end SLHDSA.SHAKE128s.QuantumGame
