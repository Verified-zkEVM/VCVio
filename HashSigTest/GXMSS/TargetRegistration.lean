/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Reductions.TargetRegistration.Chains
public import HashSig.GXMSS.Security.Reductions.TargetRegistration.Tweaks
public import HashSigTest.GXMSS.Chain
public import HashSigTest.GXMSS.MerkleWitnesses

/-!
# Hash inputs of key generation as targets

The tree tweaks of small trees in order, including subtrees past the last leaf and taller than the
tree; the chain steps of two epochs as queries of `endpointsProgram`, with three steps per chain
and with two chains per epoch; and the target cap of `merkleTcrProblem` against the lengths of the
two lists.
-/

public section
namespace GXMSS.TargetRegistrationProbe
open GXMSS.Reductions GXMSS.MerkleWitnessProbe GXMSS.ChainProbe
open OracleComp OracleSpec TweakableHash

/-- The tree tweaks of the complete tree of height two: the two leaves of each half before its
node, the left half before the right, and the root last. -/
example : merkleTweaks (witnessInstance 2 1) 2 0 =
    [.inr (0, 0), .inr (0, 1), .inr (1, 0), .inr (0, 2), .inr (0, 3), .inr (1, 1),
      .inr (2, 0)] := by
  decide

/-- A subtree whose leaves lie past the last leaf has no leaf tweak. -/
example : merkleTweaks (witnessInstance 2 1) 0 4 = [] := by decide

/-- A subtree of height two over a tree of height one: the whole tree, and no tweak at level two
or for the half past the last leaf. -/
example : merkleTweaks (witnessInstance 1 1) 2 0 = [.inr (0, 0), .inr (0, 1), .inr (1, 0)] := by
  decide

/-- The complete tree of height two reaches the bound of `length_merkleTweaks_le`. -/
example : (merkleTweaks (witnessInstance 2 1) 2 0).length = 2 ^ (2 + 1) - 1 := by decide

/-- Two epochs with three chain steps each: the steps of one chain in order, each hashing the
previous digest, and the first epoch before the second. -/
example :
    (runLog ((witnessInstance 1 2).thf.evalImpl ())
      (endpointsProgram (witnessInstance 1 2) fun e _ => if e = 0 then 8 else 20)).map (·.1) =
      [(.inl (0, 0, 0), .inl 8), (.inl (0, 0, 1), .inl 5), (.inl (0, 0, 2), .inl 4),
        (.inl (1, 0, 0), .inl 20), (.inl (1, 0, 1), .inl 11), (.inl (1, 0, 2), .inl 7)] := by
  rw [runLog_endpointsProgram]
  decide

/-- The same program returns the two endpoints. -/
example :
    evalWithAnswerFn ((witnessInstance 1 2).thf.evalImpl ())
      (endpointsProgram (witnessInstance 1 2) fun e _ => if e = 0 then 8 else 20) =
      fun e _ => if e = 0 then 5 else 6 := by
  rw [evalWithAnswerFn_endpointsProgram]
  funext e i
  fin_cases e <;> fin_cases i <;> decide

/-- Two chains per epoch: the chains of the first epoch, by label, before those of the second. -/
example : (endpointTargets (traceInstance₂ 1 1) () fun _ _ => []).map Prod.fst =
    [.inl (0, 0, 0), .inl (0, 1, 0), .inl (1, 0, 0), .inl (1, 1, 0)] := by
  decide

/-- The cap of `merkleTcrProblem` is the number of chain steps and tree tweaks of the complete tree:
at height one with two chains of three steps per epoch, twelve and three. -/
example : (endpointTargets (traceInstance₂ 1 2) () fun _ _ => []).length +
    (merkleTweaks (traceInstance₂ 1 2) 1 0).length =
      (merkleTcrProblem (traceInstance₂ 1 2)).numTargets := by
  decide

end GXMSS.TargetRegistrationProbe
