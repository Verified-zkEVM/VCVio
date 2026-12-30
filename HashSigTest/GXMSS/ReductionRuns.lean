/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
public import HashSigTest.GXMSS.ActiveSecurity
public import HashSigTest.GXMSS.EncodingSimulation
import all HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
import all HashSig.GXMSS.Security.Interval.Reductions.MerkleCollision
import all HashSig.GXMSS.Security.Reductions.TargetRegistration.Chains
import all HashSigTest.GXMSS.ActiveSecurity
import all HashSigTest.GXMSS.ChainCollision
import all HashSigTest.GXMSS.EncodingSimulation

/-!
# Runs of the generalized XMSS reductions

Each theorem plays the game of one or more reductions with the uniform draws taken from a list, and
evaluates the outcome. The security bounds say that a reduction wins when the forgery has the shape
it looks for. The runs show such wins and also cases in which the reduction loses, which the bounds
leave open. The PRF distinguishers are run in
`HashSigTest.GXMSS.PRFIntervalInteraction` and `HashSigTest.GXMSS.PRFCompleteSingleton`.
-/

public section
namespace GXMSS.ReductionRunsProbe
open OracleComp OracleSpec TweakableHash SyncSignatureAlg IncomparableEncoding
open GXMSS.Reductions GXMSS.IntervalMerkle GXMSS.Interval.Unforgeability
open GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain

/-- Answers the uniform draws from a list, and with zero once the list is used up. -/
def tape : QueryImpl unifSpec (StateM (List ℕ)) := ⟨fun n => do
  match ← get with
  | [] => pure (0 : Fin (n + 1))
  | x :: xs => do set xs; pure (Fin.ofNat (n + 1) x)⟩

/-- The outcome of a game whose uniform draws are `draws`, followed by zeros. -/
def play (game : ProbComp Bool) (draws : List ℕ) : Bool :=
  ((simulateQ tape game).run draws).1

/-! ## Two chains whose first step is the identity

`ChainCollisionProbe.hash` is the identity on the first step of a chain and constant after it. The
adversary signs the message `true` and forges on `msg`, with the first chain value flipped when
`changed` holds. The words of the two messages differ, and only the forgery on `false` opens the
first chain below the signed digit. -/

section Chain
open GXMSS.ChainCollisionProbe

/-- With a flipped chain value, the same-message reduction wins exactly on the signed message, the
chain-cut reduction exactly on the other one, and the combined reduction on both. The draws are the
fallback digest and the two chain starts. -/
private theorem chain_collision_runs (msg : Bool) : ∀ fallback first second : Fin 2,
    let draws := [fallback.val, first.val, second.val]
    (play (SM_DT_TCR_Experiment (sameMessageRandomizerChainTargetCollisionReduction
        hash encoding 1 whole (adversary msg true))) draws,
      play (SM_DT_TCR_Experiment (chainCutTargetCollisionReduction
        hash encoding 1 whole (adversary msg true))) draws,
      play (SM_DT_TCR_Experiment (combinedChainTargetCollisionReduction
        hash encoding 1 whole (adversary msg true))) draws) = (msg, !msg, true) := by
  cases msg <;> decide +kernel

/-- The guess is the first position of the first chain, where the forgery on the other message
opens a preimage of the challenge. With an unchanged chain value the reduction wins. With a flipped
one it returns its fallback, the start of the first chain, and wins only when that is the hidden
input. The draws are the guess, the two starts and the hidden input. -/
private theorem chain_preimage_run (changed : Bool) : ∀ first second hidden : Fin 2,
    play (SM_DT_PRE_Experiment (chainPreimageReduction hash encoding 1 whole
        (by decide) (by decide) (adversary false changed)))
      [0, 0, 0, first.val, second.val, hidden.val] = (!changed || first = hidden) := by
  cases changed <;> decide +kernel

/-- For a forger that asks for no signature the selected position is the last one of the first
chain. The distinguisher answers `true` exactly when it guesses that position and its hybrid lies
before it. The draws are the guess and the hybrid. -/
private theorem chain_undetectability_run (real : Bool) :
    ∀ (chain : Fin 2) (position hybrid : Fin (2 ^ 2 - 1)),
      play (SM_DT_UD_Experiment (if real then .real else .ideal)
          (chainUndetectabilityReduction hash encoding 1 whole (by decide) (by decide) noQueries))
        [0, chain.val, position.val, hybrid.val] =
          decide (chain = 0 ∧ position.val = 2 ∧ hybrid.val < 2) := by
  cases real <;> decide +kernel

end Chain

/-! ## A tree collision that no chain reduction finds -/

section Merkle
open GXMSS.ActiveSecurityProbe

/-- Chain steps are the identity and every tree hash is `false`. -/
def treeHash : HashInstance Unit ((Fin 1 × Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 1 → Bool))) Bool 0 1 1 :=
  { hash with thf := ⟨pure (), fun _ tweak input => match tweak, input with
      | .inl _, .inl x => x
      | _, _ => false⟩ }

/-- The forgery flips the signed chain value, so its chain ends elsewhere and the two leaf inputs
collide. The Merkle reduction wins, and the combined chain reduction loses because no chain merges.
The draws are the chain start, for the chain reduction after its fallback digest. -/
theorem merkle_collision_run : ∀ start fallback : Fin 2,
    (play (SM_DT_TCR_Experiment (merkleTargetCollisionAdversary
        treeHash encoding 1 whole adversary)) [start.val],
      play (SM_DT_TCR_Experiment (combinedChainTargetCollisionReduction
        treeHash encoding 1 whole adversary)) [fallback.val, start.val]) = (true, false) := by
  have htargets (endpoints : Fin (2 ^ 0) → Fin 1 → Bool) (fs : Fillers whole Bool) :
      prunedTargets treeHash whole () endpoints fs =
        [(treeHash.treeTweak (0, 0), treeHash.vectorInput (endpoints 0))] :=
    prunedTargetsAt_zero treeHash whole () endpoints fs 0 _ _ (by decide)
  unfold merkleTargetCollisionAdversary merkleTargetCollisionAdversaryAtCapacity
  simp only [intervalMerkleCandidate, htargets]
  decide +kernel

end Merkle

/-! ## An encoding collision -/

section Encoding
open GXMSS.EncodingSimulationProbe

/-- The seven-request forger answers with another message whose word is the signed one, and the
encoding reduction wins. With room for no record it loses. -/
theorem encoding_collision_run :
    (play (TargetCollisionResistance.experiment (encodingTargetCollisionReduction
        SplicedViewProbe.hash encoding 7 1 SplicedViewProbe.middle SplicedViewProbe.adversary)) [],
      play (TargetCollisionResistance.experiment (encodingTargetCollisionReduction
        SplicedViewProbe.hash encoding 0 1 SplicedViewProbe.middle SplicedViewProbe.adversary)) [])
      = (true, false) := by
  decide +kernel

end Encoding

end GXMSS.ReductionRunsProbe
