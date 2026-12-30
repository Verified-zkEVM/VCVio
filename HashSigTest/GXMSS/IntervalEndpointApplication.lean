/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
import HashSig.GXMSS.Security.Interval.Unforgeability

/-! # The ten terms of the interval GXMSS bound

An ordinary caller can recover each primitive advantage separately at the paper's Merkle target
allowance, including both filler families on an arbitrary interval.
-/

namespace GXMSS.IntervalEndpointApplication
open GXMSS IncomparableEncoding GXMSS.IntervalMerkle
open OracleComp OracleSpec TweakableHash SyncSignatureAlg ENNReal
open GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions.Chain
open GXMSS.Reductions GXMSS.Interval.Filler

example {PP T X H M R : Type} {h w v : ℕ}
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (hv : 0 < v) (hw : 0 < w)
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SigningQueryBound qs A) :
    strongUnforgeableAdvantage (GXMSS.Interval.intervalScheme P enc K I)
        ProbCompRuntime.probComp A ≤
      SM_DT_TCR_Advantage
        (merkleTargetCollisionAdversaryAtCapacity P enc K I A (2 * 2 ^ h * v * 2 ^ w)) +
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A) +
      SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A) +
      ((GXMSS.Interval.activeChainPositionCount I w v : ℕ) : ℝ≥0∞) *
        SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      ((GXMSS.Interval.activeChainPositionCount I w v : ℕ) : ℝ≥0∞) *
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .endpointVector) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .endpointVector) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .childPair) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .childPair) := by
  have heq := merkleTargetCollisionAdversaryAtCapacity_experiment_eq P enc K I A
    (merkleTcrProblem_numTargets_le P hv)
  simpa only [strongUnforgeabilityBound, SM_DT_TCR_Advantage, heq] using
    (strong_unforgeability_reduction_bound_of_two_codewords P enc K qs I htwo A hqueries)

end GXMSS.IntervalEndpointApplication
