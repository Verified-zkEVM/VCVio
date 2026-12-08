/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.PRFDerivedUnforgeability

/-! # Complete PRF GXMSS public endpoint application

Only ordinary public imports supply the original three-family endpoint, its three projection
premises and the full-range reductions with separate or combined chain-collision charges.
-/

public section

namespace GXMSS.CompletePRFEndpointApplicationTest

open GXMSS IncomparableEncoding GXMSS.IntervalMerkle
open GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions.Chain
open SyncSignatureAlg
open OracleComp OracleSpec TweakableHash ENNReal

variable {Key PP T X H M R Response : Type} {h w v : ℕ}
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hqueries : SigningQueryBound qs adv)
    (hseed : GXMSS.PRFDerived.Unforgeability.PublicSeedSamplingLaw hash p)
    (hstart : GXMSS.PRFDerived.Unforgeability.ChainStartSamplingLaw p)
    (hretry : GXMSS.PRFDerived.Unforgeability.RetrySamplingLaw p)

include hnonmax hqueries hseed hstart hretry

/-- The expanded PRF bound uses three response laws and the paper's Merkle target allowance. -/
theorem expanded :
    SyncSignatureAlg.strongUnforgeableAdvantage
        (GXMSS.PRFDerived.scheme hash enc prf p K) ProbCompRuntime.probComp adv ≤
      prf.prfAdvantage (GXMSS.PRFDerived.Unforgeability.randgenPRFReduction hash enc p K adv) +
      (SM_DT_TCR_Advantage (merkleTargetCollisionAdversaryAtCapacity hash enc K (Interval.full h)
          adv (2 * 2 ^ h * v * 2 ^ w)) +
        TargetCollisionResistance.advantage
          (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
            hash enc qs K (Interval.full h) adv) +
        SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv) +
        SM_DT_TCR_Advantage (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv) +
        (↑((2 ^ h) * v * (2 ^ w - 1)) : ℝ≥0∞) *
          SM_DT_PRE_Advantage (chainPreimageReduction hash enc K (Interval.full h) hv hw adv) +
        (((2 ^ h) * v * (2 ^ w - 1) ^ 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage
            (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv)) := by
  have hcap := merkleTargetCollisionAdversaryAtCapacity_experiment_eq hash enc K (Interval.full h)
    adv (GXMSS.Reductions.merkleTcrProblem_numTargets_le hash hv)
  simpa only [GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound, SM_DT_TCR_Advantage, hcap,
    GXMSS.Interval.Unforgeability.strongUnforgeabilityBound_full, Nat.cast_pow, Nat.cast_ofNat]
    using GXMSS.PRFDerived.Unforgeability.strong_unforgeability_reduction_bound
      hash enc prf p K qs hv hw hnonmax adv hqueries hseed hstart hretry

/-- At the same Merkle allowance one registered chain adversary suffices for both cases. -/
private theorem combined :
    SyncSignatureAlg.strongUnforgeableAdvantage
        (GXMSS.PRFDerived.scheme hash enc prf p K) ProbCompRuntime.probComp adv ≤
      prf.prfAdvantage (GXMSS.PRFDerived.Unforgeability.randgenPRFReduction hash enc p K adv) +
      (SM_DT_TCR_Advantage (merkleTargetCollisionAdversaryAtCapacity hash enc K (Interval.full h)
          adv (2 * 2 ^ h * v * 2 ^ w)) +
        TargetCollisionResistance.advantage
          (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
            hash enc qs K (Interval.full h) adv) +
        SM_DT_TCR_Advantage
          (combinedChainTargetCollisionReduction hash enc K (Interval.full h) adv) +
        (↑((2 ^ h) * v * (2 ^ w - 1)) : ℝ≥0∞) *
          SM_DT_PRE_Advantage (chainPreimageReduction hash enc K (Interval.full h) hv hw adv) +
        (((2 ^ h) * v * (2 ^ w - 1) ^ 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage
            (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv)) := by
  have hcap := merkleTargetCollisionAdversaryAtCapacity_experiment_eq hash enc K (Interval.full h)
    adv (GXMSS.Reductions.merkleTcrProblem_numTargets_le hash hv)
  simpa only [SM_DT_TCR_Advantage, hcap,
    GXMSS.Interval.Unforgeability.combinedChainStrongUnforgeabilityBound_full,
    Nat.cast_pow, Nat.cast_ofNat]
    using GXMSS.PRFDerived.Unforgeability.strong_unforgeability_combined_chain_bound
      hash enc prf p K qs hv hw hnonmax adv hqueries hseed hstart hretry

end GXMSS.CompletePRFEndpointApplicationTest
