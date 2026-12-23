/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
public import HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
public import HashSig.GXMSS.Security.Interval.Reductions.EncodingComposition
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
public import HashSig.GXMSS.Security.Reductions.PRFDerivedOracleInteraction

/-!
# Compiled reductions of generalized XMSS

Every reduction that the complete-tree bounds name is computable.
`GXMSS.Unforgeability.strong_unforgeability_reduction_bound` names six: the Merkle
target-collision reduction `GXMSS.Interval.Unforgeability.merkleTargetCollisionAdversary`, the
encoding reduction `GXMSS.Interval.Reductions.encodingTargetCollisionReduction`, and in
`GXMSS.Interval.Reductions.Chain` the two chain target-collision reductions
`sameMessageRandomizerChainTargetCollisionReduction` and `chainCutTargetCollisionReduction`,
`chainUndetectabilityReduction` and `chainPreimageReduction`. The bound with one chain-collision
term names `combinedChainTargetCollisionReduction`, and the PRF-derived bound adds the PRF
distinguisher `GXMSS.PRFDerived.Unforgeability.randgenPRFReduction`. Also computable are
`GXMSS.Interval.Reductions.encodingHashTargetCollisionReduction`, for an encoding read from a
tweakable hash, and the PRF distinguisher
`GXMSS.Interval.PRFDerived.Unforgeability.prfReduction` at any interval. The examples below are
compiled, so this file fails to build if any of them becomes `noncomputable`.
-/

public section

namespace GXMSS.ExecutableReductionsProbe

open OracleComp OracleSpec TweakableHash SyncSignatureAlg GXMSS.IntervalMerkle GXMSS.Reductions

variable {PP T U X H M R Y Response : Type} {h w v : ℕ}

/-! ## The reductions at the complete tree

Each example applies a reduction at `Interval.full h`. A reduction is compiled once for all
intervals, so one example at `Interval.full h` checks it. The examples fail to build if a reduction
becomes `noncomputable`. -/

example [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_TCR_Adversary (merkleTcrProblem P) :=
  GXMSS.Interval.Unforgeability.merkleTargetCollisionAdversary P enc K (Interval.full h) A

example [SampleableType H] [SampleableType R]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (qs K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    IncomparableEncoding.TargetCollisionResistance.Adversary (encodingTCRProblem P enc qs K) :=
  GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K (Interval.full h) A

example [SampleableType H] [SampleableType R] [DecidableEq M] [DecidableEq R]
    (P : HashInstance PP T X H h w v)
    (bridge : IncomparableEncoding.TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v
      (2 ^ w))
    (qs K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_RTCR_Adversary
      (IncomparableEncoding.TargetCollisionReduction.hashProblem bridge qs K) :=
  GXMSS.Interval.Reductions.encodingHashTargetCollisionReduction P bridge qs K (Interval.full h) A

example [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_TCR_Adversary (chainTCRProblem P) :=
  GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction P enc K
    (Interval.full h) A

example [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_TCR_Adversary (chainTCRProblem P) :=
  GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction P enc K (Interval.full h) A

example [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_TCR_Adversary (chainTCRProblem P) :=
  GXMSS.Interval.Reductions.Chain.combinedChainTargetCollisionReduction P enc K (Interval.full h) A

example [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ) (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_UD_Adversary (chainUDProblem P) :=
  GXMSS.Interval.Reductions.Chain.chainUndetectabilityReduction P enc K (Interval.full h) hv hw A

example [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ) (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_PRE_Adversary (chainPREProblem P) :=
  GXMSS.Interval.Reductions.Chain.chainPreimageReduction P enc K (Interval.full h) hv hw A

example [DecidableEq H] [DecidableEq M] [DecidableEq (Signature R H h v)]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.PRFDerived.Query PP M h v) Response :=
  GXMSS.PRFDerived.Unforgeability.randgenPRFReduction P enc p budget A

/-! ## The PRF distinguisher at an interval

`GXMSS.PRFDerived.Unforgeability.randgenPRFReduction` runs the interval interaction at
`Interval.full h` only. This example compiles the distinguisher of the interval scheme, whose
filler queries follow `Subtree.frontierNodes`. It fails to build if the distinguisher becomes
`noncomputable`. -/

example [DecidableEq H] [DecidableEq M] [DecidableEq (Signature R H h v)]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (I : Interval h)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.Interval.PRFDerived.Query PP M h v) Response :=
  GXMSS.Interval.PRFDerived.Unforgeability.prfReduction P enc p budget I A

end GXMSS.ExecutableReductionsProbe
