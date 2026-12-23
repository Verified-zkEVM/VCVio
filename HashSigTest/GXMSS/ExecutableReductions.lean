/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainCollision
public import HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleGames
public import HashSig.GXMSS.Security.Reductions.PRFDerivedOracleInteraction

/-!
# Compiled reductions of generalized XMSS

The five strategies against the complete tree are computable. They are the Merkle
target-collision reduction `GXMSS.Interval.Unforgeability.merkleTargetCollisionAdversary`, the two
chain target-collision reductions
`GXMSS.Interval.Reductions.Chain.sameMessageRandomizerChainTargetCollisionReduction` and
`GXMSS.Interval.Reductions.Chain.chainCutTargetCollisionReduction`, the chain preimage reduction
`GXMSS.Interval.Reductions.Chain.chainPreimageReduction` and the PRF distinguisher
`GXMSS.PRFDerived.Unforgeability.randgenPRFReduction`. So is the PRF distinguisher
`GXMSS.Interval.PRFDerived.Unforgeability.prfReduction` at any interval. The examples below are
compiled, so this file fails to build if any of them becomes `noncomputable`.
-/

public section

namespace GXMSS.ExecutableReductionsProbe

open OracleComp OracleSpec TweakableHash SyncSignatureAlg GXMSS.IntervalMerkle GXMSS.Reductions

variable {PP T X H M R Response : Type} {h w v : ℕ}

/-! ## The five strategies at the complete tree

Each example applies a strategy at `Interval.full h`. A strategy is compiled once for all
intervals, so one example at `Interval.full h` checks it. The examples fail to build if a strategy
becomes `noncomputable`. -/

example [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X] [DecidableEq H]
    (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (K : ℕ)
    (A : UnforgeableAdversary unifSpec (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    SM_DT_TCR_Adversary (merkleTcrProblem P) :=
  GXMSS.Interval.Unforgeability.merkleTargetCollisionAdversary P enc K (Interval.full h) A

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
