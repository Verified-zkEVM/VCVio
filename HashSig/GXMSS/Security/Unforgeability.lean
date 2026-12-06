/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.FullRange

/-!
# Complete-tree strong unforgeability

At full range the signing interaction and Boolean strong-unforgeability experiment agree with
those of complete GXMSS. The four frontier terms vanish, leaving six reductions. The Merkle game
uses one target for each hash in complete-tree key generation. For a positive chain count the same
experiment also runs at the target allowance in DKKW25, Theorem 1. Both capacities support the
exact chain coefficients and their power-of-two relaxation. The encoding must emit a nonmaximum
digit in each word. Two distinct words in the global code suffice. The theorems bound winning
probabilities. Theorem 1 also gives running-time estimates for the reductions.
The combined-chain bound charges five primitive advantages on the full interval.
-/

public section

namespace GXMSS.Unforgeability

open IncomparableEncoding ENNReal OracleComp OracleSpec TweakableHash
  GXMSS.Interval.Unforgeability GXMSS.IntervalMerkle GXMSS.Reductions
  GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain SyncSignatureAlg

noncomputable section

variable {PP T X H M R : Type} {h w v : ℕ}

/-- The sharp complete-tree bound with exact positive-chain-position coefficients. -/
@[expose] def reductionBound (h w v : ℕ)
    (merkle encoding firstChain secondChain ud pre : ℝ≥0∞) : ℝ≥0∞ :=
  merkle + encoding + firstChain + secondChain +
    (↑((2 ^ h) * v * (2 ^ w - 1)) : ℝ≥0∞) * pre +
    (((2 ^ h) * v * (2 ^ w - 1) ^ 2 : ℕ) : ℝ≥0∞) * ud

/-- The power-of-two relaxation of the exact complete-tree bound. -/
@[expose] def powerOfTwoReductionBound (h w v : ℕ)
    (merkle encoding firstChain secondChain ud pre : ℝ≥0∞) : ℝ≥0∞ :=
  merkle + encoding + firstChain + secondChain +
    (↑((2 ^ h) * v * (2 ^ w)) : ℝ≥0∞) * ((↑(2 ^ w) : ℝ≥0∞) * ud + pre)

/-- Enlarging positive-position counts gives the power-of-two relaxation. -/
theorem reductionBound_le_powerOfTwo (h w v : ℕ)
    (merkle encoding firstChain secondChain ud pre : ℝ≥0∞) :
    reductionBound h w v merkle encoding firstChain secondChain ud pre ≤
      powerOfTwoReductionBound h w v merkle encoding firstChain secondChain ud pre := by
  unfold reductionBound powerOfTwoReductionBound
  calc
    _ ≤ merkle + encoding + firstChain + secondChain +
        (↑((2 ^ h) * v * (2 ^ w)) : ℝ≥0∞) * pre +
        (((2 ^ h) * v * (2 ^ w) ^ 2 : ℕ) : ℝ≥0∞) * ud := by
      gcongr <;> exact Nat.sub_le _ _
    _ = _ := by
      push_cast
      ring

/-- The concrete separate-term reduction inequality underlying Theorem 1. The parameter `qs`
controls the encoding target-collision transcript, and `K` controls its retry law. The source
adversary has a pathwise signing-query bound. Each primitive game fixes its own sampling,
seed-reveal and oracle access. -/
@[expose]
def StrongUnforgeabilityReductionBound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (advGXMSS : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    {merkleCapacity : ℕ}
    (advMerkleTCR : SM_DT_TCR_Adversary (.standalone hash.thf merkleCapacity))
    (advEncodingTCR : TargetCollisionResistance.Adversary
      (TargetCollisionResistance.Problem.mk enc hash.thf.seedGen ($ᵗ R) qs K))
    (advFirstChainTCR : SM_DT_TCR_Adversary
      (SM_DT_TCR_Problem.standalone hash.thf ((2 ^ h) * v * (2 ^ w))))
    (advSecondChainTCR : SM_DT_TCR_Adversary
      (SM_DT_TCR_Problem.standalone hash.thf ((2 ^ h) * v * (2 ^ w))))
    (advUD : SM_DT_UD_Adversary
      (SM_DT_UD_Problem.standalone hash.thf hash.digestInput hash.digestInput.injective
        ($ᵗ H) ($ᵗ H) 1))
    (advPRE : SM_DT_PRE_Adversary
      (SM_DT_PRE_Problem.standalone hash.thf hash.digestInput hash.digestInput.injective 1)) :
    Prop :=
  SigningQueryBound qs advGXMSS →
  strongUnforgeableAdvantage (GXMSS.scheme hash enc K)
      ProbCompRuntime.probComp advGXMSS ≤
    reductionBound h w v
      (SM_DT_TCR_Advantage advMerkleTCR)
      (IncomparableEncoding.TargetCollisionResistance.advantage advEncodingTCR)
      (SM_DT_TCR_Advantage advFirstChainTCR) (SM_DT_TCR_Advantage advSecondChainTCR)
      (SM_DT_UD_Advantage advUD) (SM_DT_PRE_Advantage advPRE)

/-- The complete-tree separate-term bound follows from full-range interval security for a
pointwise nonmaximum encoding output condition. -/
theorem strong_unforgeability_reduction_bound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    StrongUnforgeabilityReductionBound hash enc K qs adv
      (merkleTargetCollisionAdversary hash enc K (Interval.full h) adv)
      (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
        hash enc qs K (Interval.full h) adv)
      (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv)
      (chainPreimageReduction hash enc K (Interval.full h) hv hw adv) := by
  intro hqueries
  unfold reductionBound
  have hbound := GXMSS.Interval.Unforgeability.strong_unforgeability_reduction_bound
      hash enc K qs (GXMSS.IntervalMerkle.Interval.full h) hv hw hnonmax adv hqueries
  rw [GXMSS.Interval.Unforgeability.strongUnforgeabilityBound_full] at hbound
  simpa only [strongUnforgeableAdvantage,
    GXMSS.Interval.strongUnforgeableExperiment_full,
    GXMSS.Reductions.merkleTcrProblem, GXMSS.Reductions.chainTCRProblem,
    GXMSS.Reductions.encodingTCRProblem, GXMSS.Reductions.chainUDProblem,
    GXMSS.Reductions.chainPREProblem, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- The five-term complete-tree bound uses the combined chain-collision adversary. -/
theorem strong_unforgeability_combined_chain_bound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hq : SigningQueryBound qs A) :
    strongUnforgeableAdvantage (GXMSS.scheme P enc K) ProbCompRuntime.probComp A ≤
      GXMSS.Interval.Unforgeability.combinedChainStrongUnforgeabilityBound
        P enc K qs (Interval.full h) hv hw A := by
  simpa only [strongUnforgeableAdvantage, GXMSS.Interval.strongUnforgeableExperiment_full] using
    GXMSS.Interval.Unforgeability.strong_unforgeability_combined_chain_bound P enc K qs
      (Interval.full h) hv hw hnonmax A hq

/-- The complete strong-unforgeability theorem with relaxed power-of-two coefficients. -/
theorem strong_unforgeability_power_of_two_reduction_bound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hqueries : SigningQueryBound qs adv) :
    strongUnforgeableAdvantage (GXMSS.scheme hash enc K)
      ProbCompRuntime.probComp adv ≤
      powerOfTwoReductionBound h w v
        (SM_DT_TCR_Advantage (merkleTargetCollisionAdversary hash enc K (Interval.full h) adv))
        (IncomparableEncoding.TargetCollisionResistance.advantage
          (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
            hash enc qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_UD_Advantage (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage (chainPreimageReduction hash enc K (Interval.full h) hv hw adv)) := by
  exact (strong_unforgeability_reduction_bound hash enc K qs hv hw hnonmax adv hqueries).trans
    (reductionBound_le_powerOfTwo h w v _ _ _ _ _ _)

/-- Two distinct global words derive the complete endpoint's positivity and encoding premises. -/
theorem strong_unforgeability_reduction_bound_of_two_codewords
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    StrongUnforgeabilityReductionBound hash enc K qs adv
      (merkleTargetCollisionAdversary hash enc K (Interval.full h) adv)
      (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
        hash enc qs K (Interval.full h) adv)
      (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv)
      (chainPreimageReduction hash enc K (Interval.full h) hv hw adv) := by
  intro hv hw
  exact strong_unforgeability_reduction_bound hash enc K qs hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) adv

/-- Two distinct global words derive the complete endpoint's positivity and encoding premises. -/
theorem strong_unforgeability_power_of_two_reduction_bound_of_two_codewords
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hqueries : SigningQueryBound qs adv) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    strongUnforgeableAdvantage (GXMSS.scheme hash enc K)
      ProbCompRuntime.probComp adv ≤
      powerOfTwoReductionBound h w v
        (SM_DT_TCR_Advantage (merkleTargetCollisionAdversary hash enc K (Interval.full h) adv))
        (IncomparableEncoding.TargetCollisionResistance.advantage
          (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
            hash enc qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_UD_Advantage (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage (chainPreimageReduction hash enc K (Interval.full h) hv hw adv)) := by
  intro hv hw
  exact strong_unforgeability_power_of_two_reduction_bound hash enc K qs hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) adv hqueries

section PaperCap

variable
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v))

include hnonmax

/-- The complete-tree bound with exact chain coefficients and the Merkle target allowance of
DKKW25, Theorem 1. -/
theorem strong_unforgeability_reduction_bound_paper_cap :
    StrongUnforgeabilityReductionBound hash enc K qs adv
      (merkleTargetCollisionAdversaryAtCapacity hash enc K (Interval.full h) adv
        (2 * 2 ^ h * v * 2 ^ w))
      (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
        hash enc qs K (Interval.full h) adv)
      (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv)
      (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv)
      (chainPreimageReduction hash enc K (Interval.full h) hv hw adv) := by
  intro hqueries
  have heq := merkleTargetCollisionAdversaryAtCapacity_experiment_eq hash enc K (Interval.full h)
    adv (merkleTcrProblem_numTargets_le hash hv)
  simpa only [SM_DT_TCR_Advantage, heq] using
    strong_unforgeability_reduction_bound hash enc K qs hv hw hnonmax adv hqueries

/-- The complete-tree bound with the Merkle target allowance and the power-of-two chain
coefficients of DKKW25, Theorem 1. -/
theorem strong_unforgeability_power_of_two_reduction_bound_paper_cap
    (hqueries : SigningQueryBound qs adv) :
    strongUnforgeableAdvantage (GXMSS.scheme hash enc K)
      ProbCompRuntime.probComp adv ≤
      powerOfTwoReductionBound h w v
        (SM_DT_TCR_Advantage (merkleTargetCollisionAdversaryAtCapacity hash enc K
          (Interval.full h) adv (2 * 2 ^ h * v * 2 ^ w)))
        (IncomparableEncoding.TargetCollisionResistance.advantage
          (GXMSS.Interval.Reductions.encodingTargetCollisionReduction
            hash enc qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction hash enc K (Interval.full h) adv))
        (SM_DT_UD_Advantage (chainUndetectabilityReduction hash enc K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage (chainPreimageReduction hash enc K (Interval.full h) hv hw adv)) := by
  exact (strong_unforgeability_reduction_bound_paper_cap hash enc K qs hv hw hnonmax adv
    hqueries).trans (reductionBound_le_powerOfTwo h w v _ _ _ _ _ _)

end PaperCap

end

end GXMSS.Unforgeability
