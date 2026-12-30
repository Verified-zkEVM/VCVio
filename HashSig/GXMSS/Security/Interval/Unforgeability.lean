/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ActiveSecurity
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleCollision

/-!
# Strong unforgeability of inclusive interval GXMSS

The active-forgery and Merkle bounds give ten terms for strong unforgeability on an interval:
four target-collision advantages, chain preimage and undetectability advantages, and a preimage
and undetectability advantage for each frontier family. An inclusive interval of length `L`
gives chain coefficients `L * v * (2^w - 1)` and `L * v * (2^w - 1)^2`. Rounding the count of
positive chain positions up to `2^w` gives the full-range chain coefficients of DKKW25,
Theorem 1, when the interval covers all epochs. The Merkle and chain target budgets use the full
tree size throughout. The core bound assumes a nonmaximum digit in every emitted codeword
and counts all signing requests.
With one combined chain-collision adversary the bound has nine terms.
-/

public section

namespace GXMSS.Interval.Unforgeability

open ENNReal
open OracleComp OracleSpec TweakableHash GXMSS.IntervalMerkle GXMSS.Interval.Filler
  IncomparableEncoding
open GXMSS.Reductions GXMSS.Interval.Reductions.Chain
open SyncSignatureAlg

variable {PP T X H M R : Type} {h w v : ℕ}

variable
  [SampleableType H] [SampleableType R]
  [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
  [DecidableEq (GXMSS.Signature R H h v)]
  (P : HashInstance PP T X H h w v)
  (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K qs : ℕ)
  (I : NonemptyInterval (Fin (2 ^ h)))

/-- The original-domain interval bound has four collision and six separate UD/PRE terms. -/
@[expose] noncomputable def strongUnforgeabilityBound
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) +
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (sameMessageRandomizerChainTargetCollisionReduction P enc K I A) +
      SM_DT_TCR_Advantage
        (chainCutTargetCollisionReduction P enc K I A) +
      (activeChainPositionCount I w v : ℝ≥0∞) *
        SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      (activeChainPositionCount I w v : ℝ≥0∞) *
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .endpointVector) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .endpointVector) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .childPair) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .childPair)

/-- Three collision and six undetectability or preimage terms. -/
@[expose] noncomputable def combinedChainStrongUnforgeabilityBound
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) +
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage (combinedChainTargetCollisionReduction P enc K I A) +
      (activeChainPositionCount I w v : ℝ≥0∞) *
        SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      (activeChainPositionCount I w v : ℝ≥0∞) *
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .endpointVector) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .endpointVector) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .childPair) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .childPair)

/-- Strong interval unforgeability with a single chain-collision adversary. -/
theorem strong_unforgeability_combined_chain_bound
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      combinedChainStrongUnforgeabilityBound P enc K qs I hv hw A := by
  unfold combinedChainStrongUnforgeabilityBound
  apply (strongUnforgeableAdvantage_le_activeMatching_add_advantages P enc K I A).trans
  have h := activeMatchingMass_le_combinedChain_advantages P enc K qs I hv hw hnonmax A hqueries
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add h le_rfl) le_rfl) le_rfl
    _ = _ := by ac_rfl

/-- The nine-term bound is pointwise at most the ten-term bound. -/
theorem combinedChainStrongUnforgeabilityBound_le
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    combinedChainStrongUnforgeabilityBound P enc K qs I hv hw A ≤
      strongUnforgeabilityBound P enc K qs I hv hw A := by
  unfold combinedChainStrongUnforgeabilityBound strongUnforgeabilityBound
  rw [add_assoc _
    (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction P enc K I A))
    (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction P enc K I A))]
  gcongr
  exact combinedChainTargetCollisionAdvantage_le_add P enc K I A

/-- Separate original-domain reductions bound every strong interval forgery. -/
theorem strong_unforgeability_reduction_bound
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      strongUnforgeabilityBound P enc K qs I hv hw A := by
  exact (strong_unforgeability_combined_chain_bound P enc K qs I hv hw hnonmax A hqueries).trans
    (combinedChainStrongUnforgeabilityBound_le P enc K qs I hv hw A)

/-- Four collision and six separate UD/PRE terms with power-of-two chain coefficients. -/
@[expose] noncomputable def powerOfTwoStrongUnforgeabilityBound
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) +
      TargetCollisionResistance.advantage
        (GXMSS.Interval.Reductions.encodingTargetCollisionReduction P enc qs K I A) +
      SM_DT_TCR_Advantage
        (sameMessageRandomizerChainTargetCollisionReduction P enc K I A) +
      SM_DT_TCR_Advantage
        (chainCutTargetCollisionReduction P enc K I A) +
      ((activeEpochCount I * v * 2 ^ w : ℕ) : ℝ≥0∞) *
        SM_DT_PRE_Advantage (chainPreimageReduction P enc K I hv hw A) +
      ((activeEpochCount I * v * (2 ^ w) ^ 2 : ℕ) : ℝ≥0∞) *
        SM_DT_UD_Advantage (chainUndetectabilityReduction P enc K I hv hw A) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .endpointVector) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .endpointVector) +
      SM_DT_UD_Advantage (udAdversary P enc K I A .childPair) +
      SM_DT_PRE_Advantage (preAdversary P enc K I A .childPair)

/-- The exact chain-position coefficients are bounded by the power-of-two coefficients. -/
theorem strongUnforgeabilityBound_le_powerOfTwoStrongUnforgeabilityBound
    (hv : 0 < v) (hw : 0 < w)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    strongUnforgeabilityBound P enc K qs I hv hw A ≤
      powerOfTwoStrongUnforgeabilityBound P enc K qs I hv hw A := by
  unfold strongUnforgeabilityBound powerOfTwoStrongUnforgeabilityBound
  have hp : GXMSS.Interval.activeChainPositionCount I w v ≤ activeEpochCount I * v * 2 ^ w :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hu : GXMSS.Interval.activeChainPositionCount I w v * (2 ^ w - 1) ≤
      activeEpochCount I * v * (2 ^ w) ^ 2 := by
    calc
      _ ≤ (activeEpochCount I * v * 2 ^ w) * 2 ^ w := Nat.mul_le_mul hp (Nat.sub_le _ _)
      _ = _ := by ring
  gcongr
  exact_mod_cast hu

/-- The original-domain theorem also holds with relaxed power-of-two chain coefficients. -/
theorem strong_unforgeability_power_of_two_reduction_bound
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      powerOfTwoStrongUnforgeabilityBound P enc K qs I hv hw A := by
  exact (strong_unforgeability_reduction_bound P enc K qs I hv hw hnonmax A hqueries).trans
    (strongUnforgeabilityBound_le_powerOfTwoStrongUnforgeabilityBound P enc K qs I hv hw A)

/-- Two distinct global codewords supply the core selector and encoding premises. -/
theorem strong_unforgeability_reduction_bound_of_two_codewords
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      strongUnforgeabilityBound P enc K qs I hv hw A := by
  intro hv hw
  exact strong_unforgeability_reduction_bound P enc K qs I hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) A hqueries

/-- Two distinct global codewords supply the core selector and encoding premises. -/
theorem strong_unforgeability_power_of_two_reduction_bound_of_two_codewords
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hqueries : SigningQueryBound qs A) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      powerOfTwoStrongUnforgeabilityBound P enc K qs I hv hw A := by
  intro hv hw
  exact strong_unforgeability_power_of_two_reduction_bound P enc K qs I hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) A hqueries

end GXMSS.Interval.Unforgeability
