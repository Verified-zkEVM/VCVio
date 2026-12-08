/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.EncodingComposition
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetSum
public import VCVio.CryptoFoundations.IncomparableEncoding.Winternitz
public import HashSig.GXMSS.Security.Unforgeability

/-!
# GXMSS bounds for checksum and target-sum encodings

The complete-tree bound charges encoding collisions to the message hash using the reductions
of DKKW25, Lemmas 6 and 8. The chain and message hash seed distributions agree,
and their tweak types are independent.
The Winternitz corollary assumes positive payload length and digit width. For Target Sum, any target
different from the sum of the maximum digits gives every emitted word a nonmaximum digit.
-/

public section

namespace GXMSS.Unforgeability.SpecificEncoding

open IncomparableEncoding GXMSS.IntervalMerkle
open GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
open SyncSignatureAlg OracleSpec
open GXMSS.Unforgeability
open GXMSS.Reductions
open OracleComp TweakableHash ENNReal

variable {PP T U X H M R Y : Type} {h w v n₀ target : ℕ}

/-- A nonmaximum encoding with a target-collision bridge yields a scheme bound in terms of the
encoding hash's SM-DT-rTCR advantage. The other generic GXMSS terms are unchanged. -/
theorem strong_unforgeability_bound_of_bridge
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq Y] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v (2 ^ w))
    (hseed : hash.thf.seedGen =ᵈ bridge.th.seedGen) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : bridge.enc.NoMaximumOutput)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hqueries : SigningQueryBound qs adv) :
    strongUnforgeableAdvantage
        (GXMSS.scheme hash bridge.enc K) ProbCompRuntime.probComp adv ≤
      reductionBound h w v
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary hash bridge.enc K (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash bridge qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash bridge.enc K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction hash bridge.enc K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction hash bridge.enc K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction hash bridge.enc K (Interval.full h) hv hw adv)) := by
  have hencoding := encodingTargetCollisionAdvantage_le_hash
    hash bridge hseed qs K (Interval.full h) adv
  have hbase := (GXMSS.Unforgeability.strong_unforgeability_reduction_bound
    hash bridge.enc K qs hv hw hnonmax adv) hqueries
  unfold reductionBound at hbase ⊢
  apply hbase.trans
  gcongr <;> first | exact hencoding | exact le_rfl

/-- Two global codewords derive the geometry and pointwise premise for hash composition. -/
theorem strong_unforgeability_bound_of_bridge_of_two_codewords
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq Y] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v (2 ^ w))
    (hseed : hash.thf.seedGen =ᵈ bridge.th.seedGen) (K qs : ℕ)
    (htwo : ∃ x y : Codeword v (2 ^ w),
      x ∈ bridge.enc.code ∧ y ∈ bridge.enc.code ∧ x ≠ y)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v))
    (hqueries : SigningQueryBound qs adv) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2)
      (bridge.enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using bridge.enc.two_le_radix_of_two_codewords htwo
    strongUnforgeableAdvantage
        (GXMSS.scheme hash bridge.enc K) ProbCompRuntime.probComp adv ≤
      reductionBound h w v
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary hash bridge.enc K (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash bridge qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash bridge.enc K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction hash bridge.enc K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction hash bridge.enc K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction hash bridge.enc K (Interval.full h) hv hw adv)) := by
  intro hv hw
  exact strong_unforgeability_bound_of_bridge hash bridge hseed K qs hv hw
    (bridge.enc.noMaximumOutput_of_two_codewords htwo) adv hqueries

/-- The checksum-word instance has two global codewords from its positive payload length and
digit width. Its scheme bound charges encoding collisions to the message hash's SM-DT-rTCR game. -/
theorem winternitz_strong_unforgeability_bound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Codeword n₀ (2 ^ w))]
    [DecidableEq (GXMSS.Signature R H h (n₀ + Winternitz.checksumWidth n₀ w))]
    (hash : HashInstance PP T X H h w (n₀ + Winternitz.checksumWidth n₀ w))
    (params : Winternitz.Parameters PP M R (Fin (2 ^ h)) U n₀ w) (hn : 0 < n₀) (hw : 0 < w)
    (hEpoch : Function.Injective params.epochToTweak)
    (hseed : hash.thf.seedGen =ᵈ params.thf.seedGen) (K qs : ℕ)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h (n₀ + Winternitz.checksumWidth n₀ w))) :
    SigningQueryBound qs adv →
    strongUnforgeableAdvantage
        (GXMSS.scheme hash (Winternitz.encoding params) K) ProbCompRuntime.probComp adv ≤
      reductionBound h w (n₀ + Winternitz.checksumWidth n₀ w)
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary hash (Winternitz.encoding params) K
            (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash (Winternitz.bridge params hEpoch)
            qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash (Winternitz.encoding params) K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction
            hash (Winternitz.encoding params) K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction hash (Winternitz.encoding params) K (Interval.full h)
            (Nat.add_pos_left hn _) hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction hash (Winternitz.encoding params) K (Interval.full h)
            (Nat.add_pos_left hn _) hw adv)) := by
  intro hqueries
  exact strong_unforgeability_bound_of_bridge_of_two_codewords hash
    (Winternitz.bridge params hEpoch) hseed K qs
    (Winternitz.exists_two_mem_checksumWordCode hn hw) adv hqueries

/-- The target-sum scheme bound under the exact parameter-only condition that its finite code
contains at least two words. The returned sum-mismatch failure mass is retained. -/
theorem target_sum_strong_unforgeability_bound
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Codeword v (2 ^ w))] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (params : TargetSum.Parameters PP M R (Fin (2 ^ h)) U v w target)
    (hEpoch : Function.Injective params.epochToTweak)
    (hseed : hash.thf.seedGen =ᵈ params.thf.seedGen) (K qs : ℕ)
    (hcount : 2 ≤ TargetSum.acceptedCount v w target)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SigningQueryBound qs adv →
    let htwo : ∃ x y : Codeword v (2 ^ w),
        x ∈ (TargetSum.bridge params hEpoch).enc.code ∧
          y ∈ (TargetSum.bridge params hEpoch).enc.code ∧ x ≠ y := by
      simpa only [TargetSum.bridge, TargetSum.encoding] using
        TargetSum.exists_two_mem_code_of_two_le_acceptedCount v w target hcount
    let hv : 0 < v := by
      have := (TargetSum.bridge params hEpoch).enc.two_le_length_of_two_codewords htwo
      omega
    let hw : 0 < w := by
      by_contra hz
      have hw0 : w = 0 := by omega
      have hr := (TargetSum.bridge params hEpoch).enc.two_le_radix_of_two_codewords htwo
      simp [hw0] at hr
    strongUnforgeableAdvantage
        (GXMSS.scheme hash (TargetSum.encoding params) K) ProbCompRuntime.probComp adv ≤
      reductionBound h w v
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash (TargetSum.bridge params hEpoch)
            qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction
            hash (TargetSum.encoding params) K (Interval.full h) hv hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction
            hash (TargetSum.encoding params) K (Interval.full h) hv hw adv)) := by
  intro hqueries
  exact strong_unforgeability_bound_of_bridge_of_two_codewords hash
    (TargetSum.bridge params hEpoch)
    hseed K qs (TargetSum.exists_two_mem_code_of_two_le_acceptedCount v w target hcount) adv
    hqueries

/-- Strong unforgeability for positive length and width when the target differs from the
maximum digit sum. This covers target zero, whose code contains only the zero word. -/
theorem target_sum_strong_unforgeability_bound_of_target_ne_max
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Codeword v (2 ^ w))] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (params : TargetSum.Parameters PP M R (Fin (2 ^ h)) U v w target)
    (hEpoch : Function.Injective params.epochToTweak)
    (hseed : hash.thf.seedGen =ᵈ params.thf.seedGen) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w) (htarget : target ≠ v * (2 ^ w - 1))
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SigningQueryBound qs adv →
    strongUnforgeableAdvantage
        (GXMSS.scheme hash (TargetSum.encoding params) K) ProbCompRuntime.probComp adv ≤
      reductionBound h w v
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash (TargetSum.bridge params hEpoch)
            qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction hash (TargetSum.encoding params) K (Interval.full h)
            hv hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction hash (TargetSum.encoding params) K (Interval.full h)
            hv hw adv)) := by
  exact strong_unforgeability_bound_of_bridge hash (TargetSum.bridge params hEpoch) hseed K qs
    hv hw (TargetSum.noMaximumOutput_of_target_ne_max params htarget) adv

/-- A positive target that fits in one digit, with at least two digit positions, directly
discharges the target-sum code-size premise in the scheme bound. -/
theorem target_sum_strong_unforgeability_bound_of_small_target
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Codeword v (2 ^ w))] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (params : TargetSum.Parameters PP M R (Fin (2 ^ h)) U v w target)
    (hEpoch : Function.Injective params.epochToTweak)
    (hseed : hash.thf.seedGen =ᵈ params.thf.seedGen) (K qs : ℕ)
    (hv : 2 ≤ v) (hw : 0 < w) (htarget : 0 < target) (hfit : target < 2 ^ w)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SigningQueryBound qs adv →
    strongUnforgeableAdvantage
        (GXMSS.scheme hash (TargetSum.encoding params) K) ProbCompRuntime.probComp adv ≤
      reductionBound h w v
        (SM_DT_TCR_Advantage
          (merkleTargetCollisionAdversary hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_RTCR_Advantage
          (encodingHashTargetCollisionReduction hash (TargetSum.bridge params hEpoch)
            qs K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (sameMessageRandomizerChainTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_TCR_Advantage
          (chainCutTargetCollisionReduction
            hash (TargetSum.encoding params) K (Interval.full h) adv))
        (SM_DT_UD_Advantage
          (chainUndetectabilityReduction hash (TargetSum.encoding params) K (Interval.full h)
            (by omega : 0 < v) hw adv))
        (SM_DT_PRE_Advantage
          (chainPreimageReduction hash (TargetSum.encoding params) K (Interval.full h)
            (by omega : 0 < v) hw adv)) := by
  exact target_sum_strong_unforgeability_bound hash params hEpoch hseed K qs
    (TargetSum.acceptedCount_two_le_of_small_target v w target hv htarget hfit) adv

end GXMSS.Unforgeability.SpecificEncoding
