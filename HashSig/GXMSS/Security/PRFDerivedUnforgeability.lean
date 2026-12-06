/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Auxiliary.PRFDerivedIdealization
public import HashSig.GXMSS.Security.Interval.PRFDerivedUnforgeability
public import HashSig.GXMSS.Security.Unforgeability

/-!
# Three-family PRF-derived complete strong unforgeability

Native real and ideal experiments on the original PRF domain give one PRF advantage plus the
full-range direct bound. Only the seed, chain-start and retry projection laws are required.
The combined-chain form charges one PRF advantage and five direct advantages.
-/

public section
namespace GXMSS.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open MeasureTheory
open GXMSS.Interval.Unforgeability
  (strongUnforgeabilityBound_le_powerOfTwoStrongUnforgeabilityBound)
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- The original three-family native ideal strong game equals the direct complete game. -/
theorem ideal_adaptive_strong_correspondence [SampleableType H] [SampleableType R]
    [SampleableType Response] [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hseed : PublicSeedSamplingLaw hash p) (hstart : ChainStartSamplingLaw p)
    (hretry : RetrySamplingLaw p) :
    𝒟[PRFScheme.prfIdealExperiment (randgenPRFReduction hash enc p budget adv)] =
      𝒟[(GXMSS.scheme hash enc budget).strongUnforgeableExperiment adv] := by
  let : MeasurableSpace (SyncSignatureAlg.ExperimentResult
    (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) := ⊤
  have h := ideal_interaction_correspondence hash enc p budget adv hseed hstart hretry
  unfold IdealInteractionCorrespondence at h
  have hobserve := (EvalDistEq.of_evalDist_eq h).map (SyncSignatureAlg.strongValid
    (GXMSS.scheme hash enc budget))
  unfold randgenPRFReduction PRFScheme.prfIdealExperiment
    SyncSignatureAlg.strongUnforgeableExperiment
  rw [simulateQ_map, StateT.run'_map']
  exact hobserve.evalDist_eq

/-- The actual-keygen complete game is bounded by its native PRF hop and the direct game. -/
theorem adaptive_strong_additive_bound [SampleableType H] [SampleableType R]
    [SampleableType Response] [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)] [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hseed : PublicSeedSamplingLaw hash p) (hstart : ChainStartSamplingLaw p)
    (hretry : RetrySamplingLaw p) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme hash enc prf p budget)
      ProbCompRuntime.probComp adv ≤
    prf.prfAdvantage (randgenPRFReduction hash enc p budget adv) +
      SyncSignatureAlg.strongUnforgeableAdvantage
        (GXMSS.scheme hash enc budget) ProbCompRuntime.probComp adv := by
  have hcorr := ideal_adaptive_strong_correspondence hash enc p budget adv hseed hstart hretry
  have h := Measure.apply_true_le_add_boolDist
    𝒟[prf.prfRealExperiment (randgenPRFReduction hash enc p budget adv)]
    𝒟[PRFScheme.prfIdealExperiment (randgenPRFReduction hash enc p budget adv)]
  rw [← PRFScheme.prfAdvantage, randgenPRFReduction_real_strong, hcorr, add_comm] at h
  exact h

/-- The native original-domain PRF advantage plus the sharp full-range direct bound. -/
@[expose] noncomputable def strongUnforgeabilityBound
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)] [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) : ℝ≥0∞ :=
  prf.prfAdvantage (randgenPRFReduction hash enc p budget adv) +
    GXMSS.Interval.Unforgeability.strongUnforgeabilityBound
      hash enc budget qs (Interval.full h) hv hw adv

/-- The native original-domain PRF advantage plus the relaxed full-range direct bound. -/
@[expose] noncomputable def powerOfTwoStrongUnforgeabilityBound
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)] [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) : ℝ≥0∞ :=
  prf.prfAdvantage (randgenPRFReduction hash enc p budget adv) +
    GXMSS.Interval.Unforgeability.powerOfTwoStrongUnforgeabilityBound
      hash enc budget qs (Interval.full h) hv hw adv

/-- Complete strong unforgeability under a pointwise nonmaximum-output encoding premise. -/
theorem strong_unforgeability_reduction_bound
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)] [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget qs : ℕ)
    (hv : 0 < v) (hw : 0 < w) (hnonmax : enc.NoMaximumOutput)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash p) (hstart : ChainStartSamplingLaw p)
    (hretry : RetrySamplingLaw p) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme hash enc prf p budget)
      ProbCompRuntime.probComp adv ≤
      strongUnforgeabilityBound hash enc prf p budget qs hv hw adv := by
  have hbase := GXMSS.Interval.Unforgeability.strong_unforgeability_reduction_bound
    hash enc budget qs (Interval.full h) hv hw hnonmax adv hqueries
  have hcomplete : SyncSignatureAlg.strongUnforgeableAdvantage (GXMSS.scheme hash enc budget)
      ProbCompRuntime.probComp adv ≤
      GXMSS.Interval.Unforgeability.strongUnforgeabilityBound
        hash enc budget qs (Interval.full h) hv hw adv := by
    simpa only [SyncSignatureAlg.strongUnforgeableAdvantage,
      GXMSS.Interval.strongUnforgeableExperiment_full] using hbase
  exact (adaptive_strong_additive_bound hash enc prf p budget adv hseed hstart hretry).trans
    (add_le_add_right hcomplete _)

/-- The complete endpoint with relaxed power-of-two coefficients and the same native PRF hop. -/
theorem strong_unforgeability_power_of_two_reduction_bound
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)] [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (budget qs : ℕ)
    (hv : 0 < v) (hw : 0 < w) (hnonmax : enc.NoMaximumOutput)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash p) (hstart : ChainStartSamplingLaw p)
    (hretry : RetrySamplingLaw p) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme hash enc prf p budget)
      ProbCompRuntime.probComp adv ≤
      powerOfTwoStrongUnforgeabilityBound hash enc prf p budget qs hv hw adv := by
  have hsharp := strong_unforgeability_reduction_bound hash enc prf p budget qs hv hw hnonmax adv
    hqueries hseed hstart hretry
  have hle := strongUnforgeabilityBound_le_powerOfTwoStrongUnforgeabilityBound
    hash enc budget qs (Interval.full h) hv hw adv
  exact hsharp.trans (add_le_add_right hle _)

/-- Two distinct global codewords derive all complete sharp-bound encoding premises. -/
theorem strong_unforgeability_reduction_bound_of_two_codewords
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.PRFDerived.Interpretation PP H R Response)
    (budget qs : ℕ)
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash projection) (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme hash enc prf projection budget)
      ProbCompRuntime.probComp adv ≤
      strongUnforgeabilityBound hash enc prf projection budget qs hv hw adv := by
  intro hv hw
  exact strong_unforgeability_reduction_bound hash enc prf projection budget qs hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) adv hqueries hseed hstart hretry

/-- Two distinct global codewords also give the relaxed complete PRF endpoint. -/
theorem strong_unforgeability_power_of_two_reduction_bound_of_two_codewords
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.PRFDerived.Interpretation PP H R Response)
    (budget qs : ℕ)
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash projection) (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme hash enc prf projection budget)
      ProbCompRuntime.probComp adv ≤
      powerOfTwoStrongUnforgeabilityBound hash enc prf projection budget qs hv hw adv := by
  intro hv hw
  exact strong_unforgeability_power_of_two_reduction_bound hash enc prf projection budget qs hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) adv hqueries hseed hstart hretry

/-- The native PRF hop adds one advantage to the five direct complete-tree terms. -/
theorem strong_unforgeability_combined_chain_bound [SampleableType Response]
    [DecidableEq (GXMSS.PRFDerived.Query PP M h v)]
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (GXMSS.Signature R H h v)]
    (P : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query PP M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation PP H R Response) (K qs : ℕ)
    (hv : 0 < v) (hw : 0 < w)
    (hnonmax : enc.NoMaximumOutput)
    (A : SyncSignatureAlg.UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) (hq : SyncSignatureAlg.SigningQueryBound qs A)
    (hseed : PublicSeedSamplingLaw P p) (hstart : ChainStartSamplingLaw p)
    (hretry : RetrySamplingLaw p) :
    SyncSignatureAlg.strongUnforgeableAdvantage (GXMSS.PRFDerived.scheme P enc prf p K)
        ProbCompRuntime.probComp A ≤
      prf.prfAdvantage (randgenPRFReduction P enc p K A) +
        GXMSS.Interval.Unforgeability.combinedChainStrongUnforgeabilityBound
          P enc K qs (Interval.full h) hv hw A := by
  exact (adaptive_strong_additive_bound P enc prf p K A hseed hstart hretry).trans
    (add_le_add_right (GXMSS.Unforgeability.strong_unforgeability_combined_chain_bound
      P enc K qs hv hw hnonmax A hq) _)

end GXMSS.PRFDerived.Unforgeability
