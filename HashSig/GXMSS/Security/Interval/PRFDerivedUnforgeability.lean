/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Unforgeability
public import HashSig.GXMSS.Security.Interval.Auxiliary.PRFDerivedIdealization

/-!
# PRF-derived interval strong unforgeability

Strong unforgeability of the PRF-derived interval scheme is bounded by the advantage of its
PRF distinguisher plus the ten terms of the direct interval bound. The scheme derives its public
parameter and retry randomizers as well as its secret material. A uniformly sampled PRF response
must project to the hash's seed law, uniform chain starts and uniform retries. The filler
projection must be uniform at each queried frontier node. At full range the frontier is empty.
-/

public section
namespace GXMSS.Interval.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open ProbabilityTheory MeasureTheory
open PRFScheme
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- The public seed, start, retry and used-frontier laws equate the ideal strong game
with the strong game of the direct interval scheme. -/
theorem ideal_adaptive_strong_correspondence_of_used_frontier [SampleableType H]
    [SampleableType R] [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)] [SampleableType Response]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hseed : PublicSeedSamplingLaw hash projection)
    (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : UsedFillerSamplingLaw I projection) :
    𝒟[PRFScheme.prfIdealExperiment
      (prfReduction hash enc projection budget I adv)] =
    𝒟[(intervalScheme hash enc budget I).strongUnforgeableExperiment adv] := by
  let : MeasurableSpace (SyncSignatureAlg.ExperimentResult
    (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) := ⊤
  have hcorr := ideal_interaction_correspondence_of_used_frontier hash enc projection budget I adv
    hseed hstart hretry hfiller
  unfold IdealInteractionCorrespondence at hcorr
  have h := (EvalDistEq.of_evalDist_eq hcorr).map
    (SyncSignatureAlg.strongValid (intervalScheme hash enc budget I))
  unfold prfReduction PRFScheme.prfIdealExperiment SyncSignatureAlg.strongUnforgeableExperiment
  rw [simulateQ_map, StateT.run'_map']
  exact h.evalDist_eq

/-- Four global projection laws give the native ideal strong-game correspondence. -/
theorem ideal_adaptive_strong_correspondence [SampleableType H]
    [SampleableType R] [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)] [SampleableType Response]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hseed : PublicSeedSamplingLaw hash projection)
    (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : FillerSamplingLaw projection) :
    𝒟[PRFScheme.prfIdealExperiment
      (prfReduction hash enc projection budget I adv)] =
    𝒟[(intervalScheme hash enc budget I).strongUnforgeableExperiment adv] := by
  exact ideal_adaptive_strong_correspondence_of_used_frontier hash enc projection budget I adv
    hseed hstart hretry (fun _ => hfiller)

section

variable
    [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)] [SampleableType Response]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))

/-- The PRF distinguishing advantage bounds the increase over the direct signing game. -/
theorem adaptive_strong_additive_bound_of_used_frontier
    (hseed : PublicSeedSamplingLaw hash projection)
    (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : UsedFillerSamplingLaw I projection) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I)
      ProbCompRuntime.probComp adv ≤
    prf.prfAdvantage (prfReduction hash enc projection budget I adv) +
      SyncSignatureAlg.strongUnforgeableAdvantage
        (intervalScheme hash enc budget I) ProbCompRuntime.probComp adv := by
  have hcorr := ideal_adaptive_strong_correspondence_of_used_frontier hash enc projection budget I
    adv hseed hstart hretry hfiller
  have h := Measure.apply_true_le_add_boolDist
    𝒟[prf.prfRealExperiment (prfReduction hash enc projection budget I adv)]
    𝒟[PRFScheme.prfIdealExperiment (prfReduction hash enc projection budget I adv)]
  rw [← PRFScheme.prfAdvantage, prfRealExperiment_prfReduction, hcorr, add_comm] at h
  exact h

/-- Four global projection laws give the additive PRF bound on any interval. -/
theorem adaptive_strong_additive_bound
    (hseed : PublicSeedSamplingLaw hash projection)
    (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : FillerSamplingLaw projection) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I)
      ProbCompRuntime.probComp adv ≤
    prf.prfAdvantage (prfReduction hash enc projection budget I adv) +
      SyncSignatureAlg.strongUnforgeableAdvantage
        (intervalScheme hash enc budget I) ProbCompRuntime.probComp adv := by
  exact adaptive_strong_additive_bound_of_used_frontier hash enc prf projection budget I adv
    hseed hstart hretry (fun _ => hfiller)

end

/-- The named adaptive PRF advantage plus the original-domain ten-term interval bound. -/
@[expose] noncomputable def strongUnforgeabilityBound
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget qs : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (hv : 0 < v) (hw : 0 < w)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) : ℝ≥0∞ :=
  prf.prfAdvantage (prfReduction hash enc projection budget I adv) +
    GXMSS.Interval.Unforgeability.strongUnforgeabilityBound hash enc budget qs I hv hw adv

section

variable
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget qs : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (hv : 0 < v) (hw : 0 < w)

/-- The named PRF advantage adds to the original-domain ten-term interval bound. -/
theorem strong_unforgeability_reduction_bound_of_used_frontier
    (hnonmax : enc.NoMaximumOutput)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash projection) (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : UsedFillerSamplingLaw I projection) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I)
      ProbCompRuntime.probComp adv ≤
      strongUnforgeabilityBound hash enc prf projection budget qs I hv hw adv := by
  unfold strongUnforgeabilityBound
  have hhop := adaptive_strong_additive_bound_of_used_frontier hash enc prf projection budget I adv
    hseed hstart hretry hfiller
  have hgeneric :=
    GXMSS.Interval.Unforgeability.strong_unforgeability_reduction_bound
      hash enc budget qs I hv hw hnonmax adv hqueries
  exact hhop.trans (add_le_add_right hgeneric _)

/-- Four global projection laws give the ten-term direct bound plus the PRF advantage. -/
theorem strong_unforgeability_reduction_bound
    (hnonmax : enc.NoMaximumOutput)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash projection) (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : FillerSamplingLaw projection) :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I)
      ProbCompRuntime.probComp adv ≤
      strongUnforgeabilityBound hash enc prf projection budget qs I hv hw adv := by
  exact strong_unforgeability_reduction_bound_of_used_frontier hash enc prf projection budget qs I
    hv hw hnonmax adv hqueries hseed hstart hretry (fun _ => hfiller)

end

/-- Two global codewords derive the geometry and pointwise encoding premise for the PRF bound. -/
theorem strong_unforgeability_reduction_bound_of_two_codewords
    [SampleableType H] [SampleableType R] [SampleableType Response]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M] [DecidableEq R]
    [DecidableEq (Signature R H h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query PP M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget qs : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (htwo : ∃ x y : Codeword v (2 ^ w), x ∈ enc.code ∧ y ∈ enc.code ∧ x ≠ y)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hqueries : SyncSignatureAlg.SigningQueryBound qs adv)
    (hseed : PublicSeedSamplingLaw hash projection) (hstart : ChainStartSamplingLaw projection)
    (hretry : RetrySamplingLaw projection) (hfiller : FillerSamplingLaw projection) :
    let hv : 0 < v := lt_of_lt_of_le (by decide : 0 < 2) (enc.two_le_length_of_two_codewords htwo)
    let hw : 0 < w := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using enc.two_le_radix_of_two_codewords htwo
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I)
      ProbCompRuntime.probComp adv ≤
      strongUnforgeabilityBound hash enc prf projection budget qs I hv hw adv := by
  intro hv hw
  exact strong_unforgeability_reduction_bound hash enc prf projection budget qs I hv hw
    (enc.noMaximumOutput_of_two_codewords htwo) adv hqueries hseed hstart hretry hfiller

end GXMSS.Interval.PRFDerived.Unforgeability
