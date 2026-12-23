/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.Schemes.Schnorr.SigmaProtocol
public import VCVio.CryptoFoundations.SigmaProtocol.ChallengeRestriction

/-!
# Schnorr with a chosen finite challenge space

Both transforms consume the same commitment, response algebra, and witness extractor.
An injective map into the scalar field supplies the special-soundness guarantee needed for
extraction. Simulation is proved for the actual new challenge distribution by a bijective
change of the uniformly sampled response, rather than assumed to follow from restriction.
-/

public section

open OracleComp OracleSpec MeasureTheory ProbabilityTheory

namespace Schnorr

variable (F : Type) [Field F] [SampleableType F]
variable (G : Type) [AddCommGroup G] [Module F G]
variable {C : Type}

/-- Simulate a transcript using a challenge in `C` and a uniform scalar response. -/
@[expose]
def restrictedSimTranscript [SampleableType C]
    (g : G) (encode : C → F) (pk : G) : ProbComp (G × C × F) := do
  let c ← $ᵗ C
  let z ← $ᵗ F
  return (z • g - encode c • pk, c, z)

@[simp] theorem restrictedSimTranscript_id (g : G) (pk : G) :
    restrictedSimTranscript F G g id pk = simTranscript F G g pk := rfl

variable [SampleableType G] [DecidableEq G]

/-- Schnorr's original algorithms, with challenges encoded in the scalar field. -/
@[expose]
def restrictedSigma (g : G) (encode : C → F) :
    SigmaProtocol ProbComp G F G F C F (fun pk sk => decide (sk • g = pk)) :=
  (sigma F G g).restrictChallenges encode

@[simp] theorem restrictedSigma_id (g : G) :
    restrictedSigma F G g id = sigma F G g := rfl

/-- Honest Schnorr responses verify for every challenge policy. -/
theorem restrictedSigma_complete (g : G) (encode : C → F) :
    (restrictedSigma F G g encode).PerfectlyComplete :=
  (sigma_complete F G g).restrictChallenges encode

/-- Distinct encoded challenges let the original Schnorr extractor recover a discrete log. -/
theorem restrictedSigma_speciallySound (g : G) (encode : C → F)
    (hinj : Function.Injective encode) :
    (restrictedSigma F G g encode).SpeciallySound :=
  (sigma_speciallySound F G g).restrictChallenges encode hinj

/-- Schnorr has unique responses when scalar multiplication by the generator is injective. -/
theorem restrictedSigma_uniqueResponses (g : G) (encode : C → F)
    (hg : Function.Injective (fun z : F => z • g)) :
    (restrictedSigma F G g encode).UniqueResponses := by
  intro pk pc c z₁ z₂ hv₁ hv₂
  exact hg ((of_decide_eq_true hv₁).trans (of_decide_eq_true hv₂).symm)

/-- The restricted Schnorr simulator has exactly the honest transcript measure on valid keys.
The challenge map need not be injective for this simulation fact. -/
theorem restrictedSigma_hvzk [SampleableType C]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] [MeasurableSpace G]
    (g : G) (encode : C → F) (pk : G) (sk : F) (hkey : sk • g = pk) :
    𝒟[(restrictedSigma F G g encode).realTranscript pk sk] =
      𝒟[restrictedSimTranscript F G g encode pk] := by
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, restrictedSigma,
    SigmaProtocol.restrictChallenges, ChallengeVerifyProtocol.restrictChallenges,
    sigma, restrictedSimTranscript, monad_norm]
  refine EvalDistEq.evalDist_eq <| (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_right _ fun c => ?_)
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.addRight (encode c * sk)).bijective).bind_left
      (fun z => (pure (z • g - encode c • pk, c, z) : ProbComp (G × C × F)))
  simpa [← hkey, add_smul, mul_smul] using h

end Schnorr
