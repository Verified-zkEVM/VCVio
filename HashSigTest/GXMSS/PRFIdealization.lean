/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.PRFDerivedUnforgeability
public import HashSigTest.GXMSS.ActiveSecurity
import HashSigTest.GXMSS.SplicedView

/-!
# Empty-frontier projection controls

A constant filler projection satisfies the full-range theorem because the frontier is empty.
On the interval of epochs three and four, it fails the law at the leaf for epoch two. Projecting
the full Boolean response instead gives the direct signing interaction on this proper interval.
-/

public section
namespace GXMSS.PRFIdealizationProbe
open OracleComp OracleSpec GXMSS.IntervalMerkle
open GXMSS.Interval.PRFDerived.Unforgeability

/-- Uniform Boolean starts, unit seed/retry projections and a constant false filler. -/
@[expose] def projection : GXMSS.Interval.PRFDerived.Interpretation Unit Bool Unit Bool where
  publicParameter := fun _ => ()
  chainStart := id
  retryRandomizer := fun _ => ()
  fillerDigest := fun _ => false

/-- The actual seed sampler is the unit projection. -/
theorem seed_law : PublicSeedSamplingLaw ActiveSecurityProbe.hash projection := by
  simp [PublicSeedSamplingLaw, GXMSS.PRFDerived.Unforgeability.PublicSeedSamplingLaw,
    projection, ActiveSecurityProbe.hash]

/-- The queried start projection has exactly the native Boolean law. -/
theorem start_law : ChainStartSamplingLaw projection := by
  simp [ChainStartSamplingLaw, GXMSS.PRFDerived.Unforgeability.ChainStartSamplingLaw, projection]

/-- Unit retries have the native unit law. -/
theorem retry_law : RetrySamplingLaw projection := by
  let : MeasurableSpace Unit := ⊤
  have hu : 𝒟[$ᵗ Unit] = MeasureTheory.Measure.dirac () := by
    apply MeasureTheory.Measure.ext_of_singleton
    rintro ⟨⟩
    simp
  simpa [RetrySamplingLaw, GXMSS.PRFDerived.Unforgeability.RetrySamplingLaw, projection]
    using hu.symm

/-- The omitted global filler law is actually false in this fixture. -/
theorem no_global_filler : ¬ FillerSamplingLaw projection := by
  intro h
  let : MeasurableSpace Bool := ⊤
  change 𝒟[(fun _ : Bool => false) <$> ($ᵗ Bool)] = 𝒟[$ᵗ Bool] at h
  have htrue := congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) h
  norm_num at htrue
  have hn : (2 : ENNReal)⁻¹ ≠ 0 := by simp
  exact hn htrue.symm

/-- The full interval imposes no law at an unqueried filler coordinate. -/
theorem used_filler : UsedFillerSamplingLaw (Interval.full 0) projection :=
  usedFillerSamplingLaw_full projection

/-- Actual full-interaction idealization applies despite the false global filler premise. -/
theorem native_interaction :
    IdealInteractionCorrespondence ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
      projection 1 (Interval.full 0) ActiveSecurityProbe.adversary := by
  exact ideal_interaction_correspondence_of_used_frontier ActiveSecurityProbe.hash
    ActiveSecurityProbe.encoding projection 1 (Interval.full 0) ActiveSecurityProbe.adversary
    seed_law start_law retry_law used_filler

/-- The whole returned strong-game measure also needs no global filler law at full range. -/
theorem native_strong_measure :
    𝒟[PRFScheme.prfIdealExperiment (prfReduction ActiveSecurityProbe.hash
      ActiveSecurityProbe.encoding projection 1 (Interval.full 0) ActiveSecurityProbe.adversary)] =
      𝒟[(GXMSS.Interval.scheme ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
        1 (Interval.full 0)).strongUnforgeableExperiment ActiveSecurityProbe.adversary] := by
  exact ideal_adaptive_strong_correspondence_of_used_frontier ActiveSecurityProbe.hash
    ActiveSecurityProbe.encoding projection 1 (Interval.full 0) ActiveSecurityProbe.adversary
    seed_law start_law retry_law used_filler

/-- Epoch two is an inactive boundary leaf of the interval from three to four. -/
private theorem biased_filler_rejected :
    ¬UsedFillerSamplingLaw SplicedViewProbe.middle projection :=
  fun h => no_global_filler (h ⟨(0, 2), by decide⟩)

/-- Both the chain-start and the filler projections return the full uniform Boolean response. -/
private def uniformFillers : GXMSS.Interval.PRFDerived.Interpretation Unit Bool Unit Bool :=
  { projection with fillerDigest := id }

/-- A nonempty frontier requires the filler law even though the signing queries remain adaptive. -/
private theorem interior_interaction :
    IdealInteractionCorrespondence SplicedViewProbe.hash SplicedViewProbe.enc uniformFillers
      1 SplicedViewProbe.middle SplicedViewProbe.adversary := by
  apply ideal_interaction_correspondence_of_used_frontier
  · exact seed_law
  · exact start_law
  · exact retry_law
  · intro _
    simp [FillerSamplingLaw, uniformFillers]

end GXMSS.PRFIdealizationProbe
