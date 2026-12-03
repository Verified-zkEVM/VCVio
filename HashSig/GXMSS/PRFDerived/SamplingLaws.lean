/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerived.Query
public import HashSig.GXMSS.HashInstance
public import VCVio.OracleComp.EvalDist.Measure

/-!
# How uniform responses are read in PRF-derived generalized XMSS

Three predicates on an `Interpretation`: a uniform response, read as a public parameter, has the
distribution of the hash's seed generator, and read as a chain start or as a randomizer it is
uniform. They are the hypotheses under which a random function in place of the PRF gives the
key material and randomizers of the direct scheme.
-/

public section
namespace GXMSS.PRFDerived.Unforgeability
open OracleComp OracleSpec ProbabilityTheory MeasureTheory
variable {PP T X H M R Response : Type} {h w v : ℕ}

/-- A uniform response read as a public parameter has the distribution of the hash's seed
generator. -/
@[expose] def PublicSeedSamplingLaw [SampleableType Response]
    (hash : HashInstance PP T X H h w v)
    (projection : GXMSS.PRFDerived.Interpretation PP H R Response) : Prop :=
  letI : MeasurableSpace PP := ⊤
  𝒟[projection.publicParameter <$> ($ᵗ Response)] =
    𝒟[(HashInstance.thf hash).seedGen]

/-- A uniform response read as a chain start is uniform. -/
@[expose] def ChainStartSamplingLaw [SampleableType Response] [SampleableType H]
    (projection : GXMSS.PRFDerived.Interpretation PP H R Response) : Prop :=
  letI : MeasurableSpace H := ⊤
  𝒟[projection.chainStart <$> ($ᵗ Response)] = 𝒟[$ᵗ H]

/-- A uniform response read as a randomizer is uniform. -/
@[expose] def RetrySamplingLaw [SampleableType Response] [SampleableType R]
    (projection : GXMSS.PRFDerived.Interpretation PP H R Response) : Prop :=
  letI : MeasurableSpace R := ⊤
  𝒟[projection.retryRandomizer <$> ($ᵗ Response)] = 𝒟[$ᵗ R]

end GXMSS.PRFDerived.Unforgeability
