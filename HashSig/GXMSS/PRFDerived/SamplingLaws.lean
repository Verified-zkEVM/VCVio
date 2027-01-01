/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerived.Query
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.EvalDist.Measure

/-!
# How uniform responses are read in PRF-derived generalized XMSS

Two predicates on an `Interpretation`: a uniform response, read as a chain start or as a
randomizer, is uniform. They are the hypotheses under which a random function in place of the PRF
gives the chain starts and randomizers of the direct scheme.
-/

public section
namespace GXMSS.PRFDerived.Unforgeability
open OracleComp OracleSpec ProbabilityTheory MeasureTheory
variable {H R Response : Type}

/-- A uniform response read as a chain start is uniform. -/
@[expose] def ChainStartSamplingLaw [SampleableType Response] [SampleableType H]
    (projection : GXMSS.PRFDerived.Interpretation H R Response) : Prop :=
  projection.chainStart <$> ($ᵗ Response) =ᵈ ($ᵗ H : ProbComp H)

/-- A uniform response read as a randomizer is uniform. -/
@[expose] def RetrySamplingLaw [SampleableType Response] [SampleableType R]
    (projection : GXMSS.PRFDerived.Interpretation H R Response) : Prop :=
  projection.retryRandomizer <$> ($ᵗ Response) =ᵈ ($ᵗ R : ProbComp R)

end GXMSS.PRFDerived.Unforgeability
