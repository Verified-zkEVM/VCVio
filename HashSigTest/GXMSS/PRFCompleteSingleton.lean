/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.PRFDerivedUnforgeability
public import HashSigTest.GXMSS.PRFIdealization
import VCVio.OracleComp.Coinductive.DynSystem
import all HashSigTest.GXMSS.ActiveSecurity

/-!
# Original-domain singleton complete PRF endpoint

The height-zero singleton code has a nonmaximum output and no two distinct codewords. Its actual
altered-OTS adversary applies to the two-law native complete endpoint with one consumed epoch.
-/

public section
namespace GXMSS.PRFCompleteSingletonProbe
open OracleComp OracleSpec GXMSS.PRFDerived.Unforgeability

/-- Captured evaluator keys on the complete-tree input domain. -/
@[expose] def prf : PRFScheme Bool (GXMSS.PRFDerived.Query Unit 0 1) Bool where
  keygen := (fun i : Fin 3 => decide (i = 0)) <$> ($ᵗ Fin 3)
  eval key _ := key

/-- Whole native idealization requires only the two complete sampling laws. -/
theorem interaction [DecidableEq (GXMSS.PRFDerived.Query Unit 0 1)] :
    IdealInteractionCorrespondence ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
      PRFIdealizationProbe.projection.toComplete 1 ActiveSecurityProbe.adversary := by
  exact ideal_interaction_correspondence ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
    PRFIdealizationProbe.projection.toComplete 1 ActiveSecurityProbe.adversary
    PRFIdealizationProbe.start_law PRFIdealizationProbe.retry_law

/-- The sharp native endpoint applies although the paper two-codeword premise is false. -/
theorem singleton_core_bound [DecidableEq (GXMSS.PRFDerived.Query Unit 0 1)] :
    SyncSignatureAlg.strongUnforgeableAdvantage
      (GXMSS.PRFDerived.scheme ActiveSecurityProbe.hash ActiveSecurityProbe.encoding prf
        PRFIdealizationProbe.projection.toComplete 1)
      ProbCompRuntime.probComp ActiveSecurityProbe.adversary ≤
      strongUnforgeabilityBound ActiveSecurityProbe.hash ActiveSecurityProbe.encoding prf
        PRFIdealizationProbe.projection.toComplete 1 1 (by decide) (by decide)
        ActiveSecurityProbe.adversary := by
  exact strong_unforgeability_reduction_bound ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
    prf PRFIdealizationProbe.projection.toComplete 1 1 (by decide) (by decide)
    ActiveSecurityProbe.singleton_nonmaximum ActiveSecurityProbe.adversary
    ActiveSecurityProbe.one_request PRFIdealizationProbe.start_law
    PRFIdealizationProbe.retry_law

/-- Height zero charges one start and one retry, with no frontier call. -/
theorem two_function_queries :
    IsQueryBoundP (randgenPRFReduction ActiveSecurityProbe.hash ActiveSecurityProbe.encoding
      PRFIdealizationProbe.projection.toComplete 1 ActiveSecurityProbe.adversary)
      (fun query => query.isRight = true) 2 := by
  exact randgenPRFReduction_functionQuery_bound ActiveSecurityProbe.hash
    ActiveSecurityProbe.encoding PRFIdealizationProbe.projection.toComplete 1 1
    ActiveSecurityProbe.adversary ActiveSecurityProbe.one_request

private abbrev CompleteInput := GXMSS.PRFDerived.Query Unit 0 1

private def falseAnswers : OracleHandler (PRFScheme.PRFOracleSpec CompleteInput Bool) :=
  OracleHandler.ofFn fun
    | .inl n => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))
    | .inr _ => false

/-- Even though attempt zero encodes successfully, the distinguisher asks both retry inputs.
The preceding call fetches the start for the single chain at epoch zero; the public parameter is
sampled, not queried. -/
private theorem eager_retry_trace :
    (transcript falseAnswers (randgenPRFReduction ActiveSecurityProbe.hash
      ActiveSecurityProbe.encoding PRFIdealizationProbe.projection.toComplete 2
      ActiveSecurityProbe.adversary)).map Sigma.fst =
      [.inr (.start 0 0 : CompleteInput), .inr (.retry 0 () 0), .inr (.retry 0 () 1)] := by
  have hparam : (liftM (HashInstance.thf ActiveSecurityProbe.hash).seedGen : OracleComp
      (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query Unit 0 1) Bool) Unit) =
      pure () := rfl
  unfold randgenPRFReduction adaptiveInteraction
  simp only [GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction,
    GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme, hparam,
    GXMSS.Interval.PRFDerived.Unforgeability.keyMaterialQueries,
    GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries_full, pure_bind]
  repeat' erw [transcript_queryBind]
  erw [transcript_pure]
  rfl

end GXMSS.PRFCompleteSingletonProbe
