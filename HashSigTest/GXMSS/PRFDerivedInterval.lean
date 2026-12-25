/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.PRFDerivedScheme
public import HashSigTest.GXMSS.PRFDerivedScheme

/-!
# PRF-derived generalized XMSS with an active interval: examples

On the interval `[2, 4]` at height three: signing at an active epoch has the attempt number and
consumed prefix of the complete-tree scheme, signing at an inactive epoch fails without consuming
a randomizer, and a signature returned at the active epoch three verifies there and not at epoch
four.
-/

public section
namespace GXMSS.PRFIntervalProbe
open GXMSS.Probe GXMSS.IntervalMerkle

/-- A nonempty interior interval has both active and inactive epochs. -/
@[expose] def interior : NonemptyInterval (Fin (2 ^ 3)) := ⟨(2, 4), by decide⟩

/-- Frontier and complete coordinates share one response type and one evaluator key. -/
@[expose] def evaluate :
    GXMSS.Interval.PRFDerived.Evaluator Bool Unit (List ℕ × Bool) 3 1
  | key, .complete query => sharedSeedEvaluator key query
  | _, .filler level index => ([7000 + 100 * level.val + index.val], false)

/-- The filler projection is additional to the two complete projections. -/
@[expose] def projection :
    GXMSS.Interval.PRFDerived.Interpretation (List ℕ) Bool (List ℕ × Bool) where
  toComplete := sharedSeedInterpretation
  fillerDigest := Prod.fst

/-- At an active epoch the first success is at attempt two with two randomizers consumed. -/
theorem active_prefix :
    (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true () 2 ()).attempt? = some 2 ∧
      (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true () 2 ()).consumed = [false, true] :=
  ⟨rfl, rfl⟩

/-- At an inactive epoch signing fails without consuming a randomizer. -/
theorem inactive_prefix :
    GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true () 0 () = .exhausted [] := rfl

/-- The filler of a frontier node is the response to the filler query at its height and index. -/
theorem filler_at_frontier_node :
    GXMSS.Interval.PRFDerived.fillers interior evaluate projection true
      ⟨(1, 3), by decide⟩ = [7103] := rfl

/-- Signing at the active epoch three, which is not the first of the interval, returns a
signature, and it verifies under the derived public key, whose root uses the fillers. -/
theorem active_signature_verifies :
    ∃ signature, (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true () 3 ()).output = some signature ∧
      GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.Interval.PRFDerived.keys (ChainProbe.traceInstance 3 3) interior
          evaluate projection true ()).1 3 () signature = true := by
  have hsome : (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
      evaluate projection 3 interior true () 3 ()).output.isSome = true := rfl
  obtain ⟨signature, hsig⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨signature, hsig,
    GXMSS.Interval.PRFDerived.verify_of_run_output _ _ _ _ _ _ _ _ _ _ _ hsig⟩

/-- The signature of epoch three is rejected at the active epoch four. -/
theorem active_signature_other_epoch :
    (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true () 3 ()).output.map
      (GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.Interval.PRFDerived.keys (ChainProbe.traceInstance 3 3) interior
          evaluate projection true ()).1 4 ()) = some false := by
  decide

end GXMSS.PRFIntervalProbe
