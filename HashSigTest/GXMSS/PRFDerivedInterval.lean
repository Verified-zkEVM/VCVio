/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.PRFDerivedScheme
public import HashSigTest.GXMSS.PRFDerivedScheme
import all HashSig.GXMSS.Chain
import all HashSig.GXMSS.Merkle

/-!
# Interval PRF-derived signing controls

Active signing retains first-success evidence, while an inactive request records its spent epoch
and returns failure without a retry prefix. Retry coordinates use the complete-query embedding.
-/

public section
namespace GXMSS.PRFIntervalProbe
open GXMSS.Probe GXMSS.IntervalMerkle

/-- A nonempty interior interval has both active and inactive epochs. -/
@[expose] def interior : Interval 3 := ⟨2, 4, by decide⟩

/-- Frontier and complete coordinates share one response type and one evaluator key. -/
@[expose] def evaluate :
    GXMSS.Interval.PRFDerived.Evaluator Bool Unit Unit (List ℕ × Bool) 3 1
  | key, .complete query => sharedSeedEvaluator key query
  | _, .filler _ _ _ => ([777], false)

/-- The filler projection is additional to the three complete projections. -/
@[expose] def projection :
    GXMSS.Interval.PRFDerived.Interpretation Unit (List ℕ) Bool (List ℕ × Bool) where
  toComplete := sharedSeedInterpretation
  fillerDigest := Prod.fst

/-- An active interval signature retains the same successful attempt and consumed prefix. -/
theorem active_prefix :
    let transition := GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
      evaluate projection 3 interior true 2 ()
    transition.result.attempt? = some 2 ∧ transition.result.consumed = [false, true] ∧
      transition.epoch = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- An inactive epoch returns failure without consuming a randomizer. -/
theorem inactive_prefix :
    let transition := GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
      evaluate projection 3 interior true 0 ()
    transition.result.output = none ∧ transition.result.consumed = [] ∧
      transition.epoch = 0 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Signing at the active epoch three, which is not the first of the interval, returns a
signature, and it verifies under the derived public key, whose root uses the fillers. -/
theorem active_signature_verifies :
    ∃ signature, (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true 3 ()).output = some signature ∧
      GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.Interval.PRFDerived.keys (ChainProbe.traceInstance 3 3) interior
          evaluate projection true).1 3 () signature = true := by
  have hsome : (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
      evaluate projection 3 interior true 3 ()).output.isSome = true := rfl
  obtain ⟨signature, hsig⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨signature, hsig,
    GXMSS.Interval.PRFDerived.verify_of_run_output _ _ _ _ _ _ _ _ _ _ hsig⟩

/-- The signature of epoch three is rejected at the active epoch four. -/
theorem active_signature_other_epoch :
    (GXMSS.Interval.PRFDerived.run (ChainProbe.traceInstance 3 3) enc
        evaluate projection 3 interior true 3 ()).output.map
      (GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.Interval.PRFDerived.keys (ChainProbe.traceInstance 3 3) interior
          evaluate projection true).1 4 ()) = some false := by
  decide

end GXMSS.PRFIntervalProbe
