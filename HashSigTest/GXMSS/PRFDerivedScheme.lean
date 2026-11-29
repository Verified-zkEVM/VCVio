/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerivedScheme
public import HashSigTest.GXMSS.Scheme
import all HashSig.GXMSS.Chain
import all HashSig.GXMSS.Merkle

/-! # Shared-response PRF-derived construction controls

Typed seed/start/retry coordinates and the concrete retry transcript exercise the shared-response
construction, reusing the direct scheme fixtures.
-/

public section

namespace GXMSS.Probe

/-! ## Shared-seed derived construction -/

/-- A single-domain toy response contains both interpreted values. -/
@[expose] def sharedSeedEvaluator :
    GXMSS.PRFDerived.Evaluator Bool Unit Unit (List ℕ × Bool) 3 1
  | _, .publicSeed => ([], false)
  | _, .start _ epoch _ => ([90 + epoch.val], false)
  | _, .retry _ _ _ attempt => ([], attempt == 1 || attempt == 2)

/-- The query family selects the relevant view of the one response domain. -/
@[expose] def sharedSeedInterpretation :
    GXMSS.PRFDerived.Interpretation Unit (List ℕ) Bool (List ℕ × Bool) where
  publicParameter := fun _ => ()
  chainStart := Prod.fst
  retryRandomizer := Prod.snd

/-- Transient starts use the same public parameter as the public key. -/
theorem shared_seed_start_at_epoch_two :
    (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
      sharedSeedEvaluator sharedSeedInterpretation true).starts 2 0 = [92] := rfl

/-- The derived queries are ordered by their zero-based attempt, including a
later successful value that first-success signing must leave unconsumed. -/
theorem shared_seed_retry_order :
    GXMSS.PRFDerived.retryRandomizers 3 sharedSeedEvaluator
      sharedSeedInterpretation true () 2 () = [false, true, true] := rfl

/-- First success records its one-based attempt and the complete ordered consumed prefix. -/
theorem shared_seed_retry_success :
    let sk := (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
      sharedSeedEvaluator sharedSeedInterpretation true).2
    let transition := GXMSS.PRFDerived.run 3 sharedSeedEvaluator sharedSeedInterpretation
      (ChainProbe.traceInstance 3 3) enc sk 2 ()
    let result := transition.result
    result.attempt? = some 2 ∧
      result.consumed = [false, true] ∧ transition.epoch = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Zero retries return exhaustion while recording the spent epoch. -/
theorem shared_seed_retry_exhaustion :
    let sk := (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
      sharedSeedEvaluator sharedSeedInterpretation true).2
    let transition := GXMSS.PRFDerived.run 0 sharedSeedEvaluator sharedSeedInterpretation
      (ChainProbe.traceInstance 3 3) enc sk 2 ()
    let result := transition.result
    result.output.isNone = true ∧
      result.consumed = [] ∧ transition.epoch = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Every failed retry is retained in the exhaustion transcript. -/
theorem shared_seed_nonempty_exhaustion :
    let sk := GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
      sharedSeedEvaluator sharedSeedInterpretation true
    let result := GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc sk 2 ()
      [false, false, false]
    result.output = none ∧ result.attempt? = none ∧
      result.consumed = [false, false, false] := by
  exact ⟨rfl, rfl, rfl⟩

/-- The first successful draw leaves both later eagerly derived randomizers unconsumed. -/
theorem shared_seed_first_success :
    let sk := GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
      sharedSeedEvaluator sharedSeedInterpretation true
    let result := GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc sk 2 ()
      [true, false, true]
    result.attempt? = some 1 ∧ result.consumed = [true] ∧ result.output.isSome = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Signing at epoch two returns a signature, and it verifies at epoch two under the derived
public key. -/
theorem shared_seed_signature_verifies :
    ∃ signature, (GXMSS.PRFDerived.run 3 sharedSeedEvaluator sharedSeedInterpretation
        (ChainProbe.traceInstance 3 3) enc true 2 ()).output = some signature ∧
      GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
          sharedSeedEvaluator sharedSeedInterpretation true).1 2 () signature = true := by
  have hsome : (GXMSS.PRFDerived.run 3 sharedSeedEvaluator sharedSeedInterpretation
      (ChainProbe.traceInstance 3 3) enc true 2 ()).output.isSome = true := rfl
  obtain ⟨signature, hsig⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨signature, hsig, GXMSS.PRFDerived.verify_of_run_output _ _ _ _ _ _ _ _ _ hsig⟩

/-- The same signature is rejected at epoch three. -/
theorem shared_seed_signature_other_epoch :
    (GXMSS.PRFDerived.run 3 sharedSeedEvaluator sharedSeedInterpretation
        (ChainProbe.traceInstance 3 3) enc true 2 ()).output.map
      (GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
          sharedSeedEvaluator sharedSeedInterpretation true).1 3 ()) = some false := by
  decide

/-- With a budget of one the only draw fails, and it is the whole consumed prefix. -/
theorem shared_seed_budget_below_first_success :
    (GXMSS.PRFDerived.run 1 sharedSeedEvaluator sharedSeedInterpretation
        (ChainProbe.traceInstance 3 3) enc true 2 ()).result =
      .exhausted [false] := rfl

end GXMSS.Probe
