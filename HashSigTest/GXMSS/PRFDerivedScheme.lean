/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerivedScheme
public import HashSigTest.GXMSS.Scheme

/-!
# PRF-derived generalized XMSS examples

A small keyed function whose chain starts depend on the key, the epoch and the chain, and whose
randomizers fail at the first attempt and succeed at the next two. The tests check which start is
derived where, the order of the derived randomizers, the attempt number and consumed prefix of a
success and of exhaustion, and that the returned signature verifies at its epoch and not at
another.
-/

public section

namespace GXMSS.Probe

/-- A keyed function with responses in `List ℕ × Bool`: a start records the key, the epoch and
the chain, and the randomizer of attempt `a` is `true` exactly for `a = 1` and `a = 2`. -/
@[expose] def sharedSeedEvaluator :
    GXMSS.PRFDerived.Evaluator Bool Unit Unit (List ℕ × Bool) 3 1
  | _, .publicSeed => ([], false)
  | key, .start _ epoch chain => ([if key then 500 else 600, 90 + epoch.val, chain.val], false)
  | _, .retry _ _ _ attempt => ([], attempt == 1 || attempt == 2)

/-- Starts read the first component of a response and randomizers the second. -/
@[expose] def sharedSeedInterpretation :
    GXMSS.PRFDerived.Interpretation Unit (List ℕ) Bool (List ℕ × Bool) where
  publicParameter := fun _ => ()
  chainStart := Prod.fst
  retryRandomizer := Prod.snd

/-- The start of epoch two, chain zero is the response to that start query under the key. -/
theorem shared_seed_start_at_epoch_two :
    (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true).starts 2 0 = [500, 92, 0] ∧
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation false).starts 2 0 = [600, 92, 0] :=
  ⟨rfl, rfl⟩

/-- The derived randomizers are in attempt order. -/
theorem shared_seed_retry_order :
    GXMSS.PRFDerived.retryRandomizers 3 sharedSeedEvaluator
      sharedSeedInterpretation true () 2 () = [false, true, true] := rfl

/-- The first success is at attempt two, and the two randomizers tried are the consumed
prefix; the third derived randomizer is not consumed. -/
theorem shared_seed_retry_success :
    (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 3 true 2 ()).attempt? = some 2 ∧
      (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 3 true 2 ()).consumed = [false, true] :=
  ⟨rfl, rfl⟩

/-- With a budget of one the only draw fails, and it is the whole consumed prefix. -/
theorem shared_seed_budget_below_first_success :
    GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 1 true 2 () = .exhausted [false] := rfl

/-- Every failed randomizer is consumed on exhaustion. -/
theorem shared_seed_nonempty_exhaustion :
    GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [false, false, false] =
      .exhausted [false, false, false] := rfl

/-- A success at the head consumes only the head. -/
theorem shared_seed_first_success :
    (GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [true, false, true]).attempt? =
        some 1 ∧
    (GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [true, false, true]).consumed =
        [true] :=
  ⟨rfl, rfl⟩

/-- The randomizers `signResult` consumes on the success trace are a prefix of the list. -/
example :
    (GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [true, false, true]).consumed <+:
      [true, false, true] :=
  GXMSS.PRFDerived.consumed_signResult_prefix _ _ _ _ _ _

/-- On the success trace, the attempt number is the length of the consumed prefix and is
positive. -/
example {signature attempt consumed}
    (h : GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [true, false, true] =
      .success signature attempt consumed) :
    attempt = consumed.length ∧ 0 < attempt :=
  ⟨GXMSS.PRFDerived.attempt_eq_length_of_signResult_eq_success h,
    GXMSS.PRFDerived.attempt_pos_of_signResult_eq_success h⟩

/-- On the exhaustion trace, every randomizer of the list is consumed. -/
example {consumed}
    (h : GXMSS.PRFDerived.signResult (ChainProbe.traceInstance 3 3) enc
      (GXMSS.PRFDerived.transientCore (ChainProbe.traceInstance 3 3)
        sharedSeedEvaluator sharedSeedInterpretation true) 2 () [false, false, false] =
      .exhausted consumed) :
    consumed = [false, false, false] :=
  GXMSS.PRFDerived.consumed_eq_of_signResult_eq_exhausted h

/-- Signing at epoch two returns a signature, and it verifies at epoch two under the derived
public key. -/
theorem shared_seed_signature_verifies :
    ∃ signature, (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 3 true 2 ()).output = some signature ∧
      GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
          sharedSeedEvaluator sharedSeedInterpretation true).1 2 () signature = true := by
  have hsome : (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
      sharedSeedInterpretation 3 true 2 ()).output.isSome = true := rfl
  obtain ⟨signature, hsig⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨signature, hsig, GXMSS.PRFDerived.verify_of_run_output _ _ _ _ _ _ _ _ _ hsig⟩

/-- The same signature is rejected at epoch three. -/
theorem shared_seed_signature_other_epoch :
    (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 3 true 2 ()).output.map
      (GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
          sharedSeedEvaluator sharedSeedInterpretation true).1 3 ()) = some false := by
  decide

/-- The signature of one key is rejected under the public key of the other. -/
theorem shared_seed_signature_other_key :
    (GXMSS.PRFDerived.run (ChainProbe.traceInstance 3 3) enc sharedSeedEvaluator
        sharedSeedInterpretation 3 true 2 ()).output.map
      (GXMSS.verify (ChainProbe.traceInstance 3 3) enc
        (GXMSS.PRFDerived.keys (ChainProbe.traceInstance 3 3)
          sharedSeedEvaluator sharedSeedInterpretation false).1 2 ()) = some false := by
  decide

end GXMSS.Probe
