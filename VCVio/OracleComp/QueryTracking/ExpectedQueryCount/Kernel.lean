/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
public import PolyFun.PFunctor.Free.Measure.StatefulExpectedCharge

/-!
# Expected query count under a stateful kernel

The joint distribution of the answer and next state determines the expected count. A failed
request still incurs its incoming charge. Only successful steps contribute continuations.
-/

public section

open MeasureTheory OracleSpec
open scoped ENNReal

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α σ : Type} {m : Type → Type*}
  [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  [∀ t, MeasurableSpace (spec t)] [MeasurableSpace σ]
  [∀ t, DiscreteMeasurableSpace (spec t × σ)]

/-- For discrete joint outcomes, matching a handler's one-step laws identifies the expected
count with PolyFun's stateful expected charge, without a losslessness assumption. -/
theorem expectedSimulatedQueryCount_eq_wpFold (so : QueryImpl spec (StateT σ m))
    (charged : ι → Prop) [DecidablePred charged] (oa : OracleComp spec α)
    (K : PFunctor.KernelHandler spec.toPFunctor σ)
    (hK : ∀ t s, 𝒟[(so t).run s] = K t s) (s : σ) :
    expectedSimulatedQueryCount so charged oa s =
      PFunctor.FreeM.wpFold (PFunctor.OpSpec.statefulExpectedCharge K
        (fun t _ => if charged t then 1 else 0)) oa (fun _ _ => 0) s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => rfl
  | query_bind t k ih =>
    rw [expectedSimulatedQueryCount_query_bind, lintegral_id_evalDist_map, hK]
    simp_rw [ih]
    rfl

end OracleComp
