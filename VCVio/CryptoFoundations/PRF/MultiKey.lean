/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.EvalDist.PiSampling
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Replacing independent PRF instances one at a time

For finite input domains the reduction can sample the other ideal functions as tables.
It forwards only queries to its selected instance. The bound counts these forwarded requests,
including repetitions. Building the tables can take time proportional to the domain size.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace PRFScheme

variable {K D R : Type} {n : ℕ} (prf : PRFScheme K D R)
  (A : PRFAdversary (Fin n × D) R)

private def mixed (i : ℕ) (keys : Fin n → K) (fs : Fin n → D → R) (x : Fin n × D) : R :=
  if x.1.val < i then fs x.1 x.2 else prf.eval (keys x.1) x.2

private def route (i : Fin n) (keys : Fin n → K) (fs : Fin n → D → R) :
    QueryImpl (PRFOracleSpec (Fin n × D) R) (OracleComp (PRFOracleSpec D R)) :=
  let fn : QueryImpl (Fin n × D →ₒ R) (OracleComp (PRFOracleSpec D R)) :=
    ⟨fun x => if x.1 = i then functionQuery x.2 else pure (mixed prf i.val keys fs x)⟩
  unifSpec.passthrough + fn

private def runTable {X : Type} (B : PRFAdversary X R) (f : X → R) : ProbComp Bool :=
  simulateQ (unifFwdAnswerImpl (spec := X →ₒ R) (QueryImpl.ofFn f)) B

variable [SampleableType (Fin n → D → R)]

/-- Forward instance `i` to the single-key challenger. Earlier instances are independent
random functions, and later instances use independently sampled keys. -/
noncomputable def multiKeyStep (i : Fin n) :
    OracleComp (PRFOracleSpec D R) Bool := do
  let keys ← liftM (prf.multiKey (Fin n)).keygen
  let fs ← liftM ($ᵗ (Fin n → D → R) : ProbComp _)
  simulateQ (route prf i keys fs) A

/-- A cap on all candidate calls also bounds calls forwarded by a step. -/
theorem multiKeyStep_bound (i : Fin n) {q : ℕ} (h : A.IsQueryBoundP (·.isRight) q) :
    (prf.multiKeyStep A i).IsQueryBoundP (·.isRight) q := by
  unfold multiKeyStep
  refine isQueryBoundP_bind_le (isQueryBoundP_liftM_isRight _) (m := q) (fun keys _ => ?_)
    (by simp)
  refine isQueryBoundP_bind_le (isQueryBoundP_liftM_isRight _) (m := q) (fun fs _ => ?_)
    (by simp)
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  refine isChargeBound_simulateQ ?_ h
  intro t
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with t | x
  · exact isQueryBoundP_liftM_isRight _
  · simp only [route, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, Sum.isRight_inr,
      ite_true]
    split
    · exact isQueryBoundP_functionQuery _
    · exact isQueryBoundP_pure _ _ _

private noncomputable def hybrid (i : ℕ) : ProbComp Bool := do
  let keys ← (prf.multiKey (Fin n)).keygen
  let fs ← $ᵗ (Fin n → D → R)
  runTable A (mixed prf i keys fs)

private theorem run_step (i : Fin n) (f : D → R) :
    runTable (prf.multiKeyStep A i) f = (do
      let keys ← (prf.multiKey (Fin n)).keygen
      let fs ← $ᵗ (Fin n → D → R)
      runTable A (fun x => if x.1 = i then f x.2 else mixed prf i.val keys fs x)) := by
  simp only [runTable, multiKeyStep, simulateQ_bind, simulateQ_unifFwdAnswerImpl_liftM,
    ← QueryImpl.simulateQ_compose]
  refine bind_congr fun keys => bind_congr fun fs => ?_
  congr 1
  ext (t | x)
  · exact simulateQ_unifFwdAnswerImpl_liftM (spec := D →ₒ R) (QueryImpl.ofFn f)
      (liftM (unifSpec.query t))
  · by_cases hx : x.1 = i <;>
      simp [route, QueryImpl.passthrough_add, unifFwdAnswerImpl, functionQuery, hx]
    rfl

private theorem real_step (i : Fin n) :
    𝒟[prf.prfRealExperiment (prf.multiKeyStep A i)] = 𝒟[hybrid prf A i.val] := by
  let G := fun keys : Fin n → K =>
    ($ᵗ (Fin n → D → R) : ProbComp _) >>= fun fs => runTable A (mixed prf i.val keys fs)
  let := Fintype.finEnum (Fin n)
  have hr := ((FinEnum.mPi_resample (fun _ : Fin n => prf.keygen) i).bind_left G).evalDist_eq
  simp only [bind_assoc, pure_bind] at hr
  refine Eq.trans ?_ hr
  refine Eq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap prf.keygen
    (prf.multiKey (Fin n)).keygen (fun k keys => G (Function.update keys i k))).evalDist_eq
  apply congrArg (fun p : ProbComp Bool => 𝒟[p])
  refine bind_congr fun k => ?_
  change runTable (prf.multiKeyStep A i) (prf.eval k) = _
  rw [run_step]
  refine bind_congr fun keys => bind_congr fun fs => ?_
  apply congrArg (runTable A)
  funext x
  by_cases hx : x.1 = i
  · simp [mixed, hx]
  · simp [mixed, hx]

private theorem start :
    𝒟[(prf.multiKey (Fin n)).prfRealExperiment A] = 𝒟[hybrid prf A 0] := by
  unfold prfRealExperiment hybrid
  apply evalDist_bind_congr_of_support
  intro keys _
  unfold mixed
  simp only [Nat.not_lt_zero, ite_false]
  exact (OracleComp.evalDist_bind_const _ _).symm

private theorem ideal_table {X : Type} [DecidableEq X] [Finite X] [SampleableType R]
    [SampleableType (X → R)] (B : PRFAdversary X R) :
    𝒟[prfIdealExperiment B] = 𝒟[($ᵗ (X → R) : ProbComp _) >>= runTable B] := by
  refine (evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := X →ₒ R) B ∅).trans ?_
  apply congrArg (fun p : ProbComp Bool => 𝒟[p])
  refine bind_congr fun g => ?_
  rw [completeTable_empty]
  rfl

variable [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]

private theorem ideal_step (i : Fin n) :
    𝒟[prfIdealExperiment (prf.multiKeyStep A i)] = 𝒟[hybrid prf A (i.val + 1)] := by
  let : MeasurableSpace (D → R) := ⊤
  rw [ideal_table]
  simp_rw [show runTable (prf.multiKeyStep A i) = _ from funext (run_step prf A i)]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).evalDist_eq.trans ?_
  unfold hybrid
  apply evalDist_bind_congr_of_support
  intro keys _
  refine Eq.trans ?_ (evalDist_bind_bind_update ($ᵗ (D → R) : ProbComp _)
    ($ᵗ (Fin n → D → R)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample i (fun fs => runTable A (mixed prf (i.val + 1) keys fs)))
  apply congrArg (fun p : ProbComp Bool => 𝒟[p])
  refine bind_congr fun f => bind_congr fun fs => ?_
  apply congrArg (runTable A)
  funext x
  by_cases hx : x.1 = i
  · simp [mixed, hx]
  · have hlt : x.1.val < i.val + 1 ↔ x.1.val < i.val := by omega
    simp [mixed, hx, hlt]

variable [SampleableType (Fin n × D → R)]

omit [SampleableType (D → R)] in
private theorem finish :
    𝒟[prfIdealExperiment A] = 𝒟[hybrid prf A n] := by
  let : MeasurableSpace (Fin n → D → R) := ⊤
  let : MeasurableSpace (Fin n × D → R) := ⊤
  rw [ideal_table]
  unfold hybrid
  unfold mixed
  simp only [Fin.isLt, ite_true]
  rw [OracleComp.evalDist_bind_const]
  exact (evalDist_bind_bijective_uniform_cross ($ᵗ (Fin n → D → R) : ProbComp _)
    ($ᵗ (Fin n × D → R)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample _ (Equiv.curry (Fin n) D R).symm.bijective
    (runTable A)).symm

/-- The advantage against independent keys is at most the sum of single-key advantages of
the named reductions. This includes the empty family. -/
theorem multiKey_advantage_le_sum :
    (prf.multiKey (Fin n)).prfAdvantage A ≤
      ∑ i : Fin n, prf.prfAdvantage (prf.multiKeyStep A i) := by
  unfold prfAdvantage
  rw [start, finish]
  refine (Measure.boolDist_le_sum_range (fun j => 𝒟[hybrid prf A j]) n).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [real_step, ideal_step]

/-- A uniform single-key bound incurs a factor of `n`.
The security premise need only cover reductions with the original candidate-query cap. -/
theorem multiKey_advantage_le_mul {q : ℕ} {ε : ℝ≥0∞}
    (h : A.IsQueryBoundP (·.isRight) q)
    (hstep : ∀ B : PRFAdversary D R, B.IsQueryBoundP (·.isRight) q → prf.prfAdvantage B ≤ ε) :
    (prf.multiKey (Fin n)).prfAdvantage A ≤ n * ε := by
  refine (prf.multiKey_advantage_le_sum A).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hstep _ (prf.multiKeyStep_bound A i h)

end PRFScheme
