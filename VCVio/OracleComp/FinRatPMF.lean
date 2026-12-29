/-
Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.EvalDist.Defs.Measure.FinRatPMF
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Exact Evaluation of `OracleComp` with Rational Weights

This file defines `FinRatPMF.finRatImpl`, a computable handler that answers each query with the
uniform distribution on its answers in `FinRatPMF.Raw`, the monad of finite distributions with
rational weights. It applies when every answer type is inhabited and has a `FinEnum` instance.
Running a computation `oa` as `simulateQ finRatImpl oa` computes its output distribution exactly,
as an array of outcomes with rational weights. The output measure of this evaluation agrees with
the uniform answer semantics of `oa`, and its outcomes of positive weight are exactly the possible
outputs `support oa`. The `FinRatPMF.Demo` namespace has small examples.

## Main definitions

* `FinRatPMF.finRatImpl`: the handler that answers a query `t` with the uniform distribution
  `FinRatPMF.Raw.uniform` on `spec.Range t`.

## Main statements

* `FinRatPMF.finRatImpl.evalDist_simulateQ`: under `UniformAnswerMeasure spec`, the measure of
  `simulateQ finRatImpl oa` is `𝒟[oa]`.
* `FinRatPMF.finRatImpl.prEvent_simulateQ`: the same for the probability of an event.
* `FinRatPMF.finRatImpl.support_simulateQ`, `FinRatPMF.finRatImpl.finSupport_simulateQ`: the
  outcomes of positive weight of `simulateQ finRatImpl oa` are the possible outputs of `oa`.
-/

@[expose] public section

open OracleSpec OracleComp

universe u v

namespace FinRatPMF

variable {ι : Type u} {spec : OracleSpec ι}

/-- The computable handler that answers each query `t` with `FinRatPMF.Raw.uniform`, the uniform
distribution on `spec.Range t` with rational weights. Run a computation as
`simulateQ finRatImpl oa` to compute its output distribution exactly. -/
@[simps -isSimp]
def finRatImpl [∀ t, Inhabited (spec.Range t)] [∀ t : spec.Domain, FinEnum (spec.Range t)] :
    QueryImpl spec Raw where
  toFun t := Raw.uniform (α := spec.Range t)

namespace finRatImpl

variable [∀ t, Inhabited (spec.Range t)] [∀ t : spec.Domain, FinEnum (spec.Range t)]

section Measure

/-- One query to `finRatImpl` has the uniform measure on `spec.Range t`. -/
@[simp]
lemma evalDist_apply (t : spec.Domain) [MeasurableSpace (spec.Range t)]
    [MeasurableSingletonClass (spec.Range t)] :
    𝒟[finRatImpl (spec := spec) t] = ProbabilityTheory.uniformOn Set.univ :=
  Raw.evalDist_uniform

variable [UniformAnswerMeasure spec]

/-- Under `UniformAnswerMeasure spec`, exact evaluation with `finRatImpl` gives the measure of
`oa`: `𝒟[simulateQ finRatImpl oa] = 𝒟[oa]`. -/
@[simp]
lemma evalDist_simulateQ {α : Type v} [MeasurableSpace α] (oa : OracleComp spec α) :
    𝒟[simulateQ (finRatImpl (spec := spec)) oa] = 𝒟[oa] := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
      let : MeasurableSpace (spec.Range t) := ⊤
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
      simp_rw [ih]
      rw [evalDist_apply, OracleComp.evalDist_liftM_query_uniform]

end Measure

/-- The outcomes of positive weight of `simulateQ finRatImpl oa` are the possible outputs of
`oa`. -/
@[simp] lemma support_simulateQ {α : Type v} [DecidableEq α] (oa : OracleComp spec α) :
    (simulateQ (finRatImpl (spec := spec)) oa).support = support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
      simp [Raw.support_bind, finRatImpl_apply, ih]

/-- The outcomes of positive weight of `simulateQ finRatImpl oa`, as a `Finset`, are
`finSupport oa`. -/
lemma finSupport_simulateQ {α : Type v} [DecidableEq α]
    (oa : OracleComp spec α) :
    (simulateQ (finRatImpl (spec := spec)) oa).support = finSupport oa := by
  apply Finset.coe_injective
  rw [coe_finSupport, support_simulateQ]

end finRatImpl

namespace finRatImpl

/-- An event on the output has the same probability under exact evaluation with `finRatImpl`
as under the uniform answer semantics of `oa`. -/
lemma prEvent_simulateQ {ι : Type u} {spec : OracleSpec.{u, 0} ι}
    [UniformAnswerMeasure spec] [∀ t, Inhabited (spec.Range t)]
    [∀ t : spec.Domain, FinEnum (spec.Range t)]
    {α : Type} (oa : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← simulateQ (finRatImpl (spec := spec)) oa}[p x] = Pr{let x ← oa}[p x] := by
  rw [prEvent_def, prEvent_def, ← simulateQ_map]
  exact congrArg (fun μ : MeasureTheory.Measure Prop => μ {True})
    (evalDist_simulateQ (spec := spec) (p <$> oa))

end finRatImpl

namespace Demo

/-- The enumeration of `Bool` sending `false` to `0` and `true` to `1`, local to the demos. -/
local instance : FinEnum Bool where
  card := 2
  equiv :=
    { toFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
      invFun := fun i => i.val = 1
      left_inv := by
        intro b
        cases b <;> rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  decEq := inferInstance

instance : (t : coinSpec.Domain) → FinEnum (coinSpec.Range t) := by
  intro t
  change FinEnum Bool
  infer_instance

/-- The exclusive or of two independent fair coins, which is again a fair coin. -/
def xorTwoCoins : FinRatPMF.Raw Bool := do
  let b1 ← FinRatPMF.Raw.coin
  let b2 ← FinRatPMF.Raw.coin
  pure (b1 != b2)

/-- The number of heads among three independent fair coins, a binomial count with three trials
of success probability `1/2`. -/
def threeCoinCount : FinRatPMF.Raw Nat := do
  let b1 ← FinRatPMF.Raw.coin
  let b2 ← FinRatPMF.Raw.coin
  let b3 ← FinRatPMF.Raw.coin
  pure (cond b1 1 0 + cond b2 1 0 + cond b3 1 0)

/-- The number of heads among two queries to the coin oracle, as an oracle program for
`finRatImpl` to evaluate exactly. -/
def twoCoinQueries : OracleComp coinSpec Nat := do
  let b1 ← OracleComp.coin
  let b2 ← OracleComp.coin
  pure (cond b1 1 0 + cond b2 1 0)

/-
#eval FinRatPMF.Raw.coin
#eval xorTwoCoins
#eval xorTwoCoins.normalize
#eval threeCoinCount.normalize
#eval! simulateQ (FinRatPMF.finRatImpl (spec := coinSpec)) twoCoinQueries
#eval! (simulateQ (FinRatPMF.finRatImpl (spec := coinSpec)) twoCoinQueries).normalize
#eval! (simulateQ (FinRatPMF.finRatImpl (spec := coinSpec)) twoCoinQueries).normalize.prob 1)
-/

end Demo
end FinRatPMF
