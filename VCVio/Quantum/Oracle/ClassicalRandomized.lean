/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Classical randomized algorithms in the sequential QROM

Private uniform samples become local coins on the trivial register, and each function query
becomes one ordinary quantum basis call. A single sampled function answers every adaptive query.
The resulting output law is the classical lazy random-oracle law, including its private coins.
Only function queries count against the quantum query budget. Source and result types lie in
`Type`, following the classical simulation API.
-/

public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal Kronecker

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- Uniform private coins together with ordinary quantum basis calls to the function oracle. -/
@[expose, simps]
noncomputable def classicalRandomizedImpl :
    QueryImpl (unifSpec + (X →ₒ Y))
      (QComp (qromSpec X Y) (QReg.of Unit) (QReg.of Unit)) where
  toFun t := match t with
    | .inl n => QComp.coinImpl (qromSpec X Y) (QReg.of Unit) n
    | .inr t => classicalQuery (Y := Y) t

end Quantum

namespace OracleComp

open Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- Run a classical randomized algorithm using local private coins and one ordinary quantum
basis call per function query, on the trivial register. -/
@[expose]
noncomputable def toQuantumRandomized (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    QComp (qromSpec X Y) (QReg.of Unit) (QReg.of Unit) α :=
  oa.toQuantumAt classicalRandomizedImpl

/-- A classical return embeds as a quantum return without an oracle call. -/
@[simp]
theorem toQuantumRandomized_pure (a : α) :
    (pure a : OracleComp (unifSpec + (X →ₒ Y)) α).toQuantumRandomized =
      QuantumComp₂.pure a := rfl

/-- A classical call and its adaptive continuation embed through the randomized interpreter. -/
@[simp]
theorem toQuantumRandomized_query_bind (t : ℕ ⊕ X)
    (k : (unifSpec + (X →ₒ Y)).Range t → OracleComp (unifSpec + (X →ₒ Y)) α) :
    (liftM ((unifSpec + (X →ₒ Y)).query t) >>= k).toQuantumRandomized =
      (classicalRandomizedImpl t).bind fun y ↦ (k y).toQuantumRandomized :=
  toQuantumAt_query_bind classicalRandomizedImpl t k

/-- Classical randomized algorithms give lossless quantum programs. -/
theorem lossless_toQuantumRandomized (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    oa.toQuantumRandomized.Lossless .instruments :=
  lossless_toQuantumAt (fun
    | .inl n => QComp.lossless_coinImpl n
    | .inr t => lossless_classicalQuery t) oa

/-- A bound counting only classical function queries transfers without charging private coins. -/
theorem IsQueryBoundP.isQueryBound_toQuantumRandomized
    {oa : OracleComp (unifSpec + (X →ₒ Y)) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t ↦ t.isRight = true) n) :
    oa.toQuantumRandomized.IsQueryBound (fun _ ↦ n) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact QuantumComp₂.isQueryBound_pure a _
  | query_bind t k ih =>
    obtain ⟨hn, hk⟩ := (isQueryBoundP_query_bind_iff ..).mp h
    rw [toQuantumRandomized_query_bind]
    rcases t with m | t
    · exact (QComp.isQueryBound_act_bind_iff _ _ _).mpr fun y ↦ ih y (hk y)
    · have hn : 0 < n := hn.resolve_left (by simp)
      exact (QuantumComp₂.isQueryBound_bind (isQueryBound_classicalQuery (Y := Y) t)
        fun y ↦ ih y (hk y)).mono fun _ ↦ (Nat.add_sub_of_le hn).le

end OracleComp

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- The complete fixed-function run is the local-coin embedding of the classical fixed-table
execution. All adaptive classical continuations remain intact. -/
theorem run_toQuantumRandomized (H : X → Y)
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    (additiveOracleRuntime H).run₂ .instruments oa.toQuantumRandomized =
      (additiveOracleRuntime H).run₂ .instruments
        ((simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) oa).toQuantumAt
          (QComp.coinImpl (qromSpec X Y) (QReg.of Unit))) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [toQuantumRandomized_query_bind, simulateQ_bind, simulateQ_spec_query,
      QuantumRuntime.run₂_bind]
    rcases t with n | t
    · change _ = (additiveOracleRuntime H).run₂ .instruments
        ((liftM (unifSpec.query n) >>= _ : ProbComp α).toQuantumAt _)
      rw [toQuantumAt_query_bind, QuantumRuntime.run₂_bind]
      exact congrArg _ (funext ih)
    · exact (congrArg (SubInstrument.bind · _) (run_classicalQuery H t)).trans
        ((SubInstrument.pure_bind _ _).trans (ih _))

/-- At a fixed function, the quantum embedding has the classical fixed-table output measure. -/
theorem evalDist_additiveOracleRuntime_toQuantumRandomized [MeasurableSpace α] (H : X → Y)
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    (additiveOracleRuntime H).evalDist₂ .instruments oa.toQuantumRandomized (SubState.basis ()) =
      𝒟[simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) oa] := by
  rw [QuantumRuntime.evalDist₂, run_toQuantumRandomized,
    outcomeMeasure_run₂_toQuantumAt_coinImpl, SubState.trace_re_prod, SubState.trace_basis,
    trace_re_additiveOracleRuntime_init, Complex.one_re, one_mul, ENNReal.ofReal_one, one_smul]

section Sampled

variable [SampleableType (X → Y)]

/-- The sequential QROM embedding samples one function for the whole classical randomized
execution, keeping private uniform samples local. -/
theorem qromEvalDist₂_toQuantumRandomized [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    qromEvalDist₂ .instruments oa.toQuantumRandomized (SubState.basis ()) =
      𝒟[$ᵗ (X → Y) >>= fun H ↦ simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) oa] := by
  let : MeasurableSpace (X → Y) := ⊤
  rw [qromEvalDist₂, sampledEvalDist₂_eq_bind_uniformSample, evalDist_bind_of_discrete]
  congr 1
  funext H
  exact evalDist_additiveOracleRuntime_toQuantumRandomized H oa

/-- The sequential QROM law of a classical randomized algorithm equals its lazily cached
classical random-oracle law. No resource bound is required. -/
theorem qromEvalDist₂_toQuantumRandomized_eq_randomOracle [SampleableType Y]
    [MeasurableSpace α] (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    qromEvalDist₂ .instruments oa.toQuantumRandomized (SubState.basis ()) =
      𝒟[(simulateQ (X →ₒ Y).romImpl oa).run' ∅] := by
  rw [qromEvalDist₂_toQuantumRandomized,
    OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [OracleComp.completeTable_empty]

end Sampled

end Quantum
