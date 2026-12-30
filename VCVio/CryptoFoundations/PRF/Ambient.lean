/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.CryptoFoundations.Indifferentiability
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# PRF experiments with public parameters and a shared table

The adversary sees the public parameters and has access to the same ambient answers as
evaluation. Evaluation is deterministic for fixed parameters, key and table. The ideal
candidate is an independent lazy function, with a cache separate from the ambient table.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PRFScheme

/-- Key generation releases the first component. Evaluation has access only to the
ambient oracle, so all private randomness is chosen before evaluating the function. -/
structure Ambient {ι : Type} (hs : OracleSpec ι) (PK K D R : Type) where
  /-- Joint public parameters and secret key. -/
  keygen : ProbComp (PK × K)
  /-- The ambient calls made to evaluate one input. -/
  eval : PK → K → D → OracleComp hs R

namespace Ambient

variable {ι PK K D R : Type} {hs : OracleSpec ι}

/-- Interpret the ambient port, retaining private coins and the challenge port. -/
@[expose] def fixTable (table : ∀ i, hs i)
    (A : OracleComp (PRFOracleSpec D R + hs) Bool) : PRFAdversary D R :=
  simulateQ (QueryImpl.id' (PRFOracleSpec D R) +
    (QueryImpl.ofFn (spec := hs) table).liftTarget (OracleComp (PRFOracleSpec D R))) A

/-- Only calls to the candidate count against the resulting single-key adversary's cap. -/
theorem fixTable_bound (table : ∀ i, hs i) {A : OracleComp (PRFOracleSpec D R + hs) Bool}
    {q : ℕ} (h : A.IsChargeBound
      (Sum.elim (fun x => if x.isRight then 1 else 0) (fun _ => 0)) q) :
    (fixTable table A).IsQueryBoundP (·.isRight) q := by
  rw [fixTable, isQueryBoundP_iff_isChargeBound]
  refine isChargeBound_simulateQ ?_ h
  intro t
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | x) | i
  · simp
  · simp
  · exact isQueryBoundP_pure _ _ _

variable (F : Ambient hs PK K D R) (draw : ProbComp (∀ i, hs i))
  (A : PK → OracleComp (PRFOracleSpec D R + hs) Bool)

/-- Expose the ambient requests of the whole real client, including the evaluator's work.
Both sources of requests use the very same port. -/
@[expose] def realProgram (pk : PK) (k : K) : OracleComp (unifSpec + hs) Bool :=
  Indifferentiability.real ⟨fun d => liftM (F.eval pk k d)⟩ (A pk)

/-- Charge one for each direct ambient request and the evaluator's input-dependent budget
for each candidate request. Private draws are free. -/
theorem realProgram_bound (pk : PK) (k : K) (cost : D → ℕ)
    (heval : ∀ d, (F.eval pk k d).IsTotalQueryBound (cost d)) {B : ℕ}
    (h : (A pk).IsChargeBound (Sum.elim (Sum.elim (fun _ => 0) cost) (fun _ => 1)) B) :
    (F.realProgram A pk k).IsQueryBoundP (·.isRight) B := by
  refine Indifferentiability.real_bound _ _ ?_ h
  intro d
  apply IsTotalQueryBound.isQueryBoundP
  change IsTotalQueryBound (liftM (F.eval pk k d) : OracleComp (unifSpec + hs) R) _
  rw [← liftComp_eq_liftM, liftComp_def]
  exact (heval d).simulateQ_of_step fun t =>
    (isTotalQueryBound_query_iff (spec := unifSpec + hs) (.inr t) 1).mpr Nat.one_pos

/-- Sample one shared table per experiment. Every invocation uses that same table. -/
@[expose] def real : ProbComp Bool := do
  let table ← draw
  let (pk, k) ← F.keygen
  let answer : D → R := fun d => evalWithAnswerFn (QueryImpl.ofFn table) (F.eval pk k d)
  simulateQ (unifFwdAnswerImpl (spec := D →ₒ R) (QueryImpl.ofFn answer)) (fixTable table (A pk))

/-- Interpreting the open real program once yields the same game as supplying the fixed
answers to the client and evaluator separately. -/
theorem real_eq :
    F.real draw A = (do
      let table ← draw
      let (pk, k) ← F.keygen
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (F.realProgram A pk k)) := by
  refine bind_congr fun table => bind_congr fun ⟨pk, k⟩ => ?_
  simp only [realProgram, Indifferentiability.real, fixTable, ← QueryImpl.simulateQ_compose]
  congr 1
  ext ((t | d) | i)
  · simp [unifFwdAnswerImpl]
  · simp only [QueryImpl.apply_compose, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      QueryImpl.id'_apply, simulateQ_spec_query, unifFwdAnswerImpl, QueryImpl.passthrough_add,
      QueryImpl.simulateQ_add_liftM_right]
    exact (simulateQ_pure_eq_evalWithAnswerFn (QueryImpl.ofFn table) (F.eval pk k d)).symm
  · simp [unifFwdAnswerImpl]
    rfl

/-- Keep the public parameter distribution and ambient table when sampling the ideal function. -/
@[expose] def ideal [DecidableEq D] [SampleableType R] : ProbComp Bool := do
  let table ← draw
  let (pk, _) ← F.keygen
  prfIdealExperiment (fixTable table (A pk))

/-- Distinguishing advantage against the shared-table games. -/
noncomputable def advantage [DecidableEq D] [SampleableType R] : ℝ≥0∞ :=
  𝒟[F.real draw A].boolDist 𝒟[F.ideal draw A]

/-- An ordinary PRF ignores the ambient table and publishes a trivial parameter. -/
@[expose] def ofPRF (hs : OracleSpec ι) (prf : PRFScheme K D R) : Ambient hs Unit K D R where
  keygen := ((), ·) <$> prf.keygen
  eval _ k d := pure (prf.eval k d)

private theorem fixTable_lift (table : ∀ i, hs i) (B : PRFAdversary D R) :
    fixTable table (liftM B : OracleComp (PRFOracleSpec D R + hs) Bool) = B := by
  rw [fixTable, QueryImpl.simulateQ_add_liftM_left]
  simp

/-- The advantage specializes to the ordinary game when both parties ignore the table. -/
theorem advantage_ofPRF [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (B : PRFAdversary D R) :
    (ofPRF hs prf).advantage draw (fun _ => liftM B) = prf.prfAdvantage B := by
  simp only [advantage, real, ideal, ofPRF, bind_map_left, evalWithAnswerFn_pure,
    fixTable_lift, OracleComp.evalDist_bind_const]
  rfl

end Ambient
end PRFScheme
