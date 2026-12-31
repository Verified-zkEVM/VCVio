/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound.Batch
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.Sequentialize

/-!
# Classical rounds in the parallel quantum random-oracle model

Each classical round prepares one register pair per list position, makes one call of that
width, and measures all response slots. Local uniform samples use quantum local coins and
make no oracle call. A single function supplies every slot and every adaptive round.
The classical source and result types lie in `Type`, following the classical simulation API.
-/

public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal Kronecker

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- A classical round as one parallel oracle call, with slot `j` holding `ts[j]`. -/
@[expose]
noncomputable def classicalBatchQuery (ts : List X) :
    QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) (Fin ts.length → Y) :=
  (QComp.act (B := QReg.of (Fin ts.length → X × Y))
    (DSubInstrument.classical (B := fun _ ↦ Fin ts.length → X × Y)
      (fun _ : Unit ↦ ()) (fun _ j ↦ (ts[j], (0 : Y))))).bind fun _ ↦
    (QuantumComp₂.query (L := LocalSig.instruments) (spec := qromBatchSpec X Y)
      ((), ts.length) (QReg.of Unit) (Equiv.prodPUnit _).symm).bind fun _ ↦
      QComp.act (A := QReg.of ((Fin ts.length → X × Y) × Unit))
        (DSubInstrument.classical (B := fun _ ↦ Unit)
          (fun m ↦ fun j ↦ (m.1 j).2) (fun _ ↦ ()))

/-- Local coins together with one parallel basis call for each classical round. -/
@[expose, simps]
noncomputable def classicalBatchImpl :
    QueryImpl (unifSpec + (X →ₒ Y).batch)
      (QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit)) where
  toFun t := match t with
    | .inl n => QComp.coinImpl (qromBatchSpec X Y) (QReg.of Unit) n
    | .inr ts => classicalBatchQuery (Y := Y) ts

/-- A classical round is lossless, including empty rounds and repeated inputs. -/
theorem lossless_classicalBatchQuery (ts : List X) :
    (classicalBatchQuery (Y := Y) ts).Lossless .instruments :=
  QuantumComp₂.lossless_bind (QComp.lossless_act (DSubInstrument.lossless_classical _ _)) fun _ ↦
    QuantumComp₂.lossless_bind (QuantumComp₂.lossless_query _ _ _) fun _ ↦
      QComp.lossless_act (DSubInstrument.lossless_classical _ _)

/-- The fixed-function parallel runtime applies the same function to every basis slot. -/
theorem parallelOracleRuntime_step_branch_single (H : X → Y) (k : ℕ) (m : Fin k → X × Y)
    (d : (parallelOracleRuntime H).D) :
    ((parallelOracleRuntime H).step ((),k)).branch () (Matrix.single (m,d) (m,d) 1) =
    Matrix.single ((parallelOracleEquiv H k) m,d) ((parallelOracleEquiv H k) m,d) 1 := by
  change Unit at d
  rw [parallelOracleRuntime_step]
  change (((parallelOracleQuery H k).frame Unit).branch ()) (Matrix.single (m,d) (m,d) (1 : ℂ)) = _
  rw [DSubInstrument.branch_frame_single, branch_parallelOracleQuery]
  unfold parallelOracleUnitary
  rw [conj_basisMatrix_equiv_single, Matrix.single_kronecker_single, one_mul]
  rfl

/-- A basis round returns the function value at every list position with certainty. -/
theorem run_classicalBatchQuery_branch (H : X → Y) (ts : List X) (d : (parallelOracleRuntime H).D)
    (ys : Fin ts.length → Y) :
    ((parallelOracleRuntime H).run₂ .instruments (classicalBatchQuery ts)).branch ys
      (Matrix.single ((),d) ((),d) 1) =
      if (fun j : Fin ts.length ↦ H ts[j]) = ys then Matrix.single ((),d) ((),d) 1 else 0 := by
  rw [classicalBatchQuery, QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_query_bind,
    QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  simp only [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
    DSubInstrument.branch_frame_single, DSubInstrument.branch_classical_basis, ↓reduceDIte,
    cast_eq, Matrix.single_kronecker_single, one_mul]
  rw [QuantumRuntime.queryStep_branch_single, SubInstrument.branch_relabel,
    parallelOracleRuntime_step_branch_single, Matrix.single_kronecker_single, one_mul,
    conj_basisMatrix_equiv_single, DSubInstrument.branch_frame_single,
    DSubInstrument.branch_classical_basis]
  have hzero : (fun j : Fin ts.length ↦
      ((parallelOracleEquiv H ts.length) (fun j ↦ (ts[j], 0)) j).2) =
      (fun j : Fin ts.length ↦ H ts[j]) := by funext j; simp
  simp only [QuantumRuntime.queryEquivOut_apply, Equiv.prodPUnit_symm_apply, hzero]
  split_ifs <;> simp [Matrix.single_kronecker_single]

end Quantum

namespace OracleComp

open Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Run a classical randomized algorithm with genuinely parallel quantum basis calls.
Every round becomes one call whose width is the length of its list. -/
@[expose]
noncomputable def toQuantumBatch (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) α :=
  oa.toQuantumAt classicalBatchImpl

/-- A classical return embeds as a quantum return without an oracle call. -/
@[simp]
theorem toQuantumBatch_pure (a : α) :
    (pure a : OracleComp (unifSpec + (X →ₒ Y).batch) α).toQuantumBatch =
      QuantumComp₂.pure a := rfl

/-- A classical call and its adaptive continuation embed through the batch interpreter. -/
@[simp]
theorem toQuantumBatch_query_bind (t : ℕ ⊕ List X)
    (k : (unifSpec + (X →ₒ Y).batch).Range t →
      OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    (liftM ((unifSpec + (X →ₒ Y).batch).query t) >>= k).toQuantumBatch =
      (classicalBatchImpl t).bind fun y ↦ (k y).toQuantumBatch :=
  toQuantumAt_query_bind classicalBatchImpl t k

/-- Classical randomized round programs give lossless quantum programs. -/
theorem lossless_toQuantumBatch (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    oa.toQuantumBatch.Lossless .instruments :=
  lossless_toQuantumAt (fun
    | .inl n => QComp.lossless_coinImpl n
    | .inr ts => lossless_classicalBatchQuery ts) oa

end OracleComp

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Running a classical round against a fixed function is the deterministic tuple of table
answers, as a subinstrument on the trivial program and runtime registers. -/
theorem run_classicalBatchQuery (H : X → Y) (ts : List X) :
    (parallelOracleRuntime H).run₂ .instruments (classicalBatchQuery ts) =
      SubInstrument.pure (fun j : Fin ts.length ↦ H ts[j]) := by
  classical
  refine DSubInstrument.ext (funext fun ys ↦ Matrix.ext_linearMap ℂ fun i j ↦
    LinearMap.ext_ring ?_)
  obtain ⟨⟨⟩, ⟨⟩⟩ := i
  obtain ⟨⟨⟩, ⟨⟩⟩ := j
  refine (run_classicalBatchQuery_branch H ts () ys).trans ?_
  rw [SubInstrument.branch_pure, Pi.single_apply]
  split_ifs with h h' h' <;> simp_all

/-- The complete fixed-function run is the coin-only execution of the corresponding classical
fixed-table program. In particular, adaptive rounds retain all their classical continuations. -/
theorem run_toQuantumBatch (H : X → Y)
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    (parallelOracleRuntime H).run₂ .instruments oa.toQuantumBatch =
      (parallelOracleRuntime H).run₂ .instruments
        ((simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' oa).toQuantumAt
          (QComp.coinImpl (qromBatchSpec X Y) (QReg.of Unit))) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [toQuantumBatch_query_bind, simulateQ_bind, simulateQ_spec_query, QuantumRuntime.run₂_bind]
    rcases t with n | ts
    · change _ = (parallelOracleRuntime H).run₂ .instruments
        ((liftM (unifSpec.query n) >>= _ : ProbComp α).toQuantumAt _)
      rw [toQuantumAt_query_bind, QuantumRuntime.run₂_bind]
      exact congrArg _ (funext ih)
    · rw [QueryImpl.batch'_apply_inr, QueryImpl.batch_unifFwdAnswerImpl]
      exact (congrArg (SubInstrument.bind · _) (run_classicalBatchQuery H ts)).trans
        ((SubInstrument.pure_bind _ _).trans (ih _))

/-- At each fixed function, the randomized classical parallel embedding has exactly the
classical fixed-table output measure. -/
theorem evalDist_parallelOracleRuntime_toQuantumBatch [MeasurableSpace α] (H : X → Y)
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    (parallelOracleRuntime H).evalDist₂ .instruments oa.toQuantumBatch (SubState.basis ()) =
      𝒟[simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' oa] := by
  rw [QuantumRuntime.evalDist₂, run_toQuantumBatch,
    outcomeMeasure_run₂_toQuantumAt_coinImpl]
  have hinit : (parallelOracleRuntime H).init.matrix.trace.re = 1 :=
    trace_re_additiveOracleRuntime_init H
  rw [SubState.trace_re_prod, SubState.trace_basis, hinit, Complex.one_re, one_mul,
    ENNReal.ofReal_one, one_smul]

end Quantum

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [SampleableType (X → Y)]

/-- Averaging the parallel embedding samples one function and executes the classical algorithm
against that table, with its local uniform randomness intact. -/
theorem sampledEvalDist₂_toQuantumBatch [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    sampledEvalDist₂ parallelOracleRuntime .instruments oa.toQuantumBatch (SubState.basis ()) =
      𝒟[$ᵗ (X → Y) >>= fun H ↦
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)).batch' oa] := by
  let : MeasurableSpace (X → Y) := ⊤
  rw [sampledEvalDist₂_eq_bind_uniformSample, evalDist_bind_of_discrete]
  congr 1
  funext H
  exact evalDist_parallelOracleRuntime_toQuantumBatch H oa

/-- The exact classical random-oracle law for randomized, adaptive parallel rounds. The cache is
shared by all slots and rounds; empty lists and duplicate inputs require no side conditions. -/
theorem sampledEvalDist₂_toQuantumBatch_eq_randomOracle [SampleableType Y] [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    sampledEvalDist₂ parallelOracleRuntime .instruments oa.toQuantumBatch (SubState.basis ()) =
      𝒟[(simulateQ (unifFwdImpl (X →ₒ Y) + (X →ₒ Y).randomOracle.batch) oa).run' ∅] := by
  rw [sampledEvalDist₂_toQuantumBatch,
    ← OracleSpec.simulateQ_romImpl_simulateQ_unbatch,
    OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [OracleComp.completeTable_empty, QueryImpl.simulateQ_simulateQ_unbatch]

/-- The sequentialization of the genuine parallel embedding has the same lazy classical
random-oracle output law. Sequentialization retains the increasing slot order of each round. -/
theorem qromEvalDistMap_sequentialize_toQuantumBatch_eq_randomOracle
    [SampleableType Y] [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    qromEvalDistMap .instruments (oa.toQuantumBatch.sequentialize .instruments)
      (SubState.basis ())
      (fun _ p ↦ (QuantumComp₂.leafEquiv (QReg.of Unit) α).symm p) =
      𝒟[(simulateQ (unifFwdImpl (X →ₒ Y) + (X →ₒ Y).randomOracle.batch) oa).run' ∅] :=
  (qromEvalDistMap_sequentialize (X := X) (Y := Y)
    .instruments oa.toQuantumBatch (SubState.basis ())
    (fun _ p ↦ (QuantumComp₂.leafEquiv (QReg.of Unit) α).symm p)).trans
      (sampledEvalDist₂_toQuantumBatch_eq_randomOracle oa)

/-- Sequentializing the parallel embedding agrees with classical list-order unbatching followed
by the lazy random oracle. This relates the quantum and classical sequentialization maps through
their observed laws. -/
theorem qromEvalDistMap_sequentialize_toQuantumBatch_eq_unbatch
    [SampleableType Y] [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y).batch) α) :
    qromEvalDistMap .instruments (oa.toQuantumBatch.sequentialize .instruments)
      (SubState.basis ())
      (fun _ p ↦ (QuantumComp₂.leafEquiv (QReg.of Unit) α).symm p) =
      𝒟[(simulateQ (X →ₒ Y).romImpl (simulateQ (X →ₒ Y).unbatch oa)).run' ∅] := by
  conv_rhs => rw [OracleSpec.simulateQ_romImpl_simulateQ_unbatch]
  exact qromEvalDistMap_sequentialize_toQuantumBatch_eq_randomOracle oa

end Quantum

/-! ## Resource bounds -/

namespace Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- A classical round spends the width charge of its list length, including when the list
is empty. -/
theorem isQueryChargeBound_classicalBatchQuery_bind_iff (c : ℕ → ℕ) (ts : List X)
    (k : (Fin ts.length → Y) → QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) α)
    (n : ℕ) :
    ((classicalBatchQuery ts).bind k).IsQueryChargeBound (fun ik ↦ c ik.2) n ↔
      c ts.length ≤ n ∧
        ∀ ys, (k ys).IsQueryChargeBound (fun ik ↦ c ik.2) (n - c ts.length) := by
  simp only [classicalBatchQuery, QuantumComp₂.bind_assoc,
    QComp.isQueryChargeBound_act_bind_iff]
  simpa using (QuantumComp₂.isQueryChargeBound_query_bind_iff (spec := qromBatchSpec X Y)
    (L := LocalSig.instruments) (A := QReg.of (Fin ts.length → X × Y))
    (B := QReg.of Unit) ((), ts.length) (QReg.of Unit)
    (Equiv.prodPUnit (Fin ts.length → X × Y)).symm
    (fun _ ↦ (QComp.act (DSubInstrument.classical (B := fun _ ↦ Unit)
      (fun m : (Fin ts.length → X × Y) × Unit ↦ fun j ↦ (m.1 j).2) (fun _ ↦ ()))).bind k)
    (fun ik ↦ c ik.2) n)

/-- A classical round consumes one quantum round, including when its list is empty. -/
theorem isTotalQueryBound_classicalBatchQuery_bind_iff (ts : List X) (k : (Fin ts.length → Y) →
    QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) α) (n : ℕ) :
    ((classicalBatchQuery ts).bind k).IsTotalQueryBound n ↔
      0 < n ∧ ∀ ys, (k ys).IsTotalQueryBound (n - 1) :=
  (isQueryChargeBound_classicalBatchQuery_bind_iff (fun _ ↦ 1) ts k n).trans
    (and_congr_left' Nat.succ_le_iff)

/-- A classical round consumes one quantum point per list position. -/
theorem isPointBound_classicalBatchQuery_bind_iff (ts : List X) (k : (Fin ts.length → Y) →
    QComp (qromBatchSpec X Y) (QReg.of Unit) (QReg.of Unit) α) (n : ℕ) :
    ((classicalBatchQuery ts).bind k).IsPointBound n ↔
      ts.length ≤ n ∧ ∀ ys, (k ys).IsPointBound (n - ts.length) :=
  isQueryChargeBound_classicalBatchQuery_bind_iff (fun k ↦ k) ts k n

end Quantum

namespace OracleComp

open Quantum

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- A classical budget charging each round `c` of its length bounds the same width charge
of the quantum embedding. Local uniform samples are free on both sides. -/
theorem IsQueryBound.isQueryChargeBound_toQuantumBatch (c : ℕ → ℕ)
    {oa : OracleComp (unifSpec + (X →ₒ Y).batch) α} {n : ℕ}
    (h : IsQueryBound oa n (fun t n ↦ t.elim (fun _ ↦ 0) (fun ts ↦ c ts.length) ≤ n)
      (fun t n ↦ n - t.elim (fun _ ↦ 0) (fun ts ↦ c ts.length))) :
    oa.toQuantumBatch.IsQueryChargeBound (fun ik ↦ c ik.2) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact QuantumComp.isQueryChargeBound_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at h
    rw [toQuantumBatch_query_bind]
    rcases t with m | ts
    · exact (QComp.isQueryChargeBound_act_bind_iff _ _ _ _).mpr fun y ↦ ih y (h.2 y)
    · exact (isQueryChargeBound_classicalBatchQuery_bind_iff c ts
        (fun ys : Fin ts.length → Y ↦ (k ys).toQuantumBatch) n).mpr
        ⟨h.1, fun ys ↦ ih ys (h.2 ys)⟩

/-- The classical online round budget bounds the rounds of the quantum embedding. -/
theorem IsOnlineQueryBound.isTotalQueryBound_toQuantumBatch
    {oa : OracleComp (unifSpec + (X →ₒ Y).batch) α} {r q : ℕ}
    (h : IsOnlineQueryBound oa (r, q)) : oa.toQuantumBatch.IsTotalQueryBound r :=
  IsQueryBound.isQueryChargeBound_toQuantumBatch (fun _ ↦ 1) <| h.proj Prod.fst
    (fun t _ hb ↦ by cases t <;> simp_all [Nat.succ_le_iff])
    (fun t _ _ ↦ by cases t <;> rfl)

/-- The classical point budget bounds the points of the quantum embedding. -/
theorem IsPointQueryBound.isPointBound_toQuantumBatch
    {oa : OracleComp (unifSpec + (X →ₒ Y).batch) α} {q : ℕ}
    (h : IsPointQueryBound oa q) : oa.toQuantumBatch.IsPointBound q :=
  IsQueryBound.isQueryChargeBound_toQuantumBatch (fun k ↦ k) <|
    (isQueryBound_congr (fun t _ ↦ by cases t <;> exact Iff.rfl)
      (fun t _ ↦ by cases t <;> rfl)).mp h

/-- The classical online point budget also bounds the points of the quantum embedding. -/
theorem IsOnlineQueryBound.isPointBound_toQuantumBatch
    {oa : OracleComp (unifSpec + (X →ₒ Y).batch) α} {r q : ℕ}
    (h : IsOnlineQueryBound oa (r, q)) : oa.toQuantumBatch.IsPointBound q :=
  h.isPointQueryBound.isPointBound_toQuantumBatch

end OracleComp
