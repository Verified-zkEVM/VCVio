/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.Foundations
public import Mathlib.Tactic.GRewrite

/-!
# Foundation regressions

`VCVio.Foundations` provides executable sampling, operational support, measure semantics
instances, indexed transformer semantics, and measure program logic without importing Mathlib's
`PMF`.
-/

public section

open MeasureTheory ProbabilityTheory Std.WP
open scoped ENNReal

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "entry point unexpectedly imports PMF"

namespace VCVioTest.Foundations

-- Uniform samplers through the `VCVio.Foundations` entry point: `simp` finds their support and
-- event lemmas, and `evalDist_uniformSample` needs only a measurable singleton class. The checks
-- fail if `support_uniformSample` or `prEvent_uniformSample` leaves the simp set, or the entry
-- point stops exporting the vector or function sampler.
def sampleVector : ProbComp (Vector (Fin 3) 4) := $ᵗ _

def sampleFunction : ProbComp (Fin 4 → Fin 3) := $ᵗ _

example : support sampleVector = Set.univ := by simp [sampleVector]

example : support sampleFunction = Set.univ := by simp [sampleFunction]

example [MeasurableSpace (Vector (Fin 3) 4)] [MeasurableSingletonClass (Vector (Fin 3) 4)] :
    𝒟[sampleVector] = uniformOn Set.univ :=
  SampleableType.evalDist_uniformSample

example (p : Fin 3 → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ Fin 3}[p x] = (Finset.univ.filter p).card / 3 := by simp

section Indexed

-- The weakest precondition that PolyFun's `MonadAttach.toWPMonadDemonic` gives `StateT`
-- quantifies over every initial state. This fails if `MonadAttach.toWPMonadDemonic_wp` or
-- PolyFun's `StateT` support definitions stop unfolding for importers.
example (mx : StateT Bool Id Nat) (f : Nat → Prop) :
    ((MonadAttach.toWPMonadDemonic (m := StateT Bool Id)).toWP Nat).wp mx f estack⟨⟩ ↔
      ∀ state, f (mx.run state).run.1 := by
  rw [MonadAttach.toWPMonadDemonic_wp,
    MonadAttach.StateT.allOutputs_iff_forall_allOutputsFrom]
  simp [MonadAttach.StateT.AllOutputsFrom, MonadAttach.StateT.supportFrom]

end Indexed

section Kernels

-- A real-valued `StateT` state: `StateT.evalDistKernel_bind` applies under measurability alone,
-- and nothing else discharges its premises. From state 0, `advance >>= continueFrom` has law
-- `δ (1, 2)`. The checks fail if bind threads the state wrongly or the kernel law gains a
-- hypothesis.
def advance : StateT ℝ Id ℝ := fun state ↦ pure (state, state + 1)

def continueFrom (x : ℝ) : StateT ℝ Id ℝ := fun state ↦ pure (x + state, state + 1)

theorem measurable_advance : Measurable fun state ↦ 𝒟[advance state] := by
  simp only [advance, Id.evalDist_eq_dirac, Id.run_pure]
  exact Measure.measurable_dirac.comp (measurable_id.prodMk (measurable_id.add_const 1))

theorem measurable_continueFrom :
    Measurable fun p : ℝ × ℝ ↦ 𝒟[continueFrom p.1 p.2] := by
  simp only [continueFrom, Id.evalDist_eq_dirac, Id.run_pure]
  exact Measure.measurable_dirac.comp
    ((measurable_fst.add measurable_snd).prodMk (measurable_snd.add_const 1))

example :
    StateT.evalDistKernel (advance >>= continueFrom)
        (measurable_evalDist_bind advance (fun p : ℝ × ℝ ↦ continueFrom p.1 p.2)
          measurable_advance measurable_continueFrom) =
      evalDistKernel (fun p : ℝ × ℝ ↦ continueFrom p.1 p.2) measurable_continueFrom ∘ₖ
        StateT.evalDistKernel advance measurable_advance :=
  StateT.evalDistKernel_bind advance continueFrom measurable_advance measurable_continueFrom

example : 𝒟[(advance >>= continueFrom) 0] = Measure.dirac ((1 : ℝ), (2 : ℝ)) := by
  rw [Id.evalDist_eq_dirac]
  congr 1
  simpa [StateT.run, advance, continueFrom, one_add_one_eq_two] using
    congrArg Id.run (StateT.run_bind advance continueFrom 0)

end Kernels

section ReachableEvents

variable {α : Type}

-- Support-based event bounds at real outputs, with the intermediate type unmeasured. They fail if
-- a law starts requiring a measurable space on the discarded type, a discrete output, or, for
-- `OptionT`, a lossless computation.
example (gen : ProbComp α) (f : α → ProbComp ℝ) {r : ℝ≥0∞}
    (h : ∀ x ∈ support gen, r ≤ 𝒟[f x] {0}) :
    r ≤ 𝒟[gen >>= f] {0} :=
  OracleComp.le_evalDist_bind_apply_of_support gen f (measurableSet_singleton 0) h

example (gen : ProbComp α) (f g : α → ProbComp ℝ)
    (h : ∀ x ∈ support gen, 𝒟[f x] {0} ≤ 𝒟[g x] {0}) :
    𝒟[gen >>= f] {0} ≤ 𝒟[gen >>= g] {0} :=
  OracleComp.evalDist_bind_apply_mono_of_support gen f g (measurableSet_singleton 0) h

example (mx : OptionT ProbComp ℝ) (h : ∀ x ∈ support mx, x ≤ 5) :
    ∀ᵐ x ∂𝒟[mx], x ≤ 5 :=
  evalDist.ae_of_forall_mem_support mx (fun x ↦ x ≤ 5)
    (measurableSet_le measurable_id measurable_const) h

example (mx : OptionT ProbComp ℝ) (h : ∀ x ∈ support mx, x ≠ 6) :
    𝒟[mx] {6} = 0 :=
  evalDist.apply_eq_zero_of_disjoint_support mx (measurableSet_singleton 6) h

example {σ β : Type} (mx : StateT σ ProbComp ℝ) (my : StateT σ ProbComp β)
    (inv : σ → Prop) (hmx : StateT.OutputIndependent mx inv)
    (hmy : StateT.PreservesInv my inv) :
    ∀ initial, inv initial →
      𝒟[my.run initial >>= fun p ↦ mx.run' p.2] = 𝒟[mx.run' initial] :=
  StateT.outputIndependent_after_preservesInv mx my inv hmx hmy

end ReachableEvents

section Weighted

-- A non-uniform answer measure, the Dirac at `false`: `true` stays in the support with mass zero,
-- and a draw that fails structurally on `true` still has full mass. The checks fail if `support`
-- becomes measure-dependent, or if losslessness comes to depend on `support` instead of the answer
-- measure.
abbrev WeightedSpec : OracleSpec (Fin 1) := Fin 1 →ₒ Bool

noncomputable instance : OracleSpec.AnswerMeasure WeightedSpec where
  toMeasure _ := Measure.dirac false
  isProbabilityMeasure _ := inferInstance

def guardedDraw : OptionT (OracleComp WeightedSpec) Bool := do
  let b ← WeightedSpec.query 0
  if b then failure else pure b

example : true ∈ support (WeightedSpec.query 0 : OracleComp WeightedSpec Bool) := by
  rw [OracleComp.support_query]
  trivial

noncomputable example : IsProbabilityMeasure 𝒟[guardedDraw] := by
  apply evalDist.isProbabilityMeasure_bind_of_ae
    (mx := OptionT.lift (WeightedSpec.query 0 : OracleComp WeightedSpec Bool))
    (f := fun b ↦ if b then failure else pure b) Measurable.of_discrete
  rw [OptionT.evalDist_lift, OracleComp.evalDist_liftM_query (spec := WeightedSpec),
    MeasureTheory.trim_eq_self]
  simpa [OracleSpec.AnswerMeasure.toMeasure, PFunctor.AnswerMeasure.toMeasure] using
    (inferInstance : IsProbabilityMeasure 𝒟[(pure false : OptionT (OracleComp WeightedSpec) Bool)])

end Weighted
section Costs

variable {α : Type}

-- Observing the cost marginal does not require a measurable space on discarded outputs.
example (oa : AddWriterT ℝ≥0∞ ProbComp α) {w : ℝ≥0∞}
    (h : oa.PathwiseCostAtMost w) : oa.expectedCost id ≤ w :=
  AddWriterT.expectedCost_le_of_pathwiseCostAtMost h monotone_id measurable_id

example (oa : AddWriterT ℝ≥0∞ ProbComp α) {w : ℝ≥0∞}
    (h : oa.PathwiseCostAtLeast w) : w ≤ oa.expectedCost id :=
  AddWriterT.le_expectedCost_of_pathwiseCostAtLeast h monotone_id measurable_id

example (oa : AddWriterT ℝ≥0∞ ProbComp α) {w : ℝ≥0∞} (h : oa.HasCost w) :
    oa.expectedCost id = w :=
  AddWriterT.expectedCost_eq_of_hasCost oa id measurable_id h

example (oa : AddWriterT ℝ≥0∞ ProbComp ℝ)
    (h : oa.CostsAs (fun x ↦ ENNReal.ofReal x)) :
    oa.expectedCost id = ∫⁻ x, ENNReal.ofReal x ∂𝒟[oa.outputs] :=
  AddWriterT.expectedCost_eq_lintegral_outputs_of_costsAs h
    (by fun_prop) measurable_id

example (oa : ℝ → AddWriterT ℝ≥0∞ ProbComp α)
    (h : Measurable fun r ↦ 𝒟[(oa r).costs]) :
    Measurable fun r ↦ (oa r).expectedCost id :=
  AddWriterT.measurable_expectedCost oa h measurable_id

example (oa : AddWriterT ℝ≥0∞ ProbComp α) (t : ℝ≥0∞) :
    Pr{let c ← oa.costs}[t < c] * t ≤ oa.expectedCost id :=
  AddWriterT.prEvent_cost_gt_mul_le_expectedCost oa measurable_id t

example {ω : Type} [MeasurableSpace ω] {m : Type → Type*}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (oa : AddWriterT ω m α) {w : ω} (val : ω → ℝ≥0∞) (hval : Measurable val)
    (h : oa.HasCost w) : oa.expectedCost val = val w * oa.costMass :=
  AddWriterT.expectedCost_eq_mul_costMass_of_hasCost oa val hval h

-- A vacuous pathwise exact cost cannot imply a positive expectation on a failed run.
def failedCost : AddWriterT ℝ≥0∞ Option Unit := WriterT.mk none

example : AddWriterT.PathwiseCostEqOnSupport failedCost 37 := by
  constructor <;> simp [AddWriterT.PathwiseCostAtMost, AddWriterT.PathwiseCostAtLeast,
    failedCost]

example : failedCost.expectedCost id = 0 := by
  simp [AddWriterT.expectedCost, AddWriterT.costs, failedCost]

-- Tail sums apply to a measurable observable on an arbitrary real measure, including
-- nonatomic measures; countability belongs to the observable's Nat range.
example (μ : Measure ℝ) (f : ℝ → ℕ) (hf : Measurable f) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' i : ℕ, μ {x | i < f x} :=
  lintegral_coe_nat_eq_tsum hf μ

end Costs

section Branches

variable {m : Type → Type*} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}

-- Events and selector certificates do not measure discarded source or branch outputs.
example (mx : m α) : Pr{let _ ← mx}[False] = 0 := by simp

example (mx : m α) (p : α → Prop) [DecidablePred p] (yes no : m β) (q : β → Prop) :
    Pr{let y ← mx >>= fun x ↦ if p x then yes else no}[q y] =
      Pr{let x ← mx}[p x] * Pr{let y ← yes}[q y] +
        Pr{let x ← mx}[¬p x] * Pr{let y ← no}[q y] :=
  prEvent_bind_ite mx p yes no q

example (mx : m α) (p : α → Prop) [DecidablePred p]
    [IsProbabilityMeasure 𝒟[p <$> mx]] (yes no : m ℝ)
    [IsProbabilityMeasure 𝒟[yes]] [IsProbabilityMeasure 𝒟[no]] :
    IsProbabilityMeasure 𝒟[mx >>= fun x ↦ if p x then yes else no] :=
  evalDist.isProbabilityMeasure_bind_ite mx p yes no

-- Parameterized branches use the existing Mathlib kernel, on usual real spaces.
example (mx : ℝ → m α) (p : ℝ → α → Prop) [∀ r, DecidablePred (p r)]
    (yes no : ℝ → m ℝ) (hobs : Measurable fun r ↦ 𝒟[p r <$> mx r])
    (hyes : Measurable fun r ↦ 𝒟[yes r]) (hno : Measurable fun r ↦ 𝒟[no r])
    [∀ r, IsProbabilityMeasure 𝒟[p r <$> mx r]]
    [∀ r, IsProbabilityMeasure 𝒟[yes r]] [∀ r, IsProbabilityMeasure 𝒟[no r]] :
    IsMarkovKernel (evalDistKernel
      (fun r ↦ mx r >>= fun x ↦ if p r x then yes r else no r)
      (measurable_evalDist_bind_ite mx p yes no hobs hyes hno)) :=
  isMarkovKernel_evalDistKernel _ _ fun r ↦
    evalDist.isProbabilityMeasure_bind_ite (mx r) (p r) (yes r) (no r)

end Branches

section Simulation

open OracleSpec OracleComp

/-- A coin sampler that also counts its calls; the counter needs no measurable structure. -/
def countingCoin : QueryImpl coinSpec (StateT ℕ ProbComp) where
  toFun _ :=
    StateT.mk fun calls ↦ (fun b ↦ (b, calls + 1)) <$> ($ᵗ Bool)

-- Answer-preserving stateful implementations preserve every output law once state is discarded.
example {α : Type} [MeasurableSpace α] (oa : OracleComp coinSpec α) (calls : ℕ) :
    𝒟[(simulateQ countingCoin oa).run' calls] = 𝒟[oa] :=
  evalDist_simulateQ_run'_eq_of_forall countingCoin (fun t calls ↦ by
    rw [countingCoin, StateT.run'_eq, StateT.run_mk, Functor.map_map]
    simp only [id_map']
    exact EvalDistEq.of_evalDist_eq (by
      rw [SampleableType.evalDist_uniformSample,
        OracleComp.evalDist_liftM_query_uniform (spec := coinSpec)])) oa calls

-- The canonical uniform sampler implements a uniform oracle without changing any output law.
example {α : Type} [MeasurableSpace α] (oa : OracleComp coinSpec α) :
    𝒟[simulateQ uniformSampleImpl oa] = 𝒟[oa] :=
  uniformSampleImpl.evalDist_simulateQ oa

-- The sampler simulation and the oracle computation, in different monads, are equal in
-- distribution, so every event has the same probability.
example {α : Type} (oa : OracleComp coinSpec α) (p : α → Prop) :
    Pr{let x ← simulateQ uniformSampleImpl oa}[p x] = Pr{let x ← oa}[p x] :=
  (uniformSampleImpl.evalDistEq_simulateQ oa).prEvent_eq p

-- Borel events on real outputs have their discrete-structure mass.
example (oa : ProbComp ℝ) :
    𝒟[oa] (Set.Icc 0 1) = (letI : MeasurableSpace ℝ := ⊤; 𝒟[oa]) (Set.Icc 0 1) :=
  evalDist_apply_eq_top_apply oa measurableSet_Icc

-- Event congruence compares continuations with different, unmeasured output types.
example {β γ : Type} (mx : ProbComp Bool) (f : Bool → ProbComp β) (g : Bool → ProbComp γ)
    (p : β → Prop) (q : γ → Prop)
    (h : ∀ b ∈ support mx, Pr{let y ← f b}[p y] = Pr{let z ← g b}[q z]) :
    Pr{let y ← mx >>= f}[p y] = Pr{let z ← mx >>= g}[q z] := by
  rw [map_bind, map_bind]
  exact prEvent_bind_congr_of_support mx _ _ h

end Simulation

end VCVioTest.Foundations
