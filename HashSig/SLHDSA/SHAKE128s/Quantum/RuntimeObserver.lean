/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime
import all HashSig.SLHDSA.SHAKE128s.Quantum.Runtime
import all HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun
import ToMathlib.MeasureTheory.Measure.UniformTable

/-!
# The quantum runtime and the weighted wire experiment

Each result carries the trace of its unnormalized branch. The weighted trace evaluator and
the shared-port runtime give the same observation of the forgery and caller counts.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame.Runtime

/-- Expectation of a nonnegative result statistic under the unnormalized output branches. -/
noncomputable def observeResult {A α : Type} [Fintype A] (p : SubInstrument A A α)
    (ρ : SubState A) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (p.branch r ρ.matrix).trace.re * f r

private theorem observe_bind' {A α β : Type} [Fintype A] (p : SubInstrument A A α)
    (k : α → SubInstrument A A β) (ρ : SubState A) (f : β → ℝ≥0∞) :
    observeResult (p.bind k) ρ f = ∑' a, observeResult (k a) (p.post ρ a) f := by
  classical
  let : MeasurableSpace β := ⊤
  have branch (r : β) := congrArg (fun m : Measure β => m {r})
    (DSubInstrument.outcomeMeasure_bind p k ρ)
  unfold observeResult
  simp only [Measure.sum_apply _ (measurableSet_singleton _),
    DSubInstrument.outcomeMeasure_apply_singleton] at branch
  simp_rw [branch, ← ENNReal.tsum_mul_right]
  exact tsum_comm

private theorem observe_pure' {A α : Type} [Fintype A] (a : α) (ρ : SubState A)
    (f : α → ℝ≥0∞) :
    observeResult (SubInstrument.pure a) ρ f = ENNReal.ofReal ρ.matrix.trace.re * f a := by
  classical
  unfold observeResult
  rw [tsum_eq_single a]
  · rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
  · intro b hb
    simp [SubInstrument.branch_pure_of_ne hb]

private theorem observe_coin_bind {spec : QuantumOracleSpec} {W : QReg} {α β : Type}
    (R : QuantumRuntime spec) (p : ProbComp α)
    (k : α → SubInstrument (W × R.D) (W × R.D) β) (ρ : SubState (W × R.D))
    (f : β → ℝ≥0∞) :
    observeResult ((R.run₂ .instruments (p.toQuantumAt (QComp.coinImpl _ W))).bind k) ρ f =
      ∑' a, Pr{let z ← p}[z = a] * observeResult (k a) ρ f := by
  rw [observe_bind']
  apply tsum_congr
  intro a
  unfold observeResult
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  rw [DSubInstrument.matrix_post, branch_run₂_toQuantumAt_coinImpl, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (prEvent_ne_top _), mul_assoc]

private theorem post_frame_prod {A α S : Type} [Fintype A] [Fintype S]
    (op : SubInstrument A A α) (ρ : SubState A) (σ : SubState S) (a : α) :
    (op.frame S).post (ρ.prod σ) a = (op.post ρ a).prod σ := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, SubState.matrix_prod,
    SubState.matrix_prod, DSubInstrument.matrix_post, MatrixMap.amplify_kronecker]

private noncomputable def avg {α : Type} (p : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, Pr{let z ← p}[z = a] * f a

private abbrev lookup (H : Bytes → FIPS205.Answer) :=
  unifFwdAnswerImpl (QueryImpl.ofFn H)

variable {B : ℕ} {E : QReg} {PK SK : Type} {D : Finset Bytes}
attribute [local instance] answerXorGroup

private theorem trace_init (table : D → FIPS205.Answer) :
    (additiveOracleRuntime table).init.matrix.trace = 1 :=
  SubState.trace_basis ()

private theorem run_bind {spec : QuantumOracleSpec} (R : QuantumRuntime spec)
    {W : QReg} {α β : Type} (p : QComp spec W W α) (k : α → QComp spec W W β) :
    R.run₂ .instruments (p >>= k) =
      (R.run₂ .instruments p).bind fun a => R.run₂ .instruments (k a) := R.run₂_bind ..

private theorem run_pure {spec : QuantumOracleSpec} (R : QuantumRuntime spec)
    {W : QReg} {α : Type} (a : α) :
    R.run₂ .instruments (pure a : QComp spec W W α) = SubInstrument.pure a := R.run₂_pure ..

private theorem observe_program (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (covers : ∀ x : Address B, x.bytes ∈ D) (table : D → FIPS205.Answer)
    (keys : SK × PK) (kg : ℕ) (p : Program B E) (log : Game.SigningLog)
    (counts : Game.Counts) (total : ℕ) (ρ : SubState (Workspace B E)) (f : Result → ℝ≥0∞) :
    let H := table ∘ address D covers
    let gate := (SubInstrument.relabel (queryPerm (table ∘ Address.intoDomain D covers))).frame E
    observeResult ((additiveOracleRuntime table).run₂ .instruments
      (programWith scheme (fun t => (simulateQ (lookup H) t).toQuantumAt (QComp.coinImpl _ _))
        (QComp.act gate) keys kg p log counts total))
        (ρ.prod (additiveOracleRuntime table).init) f =
      avg (simulateQ (lookup H) (p.weightedRun scheme keys kg log counts total ρ))
        (WeightedResult.score f) := by
  classical
  dsimp only
  induction p generalizing log counts total ρ with
  | finish g =>
    simp only [programWith, run_bind, run_pure, Program.weightedRun, simulateQ_bind, simulateQ_pure,
      avg, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul, WeightedResult.score, Option.elim_some]
    erw [observe_coin_bind (W := QReg.of (Workspace B E)) (additiveOracleRuntime table)]
    simp only [observe_pure', SubState.trace_re_prod, trace_init, Complex.one_re, mul_one]
  | block calls fits next ih =>
    simp only [programWith, run_bind, Program.weightedRun,
      simulateQ_bind, avg, tsum_prEvent_bind_mul]
    erw [observe_coin_bind (W := QReg.of (Workspace B E)) (additiveOracleRuntime table)]
    apply tsum_congr
    intro a
    rw [ih]
    rfl
  | hash next ih =>
    simp only [programWith, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
        observe_bind', tsum_fintype, Fintype.sum_unique,
      post_frame_prod, Program.weightedRun, simulateQ_bind, lookup, readWindow_fixed, pure_bind]
    rw [ih]
    have h (x : Address B) : address D covers x.bytes = Address.intoDomain D covers x :=
      address_of_mem covers (Address.intoDomain D covers x)
    simp only [Function.comp_apply, h]
    rfl
  | @act n op next ih =>
    cases n with
    | zero =>
      simp only [programWith, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
        observe_bind', tsum_fintype,
        Finset.univ_eq_empty, Finset.sum_empty, Program.weightedRun, simulateQ_pure, avg,
        tsum_prEvent_pure_mul, WeightedResult.score, Option.elim_none, mul_zero]
    | succ n =>
      simp only [programWith, run_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure,
        observe_bind', tsum_fintype,
        post_frame_prod, ih, Program.weightedRun, simulateQ_bind, simulateQ_map, avg,
        tsum_prEvent_bind_mul, tsum_prEvent_map_mul, WeightedResult.score_scale]
      have coin (i : Fin (n + 1)) :
          Pr{let x ← (simulateQ (lookup (table ∘ address D covers)) (phaseCoin n))}[x = i] =
            (n + 1 : ℝ≥0∞)⁻¹ := by
        rw [phaseCoin, simulateQ_spec_query]
        change Pr{let x ← (liftM (unifSpec.query n) : ProbComp _)}[x = i] = _
        simpa [Finset.filter_eq', ENNReal.div_eq_inv_mul] using
          (prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun j => j = i))
      simp only [coin]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← mul_assoc, mul_comm _ (n + 1 : ℝ≥0∞), mul_assoc, ENNReal.tsum_mul_left]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- For every fixed table, the shared-port runtime has the original weighted wire law on
every nonnegative result statistic, including observers of the signing log and all counts. -/
theorem observe_compile (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (adv : Adversary B E PK) (table : analysisDomain scheme adv → FIPS205.Answer)
    (f : Result → ℝ≥0∞) :
    letI : MeasurableSpace WeightedResult := ⊤
    observeResult ((additiveOracleRuntime table).run₂ .instruments (compile scheme adv))
        (adv.initial.prod (additiveOracleRuntime table).init) f =
      ∫⁻ z, z.score f ∂𝒟[weightedExperimentAt scheme adv _ (Finset.Subset.refl _) table] := by
  classical
  let : MeasurableSpace WeightedResult := ⊤
  rw [run_compile, lintegral_evalDist_eq_tsum]
  unfold fixed experimentWith weightedExperimentAt
  rw [← simulate_address (Address.mem_analysisDomain scheme adv)]
  simp only [run_bind, weightedExperiment, simulateQ_bind,
    tsum_prEvent_bind_mul]
  erw [observe_coin_bind (W := QReg.of (Workspace B E)) (additiveOracleRuntime table)]
  apply tsum_congr
  intro z
  apply congrArg (_ * ·)
  exact observe_program scheme _ table z.1 z.2 _ [] 0 0 adv.initial f

/-- Sampling one oracle table and running the compiled quantum syntax gives the original
wire experiment on every result statistic. -/
theorem experiment_eq_runtime (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (adv : Adversary B E PK) (f : Result → ℝ≥0∞) :
    letI : MeasurableSpace (analysisDomain scheme adv → FIPS205.Answer) := ⊤
    experiment scheme adv f =
      ∫⁻ table, observeResult ((additiveOracleRuntime table).run₂ .instruments (compile scheme adv))
        (adv.initial.prod (additiveOracleRuntime table).init) f
        ∂𝒟[$ᵗ (analysisDomain scheme adv → FIPS205.Answer)] := by
  classical
  let : MeasurableSpace WeightedResult := ⊤
  let : MeasurableSpace (analysisDomain scheme adv → FIPS205.Answer) := ⊤
  rw [experiment_eq_lintegral_fixed_table scheme adv f _ Finset.Subset.rfl]
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  apply lintegral_congr
  intro table
  exact (observe_compile scheme adv table f).symm

/-- The compiled wire experiment can draw its raw table on any larger finite domain
and restrict it to the inputs used by the game. -/
theorem experiment_eq_runtime_of_subset (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (adv : Adversary B E PK) (f : Result → ℝ≥0∞)
    (D : Finset Bytes) (h : analysisDomain scheme adv ⊆ D) :
    letI : MeasurableSpace (D → FIPS205.Answer) := ⊤
    let restrict (table : D → FIPS205.Answer) (x : analysisDomain scheme adv) :=
      table ⟨x, h x.property⟩
    experiment scheme adv f =
      ∫⁻ table, observeResult
        ((additiveOracleRuntime (restrict table)).run₂ .instruments (compile scheme adv))
        (adv.initial.prod (additiveOracleRuntime (restrict table)).init) f
        ∂𝒟[$ᵗ (D → FIPS205.Answer)] := by
  classical
  let : MeasurableSpace (analysisDomain scheme adv → FIPS205.Answer) := ⊤
  let : MeasurableSpace (D → FIPS205.Answer) := ⊤
  let : MeasurableSpace FIPS205.Answer := ⊤
  let e : analysisDomain scheme adv → D := fun x => ⟨x, h x.property⟩
  have he : Function.Injective e := fun x y eq => Subtype.ext (congrArg (fun d : D => d.val) eq)
  have discrete (T : Type) [Finite T] [space : MeasurableSpace T]
      [MeasurableSingletonClass T] : space = ⊤ :=
    eq_top_iff.mpr fun s _ => s.to_countable.measurableSet
  have hm : (ProbabilityTheory.uniformOn Set.univ : Measure (D → FIPS205.Answer)).map
      (fun table => table ∘ e) = ProbabilityTheory.uniformOn Set.univ := by
    let law (large : MeasurableSpace (D → FIPS205.Answer))
        (small : MeasurableSpace (analysisDomain scheme adv → FIPS205.Answer)) : Prop :=
      letI := large
      letI := small
      (ProbabilityTheory.uniformOn Set.univ : Measure (D → FIPS205.Answer)).map
        (fun table => table ∘ e) = ProbabilityTheory.uniformOn Set.univ
    have hl : law MeasurableSpace.pi MeasurableSpace.pi :=
      ProbabilityTheory.uniformOn_univ_map_comp_injective (R := FIPS205.Answer) he
    change law ⊤ ⊤
    rw [← @discrete (D → FIPS205.Answer) _ MeasurableSpace.pi _,
      ← @discrete (analysisDomain scheme adv → FIPS205.Answer) _ MeasurableSpace.pi _]
    exact hl
  rw [experiment_eq_runtime, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample, ← hm]
  exact lintegral_map .of_discrete .of_discrete

end SLHDSA.SHAKE128s.QuantumGame.Runtime
