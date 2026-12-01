/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Interop.Aeneas.Lift.RustM
public import Interop.Aeneas.Lift.Run
public import VCVio.CryptoFoundations.AKE.UAKE.Runtime
public import VCVio.EvalDist.Instances.ErrorT
public import VCVio.EvalDist.Instances.OptionT

/-!
# Running `RustOracleComp` in VCVio's games

`RustOracleComp spec α` is `ExceptT Error (OptionT (OracleComp spec)) α`. Its possible outputs
and its output measure are those of the transformer stack: a returned value is an output, while a
panic (`some (.error e)` in the run) and a divergence (`none`) have no output and are missing
mass. This file states both through the run `mx.run.run : OracleComp spec (Option (Except Error
α))`, the form the hax examples reason about. It packages the stack over `unifSpec` as a
`ProbCompRuntime`, so that a game taking a runtime, such as the UAKE experiment, can run extracted
Rust code.

The statements about lifted `RustM` code follow from the three cases of a `RustM` computation and
the equations `liftRustM_ok`, `liftRustM_fail` and `liftRustM_div`, so they hold for any lift that
satisfies those equations.

## Main definitions

* `Interop.Rust.rustRuntime`: the runtime of `RustOracleComp unifSpec`.

## Main results

* `RustOracleComp.mem_support_iff`, `RustOracleComp.evalDist_apply`,
  `RustOracleComp.prEvent_eq`: outputs, output measure and events through the run.
* `RustOracleComp.prFail_eq`: the failure probability is the probability of a divergence plus
  the probability of a panic.
* `RustOracleComp.evalDist_liftOracleComp`, `RustOracleComp.prFail_liftOracleComp`: a lifted
  oracle computation keeps its output measure and never fails.
* `mem_support_liftRustM_iff`, `prFail_liftRustM_ok`, `prFail_liftRustM_fail`,
  `prFail_liftRustM_div`: the possible outputs and failure probability of lifted `RustM` code.
* `runtimeCoherent_rustRuntime`: the runtime is coherent in the sense of
  `AKE.UAKE.RuntimeCoherent`.
-/

public section

open MeasureTheory OracleComp Aeneas.Std

namespace Interop.Rust

namespace RustOracleComp

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-! ## Possible outputs -/

/-- The possible outputs of a Rust computation are the values its run returns. -/
theorem mem_support_iff (mx : RustOracleComp spec α) (v : α) :
    v ∈ support mx ↔ some (Except.ok v) ∈ support mx.run.run := by
  rw [ExceptT.mem_support_iff, OptionT.mem_support_iff]

theorem support_eq (mx : RustOracleComp spec α) :
    support mx = (fun v => some (Except.ok v)) ⁻¹' support mx.run.run := by
  ext v
  exact mem_support_iff mx v

theorem support_ok (v : α) : support (ok v : RustOracleComp spec α) = {v} := by
  ext w
  simp [eq_comm]

@[simp]
theorem support_fail (e : Error) : support (fail e : RustOracleComp spec α) = ∅ := by
  ext w
  simp

@[simp]
theorem support_div : support (div : RustOracleComp spec α) = ∅ := by
  ext w
  simp

/-! ## Output measure and failure -/

section Measure

variable [spec.AnswerMeasure]

/-- The output measure of a Rust computation is its run's measure on the returned values. -/
theorem evalDist_apply [MeasurableSpace α] (mx : RustOracleComp spec α) (s : Set α) :
    𝒟[mx] s = 𝒟[mx.run.run] ((fun v => some (Except.ok v)) '' s) := by
  rw [ExceptT.evalDist_apply, OptionT.evalDist_apply, Set.image_image]

/-- An event of a Rust computation is the event that its run returns a value satisfying it. -/
theorem prEvent_eq (mx : RustOracleComp spec α) (p : α → Prop) :
    Pr{let v ← mx}[p v] = Pr{let r ← mx.run.run}[∃ v, r = some (Except.ok v) ∧ p v] := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, evalDist_apply]
  congr 1
  ext r
  simp [and_comm, eq_comm]

/-- A lifted oracle computation has the oracle computation's output measure. -/
@[simp]
theorem evalDist_liftOracleComp [MeasurableSpace α] (oa : OracleComp spec α) :
    𝒟[(liftOracleComp oa : RustOracleComp spec α)] = 𝒟[oa] := by
  change 𝒟[(liftM (liftM oa : OptionT (OracleComp spec) α) : RustOracleComp spec α)] = _
  rw [ExceptT.evalDist_liftM, OptionT.evalDist_liftM]

/-- A returned value never fails. -/
theorem prFail_ok (v : α) : prFail (ok v : RustOracleComp spec α) = 0 := by
  simp [ok]

/-- A panic fails with probability one. -/
@[simp]
theorem prFail_fail (e : Error) : prFail (fail e : RustOracleComp spec α) = 1 := by
  let : MeasurableSpace α := ⊤
  rw [prFail_eq_one_sub_evalDist_univ, evalDist_apply, run_run_fail]
  simp

/-- A divergence fails with probability one. -/
@[simp]
theorem prFail_div : prFail (div : RustOracleComp spec α) = 1 := by
  let : MeasurableSpace α := ⊤
  rw [prFail_eq_one_sub_evalDist_univ, evalDist_apply, run_run_div]
  simp

/-- A lifted oracle computation never fails: it neither panics nor diverges. -/
@[simp]
theorem prFail_liftOracleComp (oa : OracleComp spec α) :
    prFail (liftOracleComp oa : RustOracleComp spec α) = 0 := by
  let : MeasurableSpace α := ⊤
  rw [prFail_eq_one_sub_evalDist_univ, evalDist_liftOracleComp]
  simp

/-- A Rust computation fails with the probability that it diverges plus the probability that it
panics. -/
theorem prFail_eq (mx : RustOracleComp spec α) :
    prFail mx = Pr{let r ← mx.run.run}[r = none] +
      Pr{let r ← mx.run.run}[∃ e, r = some (Except.error e)] := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prFail_eq_one_sub_evalDist_univ, evalDist_apply, Set.image_univ,
    prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    ← measure_union _ MeasurableSet.of_discrete, ← prob_compl_eq_one_sub MeasurableSet.of_discrete]
  · congr 1
    ext r
    rcases r with _ | _ | v <;> simp
  · exact Set.disjoint_left.mpr fun r h₁ h₂ => by
      obtain ⟨e, rfl⟩ := h₂
      simp at h₁

end Measure

end RustOracleComp

/-! ## Lifted `RustM` code -/

section Lift

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- The possible outputs of lifted Rust code are the value it returns: a panic or a divergence
has none. -/
theorem mem_support_liftRustM_iff (x : RustM α) (v : α) :
    v ∈ support (liftRustM x : RustOracleComp spec α) ↔ x = RustM.ok v := by
  cases x using RustM.cases with
  | ret w =>
    rw [liftRustM_ok, RustOracleComp.support_ok, Set.mem_singleton_iff, RustM.ok.injEq, eq_comm]
  | vis i k =>
    obtain ⟨e, he⟩ := RustM.vis_eq_fail i k
    rw [he, liftRustM_fail, RustOracleComp.support_fail]
    simp
  | div =>
    rw [liftRustM_div, RustOracleComp.support_div]
    simp

variable [spec.AnswerMeasure]

theorem prFail_liftRustM_ok (v : α) :
    prFail (liftRustM (RustM.ok v) : RustOracleComp spec α) = 0 := by
  rw [liftRustM_ok, RustOracleComp.prFail_ok]

theorem prFail_liftRustM_fail (e : Aeneas.Std.Error) :
    prFail (liftRustM (RustM.fail e) : RustOracleComp spec α) = 1 := by
  rw [liftRustM_fail, RustOracleComp.prFail_fail]

theorem prFail_liftRustM_div :
    prFail (liftRustM (RustM.div : RustM α) : RustOracleComp spec α) = 1 := by
  rw [liftRustM_div, RustOracleComp.prFail_div]

end Lift

/-! ## The runtime -/

/-- The runtime of Rust computations over uniform sampling. It observes outputs through the
stack's measure semantics, in which panics and divergence are missing mass, and lifts public
randomness as total, panic-free Rust code. -/
@[expose] noncomputable def rustRuntime : ProbCompRuntime (RustOracleComp unifSpec) where
  toSemanticsVia := SemanticsVia.ofEvalDistSemantics (RustOracleComp unifSpec)
  toProbCompLift := ProbCompLift.ofMonadLift (RustOracleComp unifSpec)
  evalDist_map_eq _f hf mx := evalDist_map mx hf

variable {α : Type}

@[simp]
theorem rustRuntime_evalDist [MeasurableSpace α] (mx : RustOracleComp unifSpec α) :
    rustRuntime.evalDist mx = 𝒟[mx] := rfl

@[simp]
theorem rustRuntime_prFail [MeasurableSpace α] (mx : RustOracleComp unifSpec α) :
    rustRuntime.prFail mx = prFail mx :=
  SemanticsVia.ofEvalDistSemantics_prFail mx

/-- The runtime lifts public randomness as a total, panic-free Rust computation. -/
@[simp]
theorem rustRuntime_liftProbComp (mx : ProbComp α) :
    rustRuntime.liftProbComp mx = RustOracleComp.liftOracleComp mx := rfl

/-- The Rust runtime is coherent: it observes the stack's lawful measure semantics, preserves
public sampling, and its outputs are possible outputs almost surely. -/
theorem runtimeCoherent_rustRuntime : AKE.UAKE.RuntimeCoherent rustRuntime where
  lawfulAttach := inferInstance
  lawful := inferInstance
  evalDist_eq _ := rfl
  lift_evalDist_eq mx := by
    rw [rustRuntime_liftProbComp, RustOracleComp.evalDist_liftOracleComp]
  ae_mem_support mx :=
    evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete fun _ hx ↦ hx

end Interop.Rust
