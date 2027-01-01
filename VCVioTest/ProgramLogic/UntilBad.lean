/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Identical-until-bad canaries

The fundamental lemma needs no measurable structure on the simulation state and applies to
real-valued outputs with their Borel structure. The comparison by a sum over positions needs no
query budget. Agreement and domination until bad of two sums of handlers follow from those of the
summands.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "identical-until-bad unexpectedly imports PMF"

namespace VCVioTest.ProgramLogic.UntilBad

/-- A state carrying an unmeasured payload beside a bad flag: the handlers may disagree on the
step that sets the flag. -/
example (σ : Type) (impl₁ impl₂ : QueryImpl unifSpec (StateT ((ℝ → σ) × Bool) ProbComp))
    (oa : ProbComp ℝ) (s₀ : (ℝ → σ) × Bool)
    (h_agree : ∀ t s, ¬s.2 = true → ∀ q : unifSpec.Range t × ((ℝ → σ) × Bool) → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬z.2.2 = true] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬z.2.2 = true])
    (h_mono₁ : ∀ t s, s.2 = true → ∀ z ∈ support ((impl₁ t).run s), z.2.2 = true)
    (h_mono₂ : ∀ t s, s.2 = true → ∀ z ∈ support ((impl₂ t).run s), z.2.2 = true) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[z.2.2 = true] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ (fun s => s.2 = true) h_agree
    h_mono₁ h_mono₂ oa s₀

/-- Handlers that coincide off bad input states. -/
example (σ : Type) (impl₁ impl₂ : QueryImpl unifSpec (StateT σ ProbComp)) (bad : σ → Prop)
    (oa : ProbComp ℝ) (s₀ : σ) (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq impl₁ impl₂ bad h_agree
    h_mono₁ h_mono₂ oa s₀

/-- Handlers within total variation `ε` on every query from a good state keep real-valued outputs
within `q * ε` plus the bad probability. -/
example (σ : Type) (impl₁ impl₂ : QueryImpl unifSpec (StateT σ ProbComp)) (bad : σ → Prop)
    (ε : ENNReal) (oa : ProbComp ℝ) (q : ℕ) (h_qb : oa.IsQueryBoundP (fun _ => True) q) (s₀ : σ)
    (h_step : ∀ t, True → ∀ s, ¬bad s →
      letI : MeasurableSpace (unifSpec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      q * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad impl₁ impl₂ bad _ h_step
    (fun _ h => absurd trivial h) h_mono₁ oa h_qb s₀

/-- Without a query budget: handlers at distance `ε t s` on each query from a good state keep
the runs within the sum of `ε` over the positions before a bad state, plus the bad probability. -/
example (σ : Type) [MeasurableSpace (ℝ × σ)] (impl₁ impl₂ : QueryImpl unifSpec (StateT σ ProbComp))
    (bad : σ → Prop) [DecidablePred bad] (ε : ℕ → σ → ENNReal) (oa : ProbComp ℝ) (s₀ : σ)
    (h_step : ∀ t s, ¬bad s →
      letI : MeasurableSpace (unifSpec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε t s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      PFunctor.FreeM.cursorSumUntil (OracleComp.ProgramLogic.handlerSpec impl₁) oa
        (fun _ s => decide (bad s))
        (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ +
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad impl₁ impl₂ bad ε h_step
    h_mono₁ oa s₀

/-- Handlers at distance zero from good states: the sum over positions vanishes, and only the
first handler has to keep bad states bad. -/
example (σ : Type) [MeasurableSpace (ℝ × σ)] (impl₁ impl₂ : QueryImpl unifSpec (StateT σ ProbComp))
    (bad : σ → Prop) (oa : ProbComp ℝ) (s₀ : σ)
    (h_step : ∀ t s, ¬bad s →
      letI : MeasurableSpace (unifSpec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ 0)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  classical
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad impl₁ impl₂ bad
    (fun _ _ => 0) h_step h_mono₁ oa s₀).trans_eq ?_
  rw [PFunctor.FreeM.cursorSumUntil_eq_zero
    (fun t s => OracleComp.ProgramLogic.handlerSpec_const impl₁ t 0 s) oa _ _ _
    (fun cursor s => by cases cursor.residual <;> rfl) (fun _ _ => rfl) s₀, zero_add]

/-- A handler that answers `false` and keeps the state. -/
@[expose] def keep : QueryImpl (Unit →ₒ Bool) (StateT Bool ProbComp) where
  toFun _ := StateT.mk fun s => pure (false, s)

/-- A handler that answers `b` and raises the bad flag. -/
@[expose] def raise (b : Bool) : QueryImpl (Unit →ₒ Bool) (StateT Bool ProbComp) where
  toFun _ := StateT.mk fun _ => pure (b, true)

/-- Two games with a handler per oracle that differ only on the step raising bad. -/
example : QueryImpl.AgreeUntilBad (keep + raise false) (keep + raise true) (· = true) :=
  (QueryImpl.AgreeUntilBad.of_run_eq fun _ _ _ => rfl).add
    (QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun _ _ _ =>
      .inr ⟨by simp [raise], by simp [raise]⟩)

/-- Agreement of the sums gives agreement of each summand. -/
example (h : QueryImpl.AgreeUntilBad (keep + raise false) (keep + raise true) (· = true)) :
    QueryImpl.AgreeUntilBad (raise false) (raise true) (· = true) :=
  ((QueryImpl.agreeUntilBad_add_iff _ _ _ _ _).1 h).2

/-- Raising bad is dominated by keeping the state, which leaves the shared summand alone. -/
example : QueryImpl.DominatedUntilBad (keep + raise false) (keep + keep) id (fun _ => True)
    (· = true) :=
  (QueryImpl.AgreeUntilBad.of_run_eq fun _ _ _ => rfl).dominatedUntilBad.add
    fun _ _ _ _ _ => by simp [raise]

/-- Domination of the sums gives domination of each summand. -/
example (h : QueryImpl.DominatedUntilBad (keep + raise false) (keep + keep) id (fun _ => True)
    (· = true)) :
    QueryImpl.DominatedUntilBad (raise false) keep id (fun _ => True) (· = true) :=
  ((QueryImpl.dominatedUntilBad_add_iff _ _ _ _ _ _ _).1 h).2

end VCVioTest.ProgramLogic.UntilBad
