/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

import Cslib.Tactic.Membership
import ToMathlib.MeasureTheory.Measure.Bool

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic

/-!
# Proof-Mode Entry / Exit Tactic Examples

This file validates proof-mode entry and exit tactics from
`VCVio.ProgramLogic.Tactics`: `game_trans`, `by_equiv`, `by_upto`, `by_dist`,
`rel_dist`, and relational simulation rules.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp
open OracleComp.ProgramLogic
open OracleComp.ProgramLogic.Relational
open scoped OracleComp.ProgramLogic

universe u

variable {ι : Type u} {spec : OracleSpec ι}
variable [∀ t, Finite (spec.Range t)]
variable [OracleSpec.AnswerMeasure spec]
variable {α β γ : Type}

/-! ## Handler normalization -/

section HandlerNormalization

/-- `handler_step` consumes PolyFun's generic handler normal form. -/
example {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : PFunctor.Handler.Stateful m Nat (PFunctor.monomial Bool Nat))
    (query : (PFunctor.monomial Bool Nat).A) (state : Nat) :
    h.run (PFunctor.FreeM.lift query) state = (h query).run state := by
  handler_step

/-- A counter that answers `true` and counts while it is below three, and `false` after. -/
@[simps]
def boundedCounter : QueryImpl (Unit →ₒ Bool) (StateT ℕ ProbComp) where
  toFun _ := do
    let n ← get
    if n < 3 then
      set (n + 1)
      return true
    else
      return false

/-- `handler_step` reads the state of a handler step and exposes the branch on its guard. -/
private theorem countBelow (n : ℕ) (h : n < 3) :
    (boundedCounter ()).run n = pure (true, n + 1) := by
  simp only [boundedCounter]
  handler_step
  rw [ite_eq_left h, pure_bind]

private theorem countFull (n : ℕ) (h : ¬n < 3) : (boundedCounter ()).run n = pure (false, n) := by
  simp only [boundedCounter]
  handler_step
  rw [ite_eq_right h]

/-- Reset the counter and answer false. -/
@[simps]
def resetCounter : QueryImpl (Unit →ₒ Bool) (StateT ℕ ProbComp) where
  toFun _ := fun _ => pure (false, 0)

example (n : ℕ) (h : n < 3) :
    ((boundedCounter + resetCounter) (.inl ())).run n = pure (true, n + 1) := by
  handler_step
  exact countBelow n h

example (n : ℕ) (h : ¬n < 3) :
    ((boundedCounter + resetCounter) (.inl ())).run n = pure (false, n) := by
  handler_step
  exact countFull n h

private theorem resetStep (n : ℕ) :
    ((boundedCounter + resetCounter) (.inr ())).run n = pure (false, 0) := by
  handler_step
  rfl

attribute [local membership =] mem_support_pure_iff in
example (n : ℕ) (z : Bool × ℕ)
    (hz : z ∈ support (do
      let reply ← ((boundedCounter + resetCounter) (.inr ())).run n
      ((boundedCounter + resetCounter) (.inl ())).run reply.2)) : z = (true, 1) := by
  obtain ⟨middle, hm, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [resetStep] at hm
  obtain rfl := (mem_support_pure_iff _ _).1 hm
  change z ∈ support (((boundedCounter + resetCounter) (.inl ())).run 0) at hz
  rw [QueryImpl.add_apply_inl, countBelow 0 (by decide)] at hz
  change z ∈ support (pure (true, 1) : ProbComp (Bool × ℕ)) at hz
  membership

/-- A program of count and reset queries cannot distinguish starting counts above the cap. -/
example (oa : OracleComp ((Unit →ₒ Bool) + (Unit →ₒ Bool)) α) (s t : ℕ)
    (hst : min s 3 = min t 3) :
    RelTriple ((simulateQ (boundedCounter + resetCounter) oa).run' s)
      ((simulateQ (boundedCounter + resetCounter) oa).run' t) (EqRel α) := by
  apply relTriple_simulateQ_run' _ _ (fun i j => min i 3 = min j 3) oa _ s t hst
  apply relTriple_add_apply_run
  · intro () i j hij
    by_cases hi : i < 3
    · have hj : j < 3 := by omega
      rw [countBelow i hi, countBelow j hj]
      exact relTriple_pure_pure ⟨rfl, by dsimp; omega⟩
    · have hj : ¬j < 3 := by omega
      rw [countFull i hi, countFull j hj]
      exact relTriple_pure_pure ⟨rfl, hij⟩
  · intro () _ _ _
    exact relTriple_pure_pure ⟨rfl, rfl⟩

end HandlerNormalization

/-! ## Real advantage from a Boolean game bound -/

open MeasureTheory in
example (μ ν : Measure Bool) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (bad : ℝ≥0∞) (hfinite : bad ≠ ⊤) (h : μ.boolDist ν ≤ bad) :
    |(μ {true}).toReal - (ν {true}).toReal| ≤ bad.toReal := by
  simpa only [Measure.toReal_boolDist] using ENNReal.toReal_mono hfinite h

open MeasureTheory in
example (μ : Measure Bool) (htotal : μ {true} + μ {false} = 1)
    (bad : ℝ≥0∞) (hfinite : bad ≠ ⊤) (h : μ.boolBias ≤ bad) :
    |(μ {true}).toReal - 1 / 2| ≤ bad.toReal / 2 := by
  have htrue : μ {true} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (htotal ▸ le_self_add)
  have hb := ENNReal.toReal_mono hfinite h
  rw [Measure.boolBias_eq_two_mul_absDiff_half μ htotal, ENNReal.toReal_mul,
    ENNReal.absDiff_toReal htrue (by simp)] at hb
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_one, mul_comm] using hb

/-! ## `game_trans` -/

example {g₁ g₂ g₃ : OracleComp spec α}
    (h₁ : g₁ =ᵈ g₂) (h₂ : g₂ =ᵈ g₃) :
    g₁ =ᵈ g₃ := by
  game_trans g₂
  · exact h₁
  · exact h₂

/-! ## `by_upto` -/

section ByUpto

variable {σ : Type} {ι : Type} {spec : OracleSpec ι}
variable [OracleSpec.AnswerMeasure spec]
variable {α : Type} [MeasurableSpace α]

example
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec)))
    (bad : σ → Prop)
    (oa : OracleComp spec α) (s₀ : σ)
    (h_agree : ∀ (t : spec.Domain) (s : σ), ¬bad s →
      (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ (t : spec.Domain) (s : σ), bad s →
      ∀ x ∈ support ((impl₁ t).run s), bad x.2)
    (h_mono₂ : ∀ (t : spec.Domain) (s : σ), bad s →
      ∀ x ∈ support ((impl₂ t).run s), bad x.2) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀)
      ≤ Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  by_upto bad
  · exact h_agree
  · exact h_mono₁
  · exact h_mono₂

end ByUpto

/-! ## Relational simulation -/

section RelSim

variable {σ₁ σ₂ : Type} {ι : Type} {spec : OracleSpec ι}
variable [∀ t, Finite (spec.Range t)]
variable [OracleSpec.AnswerMeasure spec]
variable {α : Type}

example
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec)))
    (R_state : σ₁ → σ₂ → Prop)
    (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂),
      R_state s₁ s₂ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2))
    (s₁ : σ₁) (s₂ : σ₂) (hs : R_state s₁ s₂) :
    ⟪(simulateQ impl₁ oa).run s₁
     ~ (simulateQ impl₂ oa).run s₂
     | fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2⟫ := by
  rvcstep using R_state
  all_goals first | exact himpl | exact hs

example
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec)))
    (R_state : σ₁ → σ₂ → Prop)
    (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂),
      R_state s₁ s₂ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2))
    (s₁ : σ₁) (s₂ : σ₂) (hs : R_state s₁ s₂) :
    ⟪(simulateQ impl₁ oa).run' s₁
     ~ (simulateQ impl₂ oa).run' s₂
     | EqRel α⟫ := by
  rvcstep
  all_goals first | exact himpl | exact hs

end RelSim

/-! ## Relational simulation via exact distribution -/

section RelSimDist

variable {σ : Type} {ι : Type} {spec : OracleSpec ι}
variable [∀ t, Finite (spec.Range t)]
variable [OracleSpec.AnswerMeasure spec]
variable {α : Type}

example
    (impl₁ : QueryImpl spec (StateT σ (OracleComp spec)))
    (impl₂ : QueryImpl spec (StateT σ (OracleComp spec)))
    (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s : σ), (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (s₁ s₂ : σ) (hs : s₁ = s₂) :
    ⟪(simulateQ impl₁ oa).run' s₁
     ~ (simulateQ impl₂ oa).run' s₂
     | EqRel α⟫ := by
  rvcstep
  · exact himpl
  · exact hs

end RelSimDist

/-! ## `=ᵈ` / `by_equiv` -/

section EqualInDistribution

example (oa : OracleComp spec α) :
    oa =ᵈ oa := by
  rvcgen

/-
Using `rvcgen?` can explain the behavior of `rvcgen`:

example (oa : OracleComp spec α) :
    oa =ᵈ oa := by
  rvcgen?
-/

example [SampleableType α]
    (f : α → α) (hf : Function.Bijective f) :
    (f <$> ($ᵗ α : ProbComp α)) =ᵈ ($ᵗ α : ProbComp α) := by
  conv_rhs => rw [← id_map ($ᵗ α : ProbComp α)]
  by_equiv
  rvcstep using f
  exact hf

example {oa₁ oa₂ : OracleComp spec α}
    {f₁ f₂ : α → OracleComp spec β}
    {g₁ g₂ : β → OracleComp spec γ}
    {R : RelPost β β}
    (h12 : ⟪oa₁ >>= f₁ ~ oa₂ >>= f₂ | R⟫)
    (h23 : ∀ b₁ b₂, R b₁ b₂ → ⟪g₁ b₁ ~ g₂ b₂ | EqRel γ⟫) :
    (oa₁ >>= f₁ >>= g₁) =ᵈ (oa₂ >>= f₂ >>= g₂) := by
  rvcgen using R

end EqualInDistribution

/-! ## `by_dist` -/

section ByDist

example {game₁ game₂ : OracleComp spec Bool} {ε₁ ε₂ : ℝ≥0∞}
    (hbound : AdvBound game₁ ε₁) (htv : measureETVDist game₁ game₂ ≤ ε₂) :
    AdvBound game₂ (ε₁ + ε₂) := by
  by_dist ε₂
  · exact hbound
  · exact htv

end ByDist

/-! ## `rel_dist` -/

section RelDist

variable {ι : Type} {spec : OracleSpec ι} [∀ t, Finite (spec.Range t)]
variable [OracleSpec.AnswerMeasure spec]
variable {α : Type}

example {oa ob : OracleComp spec α} (h : oa =ᵈ ob) :
    ⟪oa ~ ob | EqRel α⟫ := by
  rel_dist
  exact h

end RelDist
