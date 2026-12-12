/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics

/-!
# Lemma arguments, the rule set and leftover events of `pvcgen`

`pvcgen [h, foo, ← bar]` passes its arguments to every step that rewrites: a first
`simp only [...] at *`, core `vcgen` (which tries each one as a spec before using it as an
equation), and each finishing `simp` or `simp_all`. Lemmas registered with `@[pvcgen_simp]` are in
the default simp set while `pvcgen` runs. The events step also lowers the events of an
`OptionT` program, through lifted draws and `OptionT.mk`, and reads the mass of `True` under a
mapped program as an event.

The tests of arguments and of the left summand lemma start with a control showing that `pvcgen`
without the argument or the lemma leaves the goal open.

* *Lemma arguments*: an equation needed only after evaluation, a reversed equation, a definition
  to unfold whose event is lowered once it is unfolded, and a support spec for a program that
  `pvcgen` cannot unfold.
* *The rule set*: a local registration, and the summand lemmas
  `QueryImpl.simulateQ_add_liftM_left` and `_right`, which apply only once the finishing `simp`
  has pushed `simulateQ` through the map, also in the body of a `theorem`, which is elaborated on a
  branch of the environment of its own.
* *Events*: an `OptionT.mk` program on its own and after a lifted draw, a bound on such an event
  by a hypothesis, the run of a simulated experiment with and without a lifted initial state, and
  the mass of `True` under a mapped opaque program.
* *Leftover goals as events*: goals that `pvcgen` cannot close come back stated with `Pr`, in the
  goal and the hypotheses, so that a lemma about `Pr` closes them; the simp set `wp_to_prEvent`
  on its own.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.PvcgenLemmas

/-! ## Lemma arguments -/

/-- A function that `simp` cannot evaluate. -/
@[irreducible] def toggle (b : Bool) : Bool := !b

theorem toggle_toggle (b : Bool) : toggle (toggle b) = b := by
  unfold toggle; simp

theorem not_eq_toggle (b : Bool) : (!b) = toggle b := by
  unfold toggle; rfl

/- The equation applies only after evaluation substitutes `c := toggle b`, so the first
`simp only` cannot use it and the finishing `simp` must. -/
example : Pr{let b ← $ᵗ Bool; let c ← pure (toggle b)}[toggle c = b] = 1 := by
  fail_if_success (pvcgen; done)
  pvcgen [toggle_toggle]

example : Pr{let b ← $ᵗ Bool}[toggle b = !b] = 1 := by
  fail_if_success (pvcgen; done)
  pvcgen [← not_eq_toggle]

/-- An experiment whose `OptionT.mk` event appears only once it is unfolded. -/
noncomputable def experiment : OptionT ProbComp Bool :=
  OptionT.mk (do let b ← $ᵗ Bool; pure (some b))

/- The definition is unfolded before routing, and the event it exposes is lowered with it. -/
example : Pr{let z ← experiment}[(z || !z) = true] = 1 := by
  fail_if_success (pvcgen; done)
  pvcgen [experiment]

/-- A program that `pvcgen` cannot see through. -/
@[irreducible] noncomputable def small : ProbComp ℕ := (fun i : Fin 10 => i.val) <$> ($ᵗ Fin 10)

theorem small_lt (n : ℕ) (hn : n ∈ support small) : n < 10 := by
  unfold small at hn; simp at hn; omega

/- A support spec lets core `vcgen` descend through both draws of the opaque program; the support
lemma alone does not. -/
example : Pr{let n ← small; let m ← small}[n < 10 ∧ m < 10] = 1 := by
  fail_if_success (pvcgen [small_lt]; done)
  pvcgen [OracleComp.Lower.Spec.ofSupport small, small_lt]

/-- info: Try this:

  [apply] pvcgen pointwise [OracleComp.Lower.Spec.ofSupport small, small_lt] -/
#guard_msgs in
example : Pr{let n ← small; let m ← small}[n < 10 ∧ m < 10] = 1 := by
  pvcgen? [OracleComp.Lower.Spec.ofSupport small, small_lt]

/- An argument that does not elaborate stops the call before any route runs. -/
/-- error: Unknown identifier `toggle_tggle` -/
#guard_msgs in
example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  pvcgen [toggle_tggle]

/-! ## The rule set -/

attribute [local pvcgen_simp] toggle_toggle in
example : Pr{let b ← $ᵗ Bool; let c ← pure (toggle b)}[toggle c = b] = 1 := by
  pvcgen

section Summands

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}

/- `simulateQ` must first be pushed through the map, so a `simp only` with the summand lemma makes
no progress, while the finishing `simp` uses it. -/
example (impl₁ : QueryImpl spec₁ ProbComp) (impl₂ : QueryImpl spec₂ ProbComp)
    (oa : OracleComp spec₁ Bool) (h : Pr{let b ← simulateQ impl₁ oa}[b = true] = 1) :
    Pr{let b ← simulateQ (impl₁ + impl₂) ((fun b => !b) <$>
      (liftM oa : OracleComp (spec₁ + spec₂) Bool))}[b = false] = 1 := by
  fail_if_success simp only [QueryImpl.simulateQ_add_liftM_left]
  fail_if_success (pvcgen [-QueryImpl.simulateQ_add_liftM_left]; done)
  pvcgen

/-- The first summand example as a `theorem`, whose body is elaborated on a branch of the
environment of its own. -/
theorem simulateQ_add_liftM_left_in_theorem (impl₁ : QueryImpl spec₁ ProbComp)
    (impl₂ : QueryImpl spec₂ ProbComp) (oa : OracleComp spec₁ Bool)
    (h : Pr{let b ← simulateQ impl₁ oa}[b = true] = 1) :
    Pr{let b ← simulateQ (impl₁ + impl₂) ((fun b => !b) <$>
      (liftM oa : OracleComp (spec₁ + spec₂) Bool))}[b = false] = 1 := by
  pvcgen

attribute [-pvcgen_simp] QueryImpl.simulateQ_add_liftM_left in
example (impl₁ : QueryImpl spec₁ ProbComp) (impl₂ : QueryImpl spec₂ ProbComp)
    (oa : OracleComp spec₁ Bool) (h : Pr{let b ← simulateQ impl₁ oa}[b = true] = 1) :
    Pr{let b ← simulateQ (impl₁ + impl₂) ((fun b => !b) <$>
      (liftM oa : OracleComp (spec₁ + spec₂) Bool))}[b = false] = 1 := by
  fail_if_success (pvcgen; done)
  pvcgen [QueryImpl.simulateQ_add_liftM_left]

example (impl₁ : QueryImpl spec₁ ProbComp) (impl₂ : QueryImpl spec₂ ProbComp)
    (oa : OracleComp spec₂ Bool) (h : Pr{let b ← simulateQ impl₂ oa}[b = true] = 1) :
    Pr{let b ← simulateQ (impl₁ + impl₂) ((fun b => !b) <$>
      (liftM oa : OracleComp (spec₁ + spec₂) Bool))}[b = false] = 1 := by
  pvcgen

end Summands

/-! ## Events -/

example : Pr{let z ← (OptionT.mk (do let b ← $ᵗ Bool; pure (some b)) : OptionT ProbComp Bool)}[
    (z || !z) = true] = 1 := by
  pvcgen

/- `Pr{…}` writes an event over several draws as one chain of binds, so the event of an
`OptionT.mk` program that follows a lifted draw is lowered through the bind. -/
example {σ : Type} (init : ProbComp σ) (g : σ → ProbComp Bool) :
    Pr{let a ← (liftM init : OptionT ProbComp σ); let z ← OptionT.mk (some <$> g a)}[
      (z || !z) = true] = 1 := by
  pvcgen

/- The same shape bounded by a hypothesis: the lifted draw is lowered too, so the event becomes
an expectation over the two `OracleComp` programs, which the hypothesis bounds. -/
example {α β : Type} (oa : ProbComp α) (mx : α → ProbComp (Option β)) (p : β → Prop)
    (ε : ℝ≥0∞) (h : ∀ a, Pr{let o ← mx a}[o.elim False p] ≤ ε) :
    Pr{let a ← (liftM oa : OptionT ProbComp α); let z ← OptionT.mk (mx a)}[p z] ≤ ε := by
  pvcgen

section Experiment

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/- The shape of a completeness experiment: the run of a stateful simulation, with challenges
answered by the right summand, wrapped as an optional program. -/
example (init : ProbComp σ) (impl : QueryImpl spec (StateT σ ProbComp))
    (chal : QueryImpl unifSpec (StateT σ ProbComp)) (run : OracleComp spec (Option Bool))
    (P : Bool → Prop) (h : ∀ s, Pr{let z ← (simulateQ impl run).run' s}[z.elim False P] = 1) :
    Pr{let z ← OptionT.mk (init >>= fun s =>
      (simulateQ (impl + chal) (liftM run : OracleComp (spec + unifSpec) _)).run' s)}[P z] = 1 := by
  pvcgen

/- The same experiment with the initial state drawn by a lifted program before `OptionT.mk`, the
shape of ArkLib's experiments once unfolded. -/
example (init : ProbComp σ) (impl : QueryImpl spec (StateT σ ProbComp))
    (chal : QueryImpl unifSpec (StateT σ ProbComp)) (run : OracleComp spec (Option Bool))
    (P : Bool → Prop) (h : ∀ s, Pr{let z ← (simulateQ impl run).run' s}[z.elim False P] = 1) :
    Pr{let s ← (liftM init : OptionT ProbComp σ)
       let z ← OptionT.mk
         ((simulateQ (impl + chal) (liftM run : OracleComp (spec + unifSpec) _)).run' s)}[
      P z] = 1 := by
  pvcgen

end Experiment

example (oa : ProbComp ℕ) (p : ℕ → Prop) (h : Pr{let n ← oa}[p n] = 1) :
    𝒟[p <$> oa] {True} = 1 := by
  pvcgen

/-! ## Leftover goals as events -/

section Leftover

variable {α β : Type}

/- `pvcgen` evaluates the goal and the hypothesis as expectations and cannot compare them; it leaves
both as events, where monotonicity of `Pr` applies. -/
example (oa : ProbComp α) (p q : α → Prop) (h : ∀ x, p x → q x) (ε : ℝ≥0∞)
    (hq : Pr{let x ← oa}[q x] ≤ ε) : Pr{let x ← oa}[p x] ≤ ε := by
  pvcgen
  exact (prEvent_mono_of_support oa p q fun a _ => h a).trans hq

/- The nested expectation of two opaque programs comes back as the event of their bind. -/
example (oa : ProbComp α) (f : α → ProbComp β) (p : β → Prop) (g : β → β) (ε : ℝ≥0∞)
    (hg : ∀ y, p (g y) → p y) (h : ∀ a, Pr{let y ← f a}[p y] ≤ ε) :
    Pr{let x ← oa; let y ← f x}[p (g y)] ≤ ε := by
  pvcgen
  exact prEvent_bind_le_of_forall_le oa f _ fun a =>
    (prEvent_mono_of_support _ _ _ fun y _ => hg y).trans (h a)

/- A constant factor is taken out of the expectation. -/
example (oa : ProbComp α) (p : α → Prop) (c : ℝ≥0∞) (h : Pr{let x ← oa}[p x] ≤ 1 / 2) :
    wp oa (fun x => c * 𝟙⟦p x⟧) ≤ c / 2 := by
  pvcgen
  guard_target = c * Pr{let x ← oa}[p x] ≤ c / 2
  rw [div_eq_mul_inv]
  gcongr
  exact ENNReal.le_inv_iff_mul_le.mpr h

/- The run of a transformer program is an `OracleComp` program, so its event comes back the same
way: a stateful bind of two opaque programs, and the event of an `OptionT.mk` program, which the
events step writes over the wrapped program. -/
example {σ : Type} (mx : StateT σ ProbComp α) (f : α → StateT σ ProbComp β) (s : σ)
    (p : β → Prop) (ε : ℝ≥0∞) (h : ∀ a t, Pr{let w ← (f a).run t}[p w.1] ≤ ε) :
    Pr{let w ← (mx >>= f).run s}[p w.1] ≤ ε := by
  pvcgen
  exact prEvent_bind_le_of_forall_le _ _ _ fun z => h z.1 z.2

example (mx : ProbComp (Option α)) (p q : α → Prop) (h : ∀ x, p x → q x) (ε : ℝ≥0∞)
    (hq : Pr{let x ← OptionT.mk mx}[q x] ≤ ε) : Pr{let x ← OptionT.mk mx}[p x] ≤ ε := by
  pvcgen
  exact (prEvent_mono_of_support _ _ _ fun o _ => by cases o; exacts [id, h _]).trans hq

example (oa : ProbComp α) (p : α → Prop) :
    wp oa (fun x => 𝟙⟦p x⟧) = Pr{let x ← oa}[p x] := by
  simp only [wp_to_prEvent]

example (oa : ProbComp α) (f : α → ProbComp β) (p : β → Prop) :
    wp oa (fun a => wp (f a) (fun y => 𝟙⟦p y⟧)) = Pr{let y ← oa >>= f}[p y] := by
  simp only [wp_to_prEvent]

example (oa : ProbComp α) (p : α → Prop) (r : ℝ≥0∞) (h : r ≤ Pr{let x ← oa}[p x]) :
    Triple r oa (fun x => 𝟙⟦p x⟧) := by
  simp only [wp_to_prEvent]
  exact h

end Leftover

end VCVioTest.ProgramLogic.PvcgenLemmas
