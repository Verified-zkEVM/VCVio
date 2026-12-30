/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.OptionT.Basic

/-!
# Event bounds, support characterizations, and uniform counting

These checks exercise the `Pr{…}[…]` forms of support characterizations of probability-one
events, conditional bounds on reachable draws when attachment is only weakly lawful,
support-indexed comparison and conditional lower bounds when the computation can fail, wrapped
optional games simulated from a sampled state, and the boundary and negative cases of counting
statements about uniform samples. Nothing here imports a discrete probability backend.
The game shapes follow interactive-protocol security definitions: a stateful oracle
implementation, an initial state sampled once, and an `OptionT`-wrapped execution whose failures
are excluded from the observed event.
-/

public section

open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped ENNReal

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "event bounds unexpectedly import PMF"

namespace VCVioTest.EventBounds

universe v

/-! ## An abstract lawful monad

At any `m : Type → Type v`, `simp` bounds an event by one, and the conditional bound on reachable
draws needs only `WeaklyLawfulMonadAttach`. These fail if `prEvent_le_one` leaves the simp set, or
if the attach section of `VCVio/EvalDist/ProbabilityBounds.lean` comes to need
`LawfulMonadAttach`. The union-bound and conditioning examples are the only checks that those
lemmas hold at an abstract monad, not just at `ProbComp`. -/

section monad

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}

example (mx : m α) (p : Fin 5 → α → Prop) {ε : ℝ≥0∞} (h : ∀ i, Pr{let x ← mx}[p i x] ≤ ε) :
    Pr{let x ← mx}[∃ i, p i x] ≤ 5 * ε := by
  simpa using prEvent_exists_le_card_mul mx p h

/-- With at most one index satisfying the predicate, the bound is a single `ε`. -/
example (mx : m α) (event : ℕ → α → Prop) {ε : ℝ≥0∞}
    (h : Pr{let x ← mx}[event 7 x] ≤ ε) :
    Pr{let x ← mx}[∃ i, i = 7 ∧ event i x] ≤ ε :=
  prEvent_exists_and_le_of_subsingleton mx (· = 7) event (by rintro i rfl; exact h)
    fun _ ha _ hb ↦ ha.trans hb.symm

example (mx : m α) (p : α → Prop) : Pr{let x ← mx}[p x] ≤ 1 := by simp

/-- Conditioning on a bad event of the common draw. -/
example (mx : m α) (f : α → m β) (bad : α → Prop) (q : β → Prop) {ε : ℝ≥0∞}
    (h : ∀ a, ¬ bad a → Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[bad a] + ε :=
  prEvent_bind_le_prEvent_add mx f bad q h

/-- The conditional bound only needs to hold on reachable draws. -/
example [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (mx : m α) (f : α → m β) (q : β → Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← mx >>= f}[q y] ≤ ε :=
  prEvent_bind_le_of_forall_le_of_support mx f q h

-- Control: a weakly lawful attachment does not give a lawful one, so the bound above would stop
-- applying if it came to need `LawfulMonadAttach`.
/--
error: failed to synthesize instance of type class
  LawfulMonadAttach m

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example [MonadAttach m] [WeaklyLawfulMonadAttach m] : LawfulMonadAttach m := inferInstance

end monad

/-! ## Games in `OptionT ProbComp`

A verifier that reads a state-dependent answer through a stateful implementation and rejects
by failing. Completeness is a support statement about the unsimulated program. -/

section game

/-- An oracle with a single query returning a natural number. -/
@[expose, reducible] def counterSpec : OracleSpec Unit := fun _ ↦ Nat

/-- A stateful implementation answering with the current counter and incrementing it. -/
@[expose] def counterImpl : QueryImpl counterSpec (StateT Nat ProbComp) where
  toFun _ :=
    StateT.mk fun n ↦ pure (n, n + 1)

/-- A program that queries twice and returns the first answer with the sum of both after a
check that every answer passes. -/
@[expose] def twoQueries : OptionT (OracleComp counterSpec) (Nat × Nat) := do
  let a ← (query () : OracleComp counterSpec (counterSpec.Range ()))
  let b ← (query () : OracleComp counterSpec (counterSpec.Range ()))
  if a ≤ a + b then pure (a, a + b) else failure

/-- The completeness game samples a starting counter and runs the program. -/
@[expose] def game (init : ProbComp Nat) : OptionT ProbComp (Nat × Nat) :=
  OptionT.mk (do let s ← init; (simulateQ counterImpl twoQueries.run).run' s)

/-- Positive probability gives a present value before the oracle is interpreted. -/
example (init : ProbComp Nat) (p : Nat × Nat → Prop)
    (h : 0 < Pr{let r ← game init}[p r]) :
    ∃ r, some r ∈ support twoQueries.run ∧ p r :=
  OptionT.exists_mem_support_of_prEvent_mk_simulateQ_run'_pos (init := init)
    (impl := counterImpl) h

/-- A property of every present value of the unsimulated program holds with probability one in
the simulated game, whatever the initial state and implementation. -/
example (init : ProbComp Nat) :
    Pr{let r ← game init}[r.1 ≤ r.2] = 1 := by
  refine OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init counterImpl _ _ ?_
  intro o ho
  simp only [twoQueries, HasQuery.instOfMonadLift_query, le_add_iff_nonneg_right, zero_le,
    ↓reduceIte, bind_pure_comp, OptionT.run_bind, OptionT.run_monadLift, monadLift_self,
    OptionT.run_map, Functor.map_map, Option.map_some, Option.elimM_map, Option.elim_some,
    MonadAttach.support_bind, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
    Set.range_id, Set.mem_univ, MonadAttach.support_map, Set.image_univ, Set.iUnion_true,
    Set.mem_iUnion, Set.mem_range] at ho
  obtain ⟨a, b, rfl⟩ := ho
  exact ⟨(a, a + b), rfl, Nat.le_add_right a b⟩

/-- A failing game still admits support-indexed event comparison, without a losslessness
assumption or a measurable space on the payload. -/
example {α : Type} (mx : OptionT ProbComp α) (p q : α → Prop)
    (h : ∀ a ∈ support mx, p a → q a) :
    Pr{let a ← mx}[p a] ≤ Pr{let a ← mx}[q a] :=
  prEvent_mono_of_support mx p q h

/-- A potentially failing optional prefix preserves the honest product lower bound: only the
mass of the prefix event contributes, and every continuation reached under that event satisfies
the conditional lower bound. -/
example {α β : Type} (mx : OptionT ProbComp α) (f : α → OptionT ProbComp β)
    (p : α → Prop) (q : β → Prop) {r r' : ℝ≥0∞}
    (h : r ≤ Pr{let a ← mx}[p a])
    (h' : ∀ a, p a → r' ≤ Pr{let b ← f a}[q b]) :
    r * r' ≤ Pr{let b ← mx >>= f}[q b] :=
  mul_le_prEvent_bind_of_forall mx f p q h h'

end game

/-! ## Universe-polymorphic oracle measures

The AE sequencing rule and the support characterization at oracle answers and results in
`Type (w + 1)`. They fail if either ties the index universe to the answer universe or pins answers
to `Type 0`. -/

section oracleUniverse

universe u w

variable {ι : Type u} {spec : OracleSpec.{u, w + 1} ι}

/-- The AE sequencing API accepts oracle answers and results strictly above `Type 0`. -/
example [OracleSpec.AnswerMeasure spec]
    {α β : Type (w + 1)} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (mx : OracleComp spec α) (f : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event)
    (h : ∀ᵐ a ∂𝒟[mx], 𝒟[f a] event = 1) :
    𝒟[mx >>= f] event = 1 :=
  evalDist_bind_apply_eq_one_of_ae mx f hevent h

/-- The support characterization also accepts oracle answers and results above `Type 0`. -/
example [OracleSpec.UniformAnswerMeasure spec]
    {α : Type (w + 1)} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : OracleComp spec α) (p : α → Prop) :
    𝒟[mx] {x | p x} = 1 ↔ ∀ x ∈ support mx, p x :=
  evalDist_apply_setOf_eq_one_iff_forall_mem_support mx p

end oracleUniverse

/-! ## Uniform counting -/

section uniform

/-- The conditional snoc bound includes the empty-prefix boundary. -/
example (event : (Fin 1 → Fin 3) → Prop) (bad : (Fin 0 → Fin 3) → Prop) {ε : ℝ≥0∞}
    (h : ∀ y, ¬ bad y → Pr{let x ← $ᵗ Fin 3}[event (Fin.snoc y x)] ≤ ε) :
    Pr{let z ← $ᵗ (Fin 1 → Fin 3)}[event z] ≤
      Pr{let y ← $ᵗ (Fin 0 → Fin 3)}[bad y] + ε :=
  SampleableType.prEvent_uniformSample_finSnoc_le_add event bad h

/-- The dependent-product constructor includes an empty product even when its unreachable fibers
are empty. -/
noncomputable example : SampleableType (∀ _i : Fin 0, Empty) := by
  letI : ∀ _i : Fin 0, Nonempty Empty := fun i => Fin.elim0 i
  exact SampleableType.piOfFintype _

/-- Disjointness is needed: counting the event `x = 0` under two indices gives twice its
probability. -/
example :
    Pr{let x ← $ᵗ Fin 4}[x = 0] ≠ ∑ _i : Bool, Pr{let x ← $ᵗ Fin 4}[x = 0] := by
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  intro h
  have h' : (1 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by simpa [← two_mul] using h
  have := (ENNReal.mul_left_inj (by simp) (by simp)).mp h'
  norm_num at this

/-- Without disjointness the sum is still an upper bound. This is the overlapping-event case of
`prEvent_le_sum_of_support`, next to the control above that shows disjointness is needed for
equality. -/
example :
    Pr{let x ← $ᵗ Fin 4}[x = 0] ≤ ∑ _i : Bool, Pr{let x ← $ᵗ Fin 4}[x = 0] :=
  prEvent_le_sum_of_support Finset.univ _ _ (fun _ x ↦ x = 0) fun _ _ h ↦ ⟨true, by simp, h⟩

end uniform

end VCVioTest.EventBounds
