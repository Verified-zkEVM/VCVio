/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Constructions.Fork.Basic
public import ToMathlib.Probability.Kernel.Quadratic

/-!
# Event probability bounds

These checks run without a discrete probability backend. At an abstract monad in any universe
they check the conditional-square and selector-partition bounds, and that event maps and
independent conjunctions normalize with `simp` and `grind`. Occurrence answer marginals and
collision bounds infer their mass properties and need no measurable structures on completion
records or main outputs.
-/

public section

open MeasureTheory ProbabilityTheory OracleSpec

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "probability bounds unexpectedly import PMF"

-- The `Pr{…}[…]` notation prints its delimiter on the first line (`Pr{let `), keeps a multiline
-- event's line break and the doubled-brace form, and parses across lines. This fails if its
-- pretty-printer or parser changes.
run_cmd do
  let one ←`(Pr{let x ← (pure 1 : Option Nat)}[x = 1])
  let many ← `(Pr{let x ← (pure 1 : Option Nat); let y ← pure (x + 1)}[y = 2])
  let spaced ← `(Pr{ let x ← (pure 1 : Option Nat)}[x = 1])
  for stx in #[one, many, spaced] do
    let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm stx)
    unless fmt.pretty.startsWith "Pr{let " do
      throwError "unexpected event delimiter formatting: {fmt}"
  let .ok multiline := Lean.Parser.runParserCategory (← Lean.getEnv) `term
      "Pr{\n  let x ← (pure 1 : Option Nat)}[x = 1]"
    | throwError "multiline probability notation did not parse"
  let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm ⟨multiline⟩)
  unless fmt.pretty.startsWith "Pr{\n" do
    throwError "unexpected multiline event formatting: {fmt}"
  let braced ← `(Pr{{let x ← (pure 1 : Option Nat)}}[x = 1])
  let fmt ← Lean.Elab.Command.liftCoreM (Lean.PrettyPrinter.ppTerm braced)
  unless fmt.pretty.startsWith "Pr{{" do
    throwError "unexpected braced event formatting: {fmt}"

namespace VCVioTest.ProbabilityBounds

universe v

-- At any `m : Type → Type v`, event maps and independent conjunctions close by `simp` and `grind`,
-- which fails if the map rule or `prEvent_bind_bind_and` leaves those sets. The conditional-square
-- and selector-partition bounds hold at a free universe, which fails if either signature collapses
-- to `Type → Type`. The `grw` example is the only check that rewriting with `prEvent_mono` works
-- at an abstract monad.
section monad

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β γ : Type}

example (mx : m α) (f : α → β) (p : β → Prop) :
    Pr{let y ← f <$> mx}[p y] = Pr{let x ← mx}[p (f x)] := by simp

example (mx : m α) (my : m β) (p : α → Prop) (q : β → Prop) :
    Pr{let x ← mx; let y ← my}[p x ∧ q y] =
      Pr{let x ← mx}[p x] * Pr{let y ← my}[q y] := by simp

example (mx : m α) (my : m β) (p : α → Prop) (q : β → Prop) {bound : ENNReal}
    (h : Pr{let x ← mx}[p x] * Pr{let y ← my}[q y] ≤ bound) :
    Pr{let x ← mx; let y ← my}[p x ∧ q y] ≤ bound := by grind

-- A dependent event may have a constant rate only on the support of a failing prefix.
example [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (mx : m α) (f : α → m β) (p : α → Prop) (q : α → β → Prop) (c : ENNReal)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[q a b] = c) :
    Pr{let a ← mx; let b ← f a}[p a ∧ q a b] = Pr{let a ← mx}[p a] * c :=
  prEvent_bind_and_eq_mul_of_support mx f p q h

example (source : m α) (f : α → m β) (p : β → Prop) :
    Pr{let y ← source >>= f}[p y] ^ 2 ≤
      Pr{let x ← source; let a ← f x; let b ← f x}[p a ∧ p b] :=
  prEvent_bind_sq_le_bind_pair source f p

example (mx : m α) (p q : α → Prop) (hpq : ∀ x, p x → q x) {bound : ENNReal}
    (h : Pr{let x ← mx}[q x] ≤ bound) : Pr{let x ← mx}[p x] ≤ bound := by
  grw [prEvent_mono mx p q hpq, h]

-- Both bounds allow a failing prefix and an event that depends on both draws.
-- The support bound needs only weakly lawful attachment.
example (mx : m α) (f : α → m β) (p : α → β → Prop) (ε : ENNReal)
    (h : ∀ a, Pr{let b ← f a}[p a b] ≤ ε) :
    Pr{let a ← mx; let b ← f a}[p a b] ≤ ε :=
  prEvent_bind_le h

example [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (mx : m α) (f : α → m β) (p : α → β → Prop) (ε : ENNReal)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[p a b] ≤ ε) :
    Pr{let a ← mx; let b ← f a}[p a b] ≤ ε :=
  prEvent_bind_le_of_support h

example [Fintype γ] (mx : m (Option α)) (select : α → Option γ) :
    ∑ k : γ, Pr{let r ← mx}[r.map select = some (some k)] ≤ Pr{let r ← mx}[r.isSome] :=
  sum_prEvent_option_map_eq_some_le_isSome mx select

end monad

-- The only check that the conditional-square bound `Kernel.comp_apply_sq_le_prod_comp_apply`
-- applies to a subprobability measure and a bare kernel, with no monad around them.
example {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsSFiniteKernel κ] (μ : Measure α) [IsSubprobabilityMeasure μ]
    {s : Set β} (hs : MeasurableSet s) :
    ((κ ∘ₘ μ) s) ^ 2 ≤ ((κ ×ₖ κ) ∘ₘ μ) (s ×ˢ s) :=
  Kernel.comp_apply_sq_le_prod_comp_apply κ μ hs

-- At any spec with an `AnswerMeasure`, `simp` and `grind` identify the answer marginal of a
-- completed occurrence or of a fork with the query's answer measure, and the marginal's
-- probability mass is inferred. This fails if those `simp ↓` or `grind norm` rules, or that
-- instance, are lost. The guarded collision bound is the only check that
-- `prEvent_focusCollision_fork_le` needs no measurable space on answers.
section fork

variable {ι : Type} {spec : OracleSpec ι} {α : Type}
  [AnswerMeasure spec] {main : OracleComp spec α} {i : ι} {n : Nat}

example (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n)
    {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun completion ↦ completion.answer) <$>
      OracleComp.Cursor.completeOccurrence occurrence] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by simp

example (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) (p : spec.Range i → Prop) :
    Pr{let completion ← OracleComp.Cursor.completeOccurrence occurrence}[p completion.answer] =
      Pr{let answer ← (query i : OracleComp spec (spec.Range i))}[p answer] := by simp

example (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) (p : spec.Range i → Prop)
    {bound : ENNReal}
    (h : Pr{let answer ← (query i : OracleComp spec (spec.Range i))}[p answer] ≤ bound) :
    Pr{let completion ← OracleComp.Cursor.completeOccurrence occurrence}[p completion.answer] ≤
      bound := by grind

example (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n)
    {_ : MeasurableSpace (spec.Range i)} :
    IsProbabilityMeasure 𝒟[(fun completion ↦ completion.answer) <$>
      OracleComp.Cursor.completeOccurrence occurrence] := inferInstance

example {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n)
    {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun view ↦ view.secondAnswer) <$> OracleComp.ofFreeM located.fork] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by simp

example {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) {bound : ENNReal}
    (h : AnswerMeasure.toMeasure (spec := spec) i {located.completion.answer} ≤ bound) :
    Pr{let view ← OracleComp.ofFreeM located.fork}[view.firstAnswer = view.secondAnswer] ≤
      bound := by grind

example {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) (accept : α → Prop) :
    Pr{let view ← OracleComp.ofFreeM located.fork}[view.firstAnswer = view.secondAnswer ∧
      accept (PFunctor.FreeM.output main view.firstPath)] ≤
      AnswerMeasure.toMeasure (spec := spec) i {located.completion.answer} :=
  OracleComp.prEvent_focusCollision_fork_le located accept

end fork

example {ι : Type} {spec : OracleSpec ι} {α : Type}
    [UniformAnswerMeasure spec] {main : OracleComp spec α} {i : ι} [Fintype (spec.Range i)]
    {n : Nat} {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) (accept : α → Prop) :
    Pr{let view ← OracleComp.ofFreeM located.fork}[view.firstAnswer = view.secondAnswer ∧
      accept (PFunctor.FreeM.output main view.firstPath)] ≤
      (Fintype.card (spec.Range i) : ENNReal)⁻¹ :=
  OracleComp.prEvent_focusCollision_fork_le_of_uniform located accept

end VCVioTest.ProbabilityBounds
