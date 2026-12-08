/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.OracleComp.ProbComp
public import VCVio.EvalDist.Defs.Measure.FinRatPMF
public import VCVioTest.MeasureSemantics
public import VCVio.EvalDist.Inequalities
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import PolyFun.PFunctor.Free.Measure.Path
public import PolyFun.Control.Monad.Measure.ExceptT
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Computation probability notation canaries

These examples exercise the same `Pr{...}[...]` syntax with a finite computation and a continuous
oracle interpreted only by measures, and the failure mass of an optional computation over that
oracle.
-/

public section

open MeasureTheory ProbabilityTheory OracleComp PFunctor ProbComp
open scoped ENNReal

namespace VCVioTest.ProbabilityNotation

/-! On finite computations `simp` and `grind` close the uniform event, a constant map's mass and
the expectation shift of a natural-valued map with no measurable space on the payload, and
`FinRatPMF` events reduce to `prob`. These fail if `prEvent_uniformSample`, `evalDist_map_const`
or `lintegral_evalDist_map_add_nat` leaves those sets. The fair coin's masses are computed from
its definition, so a biased coin fails. -/

example {α : Type} [SampleableType α] [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ α}[p x] = (Finset.univ.filter p).card / (Fintype.card α : ENNReal) := by
  simp

example {α : Type} [SampleableType α] [Fintype α]
    (p : α → Prop) [DecidablePred p] {bound : ENNReal}
    (h : (Finset.univ.filter p).card / (Fintype.card α : ENNReal) ≤ bound) :
    Pr{let x ← $ᵗ α}[p x] ≤ bound := by grind

example {α : Type} (mx : ProbComp α) (b : Bool) :
    𝒟[(fun _ ↦ b) <$> mx] {b} = 1 := by simp

example {α : Type} (mx : ProbComp α) (f : α → ℕ) (c : ℕ) :
    (∫⁻ n, (n : ENNReal) ∂𝒟[(fun x ↦ f x + c) <$> mx]) =
      (∫⁻ n, (n : ENNReal) ∂𝒟[f <$> mx]) + c := by simp

example {α : Type} (mx : ProbComp α) (f : α → ℕ) (c : ℕ) :
    (∫⁻ n, (n : ENNReal) ∂𝒟[Nat.add c <$> (f <$> mx)]) =
      (∫⁻ n, (n : ENNReal) ∂𝒟[f <$> mx]) + c := by grind [measure_univ, mul_one]

example (mx : FinRatPMF.Raw Bool) :
    Pr{let b ← mx}[b] = ((mx.prob true : NNReal) : ENNReal) := by
  rw [prEvent_eq_evalDist_of_discrete]
  simp

example : FinRatPMF.Raw.coin.prob true = 1 / 2 ∧ FinRatPMF.Raw.coin.prob false = 1 / 2 := by
  decide +kernel

-- The control for the coin: the same evaluation tells a biased coin's mass from one half.
example : (FinRatPMF.Raw.bernoulli 0 zero_le_one).prob true ≠ 1 / 2 := by
  decide +kernel

-- The only checks that `IsProbabilityMeasure` is found for the path measure and the query-count
-- measure of a `ProbComp`.
example (mx : ProbComp ℝ) [MeasurableSpace (FreeM.Path mx)] :
    IsProbabilityMeasure (FreeM.pathMeasure mx) := inferInstance

example (mx : ProbComp ℝ) : IsProbabilityMeasure (FreeM.queryCountMeasure mx) := inferInstance

/-! At the continuous Gaussian oracle, optional failure has output measure zero, an event computes
through the measure denotation to the Gaussian's mass, and the marginalized Jensen forking bound
applies to a real-valued output. These fail if failure gains mass, if `Pr{…}` stops reaching
`FreeM.denote`, or if the bound comes to need a discrete output. -/

-- The only check that a single query to the Gaussian oracle has a probability measure as its law.
open VCVioTest.MeasureSemantics in
example : IsProbabilityMeasure 𝒟[(FreeM.lift PUnit.unit : FreeM gaussSpec ℝ)] :=
  FreeM.isProbabilityMeasure_evalDist_lift (P := gaussSpec) _

open VCVioTest.MeasureSemantics in
example : 𝒟[(failure : OptionT (FreeM gaussSpec) ℝ)] = 0 := by simp

open VCVioTest.MeasureSemantics in
example :
    Pr{let x ← (FreeM.lift PUnit.unit : FreeM gaussSpec ℝ)}[x > 0] =
      gaussianReal 0 1 {x | x > 0} := by
  rw [prEvent_def, map_eq_bind_pure_comp, Function.comp_def,
    FreeM.evalDist_lift_bind_pure (P := gaussSpec) _ _ (by fun_prop),
    FreeM.evalDist_eq_denote (P := gaussSpec), denote_gauss_lift,
    Measure.map_apply (by fun_prop) (measurableSet_singleton True)]
  simp

open VCVioTest.MeasureSemantics in
example (acc B : ℝ → ENNReal) (q hinv : ENNReal) (hacc : Measurable acc)
    (hle : ∀ x, acc x ≤ 1) (hper : ∀ x, acc x * (acc x / q - hinv) ≤ B x) :
    let mx := (FreeM.lift PUnit.unit : FreeM gaussSpec ℝ)
    (∫⁻ x, acc x ∂𝒟[mx]) * ((∫⁻ x, acc x ∂𝒟[mx]) / q - hinv) ≤ ∫⁻ x, B x ∂𝒟[mx] :=
  OracleComp.EvalDist.marginalized_jensen_forking_bound _ acc B q hinv hacc.aemeasurable
    (Filter.Eventually.of_forall hle) (Filter.Eventually.of_forall hper)

/-! Computations equal in distribution on an unmeasured payload have equal output measures after
real-valued continuations. -/

example {α : Type} (mx my : ProbComp α) (h : mx =ᵈ my) (f : α → ProbComp ℝ) :
    𝒟[mx >>= f] = 𝒟[my >>= f] :=
  (h.bind_left f).evalDist_eq

example {α : Type} (mx my : ProbComp α) (h : mx =ᵈ my) (f : α → ℝ) :
    𝒟[f <$> mx] = 𝒟[f <$> my] :=
  (h.map f).evalDist_eq

/-! Equality in distribution compares computations in different monads and chains in `calc`. -/

example {α : Type} {mx my : ProbComp α} {mz : Option α} (h₁ : mx =ᵈ my) (h₂ : my =ᵈ mz) :
    mx =ᵈ mz :=
  calc mx =ᵈ my := h₁
    _ =ᵈ mz := h₂

/-! ### Event notation

`Pr{…}[…]` elaborates an ordinary `do` sequence to `prEvent` in the form `simp` maintains, and
goals display its draws as `let` statements. -/

section eventNotation

variable (mx : ProbComp Bool) (my : Bool → ProbComp ℕ) (mz : ProbComp ℕ)

example : Pr{let x ← mx}[x = true] = prEvent ((fun x => x = true) <$> mx) := rfl
example : Pr{let x ← mx}[x] = prEvent ((fun x => x = true) <$> mx) := rfl
example : Pr{let x ← mx; let y ← my x}[y = 3 ∧ x] =
    prEvent (mx >>= fun x => (fun y => y = 3 ∧ x = true) <$> my x) := rfl
example : Pr{let x : Bool ← mx}[x] = Pr{let x ← mx}[x = true] := rfl
example : Pr{{let x ← mx}}[x] = Pr{let x ← mx}[x] := rfl
example : Pr{
    let x ← mz
    let y := x + 1}[y = 3] = prEvent ((fun x => x + 1 = 3) <$> mz) := rfl

/-- A draw whose action continues on the following lines is laid out as in a `do` block, or its
action is parenthesized. -/
example (f : ℕ → ℕ → ProbComp ℕ) : Pr{
    let x ← f
      1 2
    let y ← f x
      x}[x = y] = Pr{let x ← f 1 2; let y ← f x x}[x = y] := rfl
example (f : ℕ → ℕ → ProbComp ℕ) : Pr{let x ← (f
    1 2)}[x = 1] = Pr{let x ← f 1 2}[x = 1] := rfl

/-- The braces take any `do` sequence, and the event may mention all its bindings: pure `let`s,
nested actions, branches and `match` on the right of a draw, and `let mut` with loops. -/
example (f : ℕ → ℕ → ProbComp ℕ) :
    Pr{let z ← f (← mz) (← mz)}[z = 0] = Pr{let a ← mz; let b ← mz; let z ← f a b}[z = 0] := rfl
example (m₁ m₂ : ProbComp ℕ) (mo : ProbComp (Option ℕ)) :
    Pr{let b ← $ᵗ Bool; let x ← if b then m₁ else m₂}[x = 3] ≤ 1 ∧
      Pr{let o ← mo; let x ← match o with | some a => pure a | none => mz}[x = 1] ≤ 1 :=
  ⟨by simp, by simp⟩
example (g : ℕ → ProbComp ℕ) :
    Pr{let mut s := 0; for i in [1, 2, 3] do s := s + (← g i)}[s = 3] ≤ 1 := by simp

/-! Goals display the draws as `let` statements on one line when they fit; an eta-reduced final
selector is applied to a name no draw binds. -/

/-- info: Pr{let x ← mx; let y ← my x}[y = 3 ∧ x = true] : ℝ≥0∞ -/
#guard_msgs in
#check Pr{let x ← mx; let y ← my x}[y = 3 ∧ x]

variable (q : ℕ → Prop) in
/-- info: Pr{let x ← mx; let y ← my x}[q y] : ℝ≥0∞ -/
#guard_msgs in
#check Pr{let x ← mx; let y ← my x}[q y]

/-- info: Pr{let x ← mz}[x = 3] : ℝ≥0∞ -/
#guard_msgs in
#check Pr{let x ← mz}[x = 3]

variable (S : Set ℕ) in
/-- info: Pr{let x ← mx; let y ← my x}[y ∈ S] : ℝ≥0∞ -/
#guard_msgs in
#check Pr{let x ← mx; let y ← my x}[y ∈ S]

/-- info: prFail mz : ℝ≥0∞ -/
#guard_msgs in
#check prFail mz

/-- `simp` keeps the notation in normal form and applies laws keyed on the head constant. -/
example (p : ℕ → Prop) (h : Pr{let x ← mz}[p x] = 0) : Pr{let x ← mz}[p x] = 0 := by
  fail_if_success simp only [bind_pure_comp] at h
  exact h

example (a : ℕ) : Pr{let x ← (pure a : ProbComp ℕ)}[x = a] = 1 := by simp

/-- A derived uniform program is closed by the uniform law after `simp` merges its maps. -/
example : Pr{let x ← (not <$> ($ᵗ Bool : ProbComp Bool))}[x = true] = 2⁻¹ := by
  simp [SampleableType.prEvent_uniformSample, Finset.filter_insert, Finset.filter_singleton]

/-- A final destructuring draw ends the event in a map, whether its action is a term or a nested
`do` block. -/
example (mp : ProbComp (ℕ × ℕ)) (init : ProbComp ℕ) (f : ℕ → ProbComp (ℕ × ℕ)) :
    Pr{let ⟨a, b⟩ ← mp}[a = b] = prEvent ((fun z => match z with | (a, b) => a = b) <$> mp) ∧
      Pr{let ⟨a, b⟩ ← do f (← init)}[a = b] =
        prEvent ((fun z => match z with | (a, b) => a = b) <$> (init >>= f)) :=
  ⟨rfl, rfl⟩

/-- Goals display in the draw form. -/
example : Pr{let x ← mx; let y ← my x}[y = 3 ∧ x] = Pr{let x ← mx; let y ← my x}[y = 3 ∧ x] := by
  guard_target =ₛ Pr{let x ← mx; let y ← my x}[y = 3 ∧ x] = Pr{let x ← mx; let y ← my x}[y = 3 ∧ x]
  rfl

end eventNotation

end VCVioTest.ProbabilityNotation
