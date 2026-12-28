/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.EvalDist
public import PolyFun.PFunctor.Free.Measure.Support
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.OracleComp.OracleComp
import ToCslib.Probability.UniformOn

/-!
# Answer measures for oracle specifications

An oracle computation `oa : OracleComp spec α` only says which queries it makes. This file gives
it a distribution. An instance `OracleSpec.AnswerMeasure spec` assigns to each oracle input `t` a
probability measure on the answers `spec.Range t`, the answer measure of `t`. The output measure
`𝒟[oa]` is the distribution of the result of `oa` when each query `t` is answered by a fresh
draw from the answer measure of `t`, even when `t` was queried before. Every output measure has
total mass one: `OracleComp` cannot fail, and every answer measure is a probability measure.

`OracleSpec.UniformAnswerMeasure spec` is the case in which every answer measure is uniform.
Uniformity forces each answer type to be finite and nonempty, and the class carries no separate
finiteness data. Answer measures are chosen explicitly for each specification: finiteness of the
answer types alone does not provide them. `unifSpec` and `coinSpec` have uniform instances, and
the one for `unifSpec` gives the output measures of `ProbComp = OracleComp unifSpec`.

## Main definitions

* `OracleSpec.AnswerMeasure spec`: a probability measure on the answers of each oracle input.
* `OracleSpec.AnswerMeasure.toMeasure t`: the answer measure of the input `t`.
* `OracleSpec.UniformAnswerMeasure spec`: answer measures that are all uniform.
* `OracleSpec.AnswerMeasure.IsUniformAt spec t`: the answer measure of the one input `t` is
  uniform.
* `OracleSpec.UniformAnswerMeasure.ofFiniteNonempty spec`: the uniform answer measures of a
  specification whose answer types are finite and nonempty.
* `OracleComp.instEvalDistSemantics`: the output measure `𝒟[oa]` of an oracle computation under
  the answer measures.

## Main statements

* `OracleComp.evalDist_query`: the output measure of `query t` is the answer measure of `t`.
* `OracleComp.evalDist_query_uniform`: under uniform answer measures, `query t` is uniform on
  `spec.Range t`.
* `OracleSpec.UniformAnswerMeasure.toMeasure_singleton`: under uniform answer measures, each
  answer to `t` has probability `1 / Fintype.card (spec.Range t)`.
* `OracleComp.evalDist_apply_univ_eq_one`: every output measure has total mass one.

## Implementation notes

Answer types carry the discrete σ-algebra `⊤`. An answer measure is then determined by the
probabilities of single answers, and statements need no measurable-space argument on answer
types. The lemmas about `query t` hold for any measurable structure on `spec.Range t`: they
restrict (`Measure.trim`) the answer measure to that structure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

namespace OracleSpec

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- A probability measure on the answers to each query of an oracle specification. With an
instance in scope, `𝒟[oa]` is the output distribution of `oa : OracleComp spec α` when each
query `t` is answered by a draw from `AnswerMeasure.toMeasure t`.

Oracle answers carry the discrete measurable structure, so a chosen measure is determined by the
mass of single answers and no measurable-space arguments appear on answer types. Answer types
with another measurable structure are modeled by `PFunctor.AnswerMeasure` on the underlying
polynomial functor. -/
abbrev AnswerMeasure (spec : OracleSpec.{u, v} ι) :=
  @PFunctor.AnswerMeasure spec.toPFunctor fun _ ↦ ⊤

namespace AnswerMeasure

/-- The probability measure assigned to the answer of query `t`. -/
abbrev toMeasure [AnswerMeasure spec] (t : spec.Domain) : @Measure (spec.Range t) ⊤ :=
  @PFunctor.AnswerMeasure.toMeasure spec.toPFunctor (fun _ ↦ ⊤) _ t

/-- Each answer measure is a probability measure. This restates the polynomial-functor instance at
the oracle API, whose answer types are `spec.Range t` rather than `spec.toPFunctor.B t`, so that
instance search finds it for oracle goals. -/
instance isProbabilityMeasure_toMeasure [AnswerMeasure spec] (t : spec.Domain) :
    @IsProbabilityMeasure (spec.Range t) ⊤ (toMeasure t) :=
  @PFunctor.AnswerMeasure.isProbabilityMeasure spec.toPFunctor (fun _ ↦ ⊤) _ t

end AnswerMeasure

/-- Answer measures for `spec` and `spec'` give answer measures for `spec + spec'`: a query to
either side is answered by the answer measure of that side. -/
@[reducible]
noncomputable instance AnswerMeasure.add {ι' : Type*} (spec' : OracleSpec.{_, v} ι')
    [AnswerMeasure spec] [AnswerMeasure spec'] : AnswerMeasure (spec + spec') :=
  @PFunctor.AnswerMeasure.mk (spec + spec').toPFunctor (fun _ ↦ ⊤)
    (fun
      | .inl t => AnswerMeasure.toMeasure t
      | .inr t => AnswerMeasure.toMeasure t)
    (fun
      | .inl t => AnswerMeasure.isProbabilityMeasure_toMeasure t
      | .inr t => AnswerMeasure.isProbabilityMeasure_toMeasure t)

/-- Answer measures that are all uniform: the answer to each query `t` is a uniform draw from
`spec.Range t`.

It adds to `AnswerMeasure spec` the law that each answer measure is the uniform measure on its
answer type, and carries no finiteness or inhabitedness data. `uniformOn Set.univ` is a
probability measure exactly on a finite, nonempty type, and each answer measure is a probability
measure (`OracleSpec.AnswerMeasure.isProbabilityMeasure_toMeasure`). From these,
`UniformAnswerMeasure.finite_range` and `UniformAnswerMeasure.nonempty_range` recover both facts.
Statements about cardinalities take `[Fintype (spec.Range t)]` for the queries they mention. -/
class UniformAnswerMeasure (spec : OracleSpec.{u, v} ι) extends AnswerMeasure spec where
  /-- Each query uses the uniform probability measure on its answer type. -/
  toMeasure_eq_uniform : ∀ t, toMeasure t = @uniformOn (spec.Range t) ⊤ Set.univ

attribute [simp] UniformAnswerMeasure.toMeasure_eq_uniform

/-- The answer measure exposed by the oracle API is uniform for a uniform specification. -/
theorem AnswerMeasure.toMeasure_eq_uniformOn [UniformAnswerMeasure spec] (t : spec.Domain) :
    toMeasure t = @uniformOn (spec.Range t) ⊤ Set.univ :=
  UniformAnswerMeasure.toMeasure_eq_uniform t

/-- The answer measure of query `t` is the uniform measure on its answer type. Statements that
sample uniformly at one query assume this instead of `UniformAnswerMeasure`, which provides it at
every query. -/
class AnswerMeasure.IsUniformAt (spec : OracleSpec.{u, v} ι) [AnswerMeasure spec]
    (t : spec.Domain) : Prop where
  /-- The answer measure of query `t` is uniform. -/
  toMeasure_eq_uniformOn : AnswerMeasure.toMeasure t = @uniformOn (spec.Range t) ⊤ Set.univ

/-- A uniform answer measure on a finite type gives each answer the inverse cardinality. -/
theorem AnswerMeasure.IsUniformAt.toMeasure_singleton
    [AnswerMeasure spec] (i : spec.Domain)
    [AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)] (b : spec.Range i) :
    AnswerMeasure.toMeasure (spec := spec) i {b} =
      (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (spec.Range i) := ⊤
  have : Nonempty (spec.Range i) := ⟨b⟩
  rw [AnswerMeasure.IsUniformAt.toMeasure_eq_uniformOn,
    ProbabilityTheory.uniformOn_univ_apply_singleton]

/-- A uniform specification is uniform at each query. -/
instance UniformAnswerMeasure.isUniformAt [UniformAnswerMeasure spec] (t : spec.Domain) :
    AnswerMeasure.IsUniformAt spec t :=
  ⟨AnswerMeasure.toMeasure_eq_uniformOn t⟩

/-- The uniform answer measures of an oracle specification whose answer types are finite and
nonempty. It is a `def`, not an instance: answer measures are chosen explicitly for each
specification, not inferred from finiteness. -/
@[expose, reducible]
noncomputable def UniformAnswerMeasure.ofFiniteNonempty (spec : OracleSpec.{u, v} ι)
    [∀ t, Finite (spec.Range t)] [∀ t, Nonempty (spec.Range t)] : UniformAnswerMeasure spec where
  toMeasure _ := @uniformOn _ ⊤ Set.univ
  isProbabilityMeasure t :=
    letI : MeasurableSpace (spec.Range t) := ⊤
    inferInstance
  toMeasure_eq_uniform _ := rfl

/-- The uniform answer measures of `unifSpec`: the query `n` returns a uniform element of
`Fin (n + 1)`. This instance gives the output measures of `ProbComp` computations. -/
@[reducible]
noncomputable def UniformAnswerMeasure.unifSpec : UniformAnswerMeasure _root_.unifSpec :=
  ofFiniteNonempty _

/-- The uniform answer measure of `coinSpec`: each query is a fair coin flip. -/
@[reducible]
noncomputable def UniformAnswerMeasure.coinSpec : UniformAnswerMeasure _root_.coinSpec :=
  ofFiniteNonempty _

attribute [instance] UniformAnswerMeasure.unifSpec UniformAnswerMeasure.coinSpec

namespace UniformAnswerMeasure

variable [UniformAnswerMeasure spec]

/-- A uniform answer measure is a probability measure only on a finite answer type.

Not an instance: for a generic `spec` its conclusion `Finite (spec.Range t)` would be a
candidate for every `Finite _` goal. -/
theorem finite_range (t : spec.Domain) : Finite (spec.Range t) := by
  let : MeasurableSpace (spec.Range t) := ⊤
  have h : AnswerMeasure.toMeasure (spec := spec) t Set.univ ≠ 0 := by
    rw [measure_univ]
    exact one_ne_zero
  rw [AnswerMeasure.toMeasure_eq_uniformOn t] at h
  exact Set.finite_univ_iff.mp (finite_of_uniformOn_ne_zero h)

/-- A uniform answer measure is a probability measure only on a nonempty answer type.

Not an instance, for the reason given at `finite_range`. -/
theorem nonempty_range (t : spec.Domain) : Nonempty (spec.Range t) :=
  letI : MeasurableSpace (spec.Range t) := ⊤
  (AnswerMeasure.toMeasure (spec := spec) t).nonempty_of_neZero

/-- Every answer has positive probability under a uniform answer measure. -/
theorem toMeasure_singleton_pos (t : spec.Domain) (u : spec.Range t) :
    0 < AnswerMeasure.toMeasure (spec := spec) t {u} := by
  let : MeasurableSpace (spec.Range t) := ⊤
  have := finite_range t
  rw [AnswerMeasure.toMeasure_eq_uniformOn t]
  refine pos_iff_ne_zero.mpr fun h => ?_
  rw [uniformOn_eq_zero_iff Set.finite_univ] at h
  simp at h

/-- On a finite answer type, each answer has probability the inverse cardinality. -/
theorem toMeasure_singleton (t : spec.Domain) [Fintype (spec.Range t)] (u : spec.Range t) :
    AnswerMeasure.toMeasure (spec := spec) t {u} = (Fintype.card (spec.Range t) : ℝ≥0∞)⁻¹ :=
  AnswerMeasure.IsUniformAt.toMeasure_singleton t u

/-- A uniform answer measure, restricted to any measurable structure on the answers, is the
uniform measure of that structure. -/
theorem trim_toMeasure (t : spec.Domain) {m : MeasurableSpace (spec.Range t)} :
    (AnswerMeasure.toMeasure (spec := spec) t).trim le_top =
      @uniformOn (spec.Range t) m Set.univ := by
  have := finite_range t
  let : Fintype (spec.Range t) := Fintype.ofFinite _
  ext s hs
  rw [trim_measurableSet_eq _ hs, AnswerMeasure.toMeasure_eq_uniformOn t,
    @uniformOn_univ _ ⊤ _ s, uniformOn_univ, Measure.count_apply hs,
    @Measure.count_apply _ ⊤ _ MeasurableSpace.measurableSet_top]

end UniformAnswerMeasure

/-- Uniform answer measures for `spec` and `spec'` give uniform answer measures for
`spec + spec'`. -/
@[reducible]
noncomputable instance UniformAnswerMeasure.add {ι' : Type*} (spec' : OracleSpec.{_, v} ι')
    [UniformAnswerMeasure spec] [UniformAnswerMeasure spec'] :
    UniformAnswerMeasure (spec + spec') where
  toAnswerMeasure := AnswerMeasure.add spec'
  toMeasure_eq_uniform
    | .inl t => AnswerMeasure.toMeasure_eq_uniformOn (spec := spec) t
    | .inr t => AnswerMeasure.toMeasure_eq_uniformOn (spec := spec') t

end OracleSpec

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- The output measure `𝒟[oa]` of an oracle computation: answer each query `t` of `oa` with a
draw from `AnswerMeasure.toMeasure t` and take the distribution of the result. The instance
places results in the universe of the answers, as `OracleComp.{u, v, v}`: PolyFun's instance on
free programs holds at every result universe, and without the pin a statement about
`OracleComp spec α` would leave the answer universe of `spec` free. -/
noncomputable instance (priority := 30) instEvalDistSemantics [OracleSpec.AnswerMeasure spec] :
    EvalDistSemantics (OracleComp.{u, v, v} spec) :=
  letI : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ ⊤
  PFunctor.FreeM.instEvalDistSemanticsFreeM

/-- Oracle computations denote `pure` as a Dirac measure. -/
noncomputable instance (priority := 30) instLawfulPureEvalDistSemantics
    [OracleSpec.AnswerMeasure spec] : LawfulPureEvalDistSemantics (OracleComp.{u, v, v} spec) :=
  letI : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ ⊤
  PFunctor.FreeM.instLawfulPureEvalDistSemanticsFreeM

/-- Over discrete oracle answers, the measure semantics satisfies the Giry monad laws. -/
noncomputable instance (priority := 30) instLawfulEvalDistSemantics
    [OracleSpec.AnswerMeasure spec] : LawfulEvalDistSemantics (OracleComp.{u, v, v} spec) :=
  letI : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ ⊤
  letI : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ inferInstanceAs
    (@DiscreteMeasurableSpace _ ⊤)
  PFunctor.FreeM.instLawfulEvalDistSemanticsFreeM

/-- Over countable oracle answers, every output measure concentrates on the countable set of
possible outputs. -/
instance (priority := 30) instCountableEvalDist [OracleSpec.AnswerMeasure spec]
    [∀ t, Countable (spec.Range t)] : CountableEvalDist (OracleComp.{u, v, v} spec) :=
  letI : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ ⊤
  letI : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ inferInstanceAs
    (@DiscreteMeasurableSpace _ ⊤)
  letI : ∀ a, Countable (spec.toPFunctor.B a) := fun a ↦
    inferInstanceAs (Countable (spec.Range a))
  PFunctor.FreeM.instCountableEvalDistFreeM

/-- The output measure of a lifted primitive query is the answer measure of `t`, restricted to
the measurable structure on the answers. -/
theorem evalDist_liftM_query [OracleSpec.AnswerMeasure spec] (t : spec.Domain)
    {_ : MeasurableSpace (spec.Range t)} :
    𝒟[(liftM (OracleSpec.query t) : OracleComp spec (spec.Range t))] =
      @Measure.trim _ _ ⊤ (OracleSpec.AnswerMeasure.toMeasure t) le_top := by
  exact @PFunctor.FreeM.evalDist_lift_of_le spec.toPFunctor (fun _ ↦ ⊤) _ t _ le_top

/-- The output measure of `query t` is the answer measure of `t`. The answer measure lives on
the discrete σ-algebra `⊤`; the lemma holds for any measurable structure on `spec.Range t` and
restricts (`Measure.trim`) the answer measure to it. -/
theorem evalDist_query [OracleSpec.AnswerMeasure spec] (t : spec.Domain)
    {_ : MeasurableSpace (spec.Range t)} :
    𝒟[(query t : OracleComp spec (spec.Range t))] =
      @Measure.trim _ _ ⊤ (OracleSpec.AnswerMeasure.toMeasure t) le_top := by
  rw [HasQuery.instOfMonadLift_query]
  exact evalDist_liftM_query t

/-- A measurable event of a lifted query has its probability under the answer measure. -/
@[simp]
theorem evalDist_liftM_query_apply [OracleSpec.AnswerMeasure spec] (t : spec.Domain)
    {_ : MeasurableSpace (spec.Range t)} {s : Set (spec.Range t)} (hs : MeasurableSet s) :
    𝒟[(liftM (OracleSpec.query t) : OracleComp spec (spec.Range t))] s =
      OracleSpec.AnswerMeasure.toMeasure t s := by
  rw [evalDist_liftM_query, trim_measurableSet_eq _ hs]

/-- Under uniform answer measures, a lifted query is uniform on its answers, in every measurable
structure on them. -/
theorem evalDist_liftM_query_uniform [OracleSpec.UniformAnswerMeasure spec] (t : spec.Domain)
    {_ : MeasurableSpace (spec.Range t)} :
    𝒟[(liftM (OracleSpec.query t) : OracleComp spec (spec.Range t))] = uniformOn Set.univ := by
  rw [evalDist_liftM_query]
  exact OracleSpec.UniformAnswerMeasure.trim_toMeasure t

/-- Under uniform answer measures, `query t` is uniform on `spec.Range t`, in every measurable
structure on the answers. -/
theorem evalDist_query_uniform [OracleSpec.UniformAnswerMeasure spec] (t : spec.Domain)
    {_ : MeasurableSpace (spec.Range t)} :
    𝒟[(query t : OracleComp spec (spec.Range t))] = uniformOn Set.univ := by
  rw [HasQuery.instOfMonadLift_query]
  exact evalDist_liftM_query_uniform t

/-- A uniform-selection query on `Fin (n + 1)` has the uniform answer measure. Stated for the
concrete answer type, so it applies where the answer type appears reduced. -/
@[simp]
theorem evalDist_liftM_unifSpec_query (n : ℕ) {_ : MeasurableSpace (Fin (n + 1))} :
    𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : OracleComp unifSpec (Fin (n + 1)))] =
      uniformOn Set.univ :=
  evalDist_liftM_query_uniform n

/-- A fair-coin query has the uniform answer measure on `Bool`. -/
@[simp]
theorem evalDist_liftM_coinSpec_query {_ : MeasurableSpace Bool} :
    𝒟[(liftM (OracleSpec.query (spec := coinSpec) ()) : OracleComp coinSpec Bool)] =
      uniformOn Set.univ :=
  evalDist_liftM_query_uniform ()

/-- Every oracle computation has total output mass one under answer measures: `OracleComp`
cannot fail, and each answer is drawn from a probability measure. -/
theorem evalDist_apply_univ_eq_one
    [OracleSpec.AnswerMeasure spec] {α : Type v} [MeasurableSpace α]
    (mx : OracleComp spec α) : 𝒟[mx] Set.univ = 1 := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ ↦ ⊤
  change (PFunctor.FreeM.denote mx) Set.univ = 1
  exact (PFunctor.FreeM.isProbabilityMeasure_denote mx).measure_univ

/-- Running `mx` and discarding its result leaves the output measure of `my` unchanged, since
`mx` has total mass one. The discarded result type needs no measurable-space instance. -/
@[simp]
theorem evalDist_bind_const
    [OracleSpec.AnswerMeasure spec] {α β : Type v} [MeasurableSpace β]
    (mx : OracleComp spec α) (my : OracleComp spec β) :
    𝒟[mx >>= fun _ => my] = 𝒟[my] := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t next ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, evalDist_bind_of_discrete]
    simp_rw [ih]
    rw [Measure.bind_const, evalDist_apply_univ_eq_one, one_smul]

/-- Mapping an oracle computation to the constant `b` gives the Dirac measure at `b`, since
the computation has total mass one. The discarded result type needs no measurable-space
instance. -/
@[simp]
theorem evalDist_map_const
    [OracleSpec.AnswerMeasure spec] {α β : Type v} [MeasurableSpace β]
    (mx : OracleComp spec α) (b : β) :
    𝒟[(fun _ : α ↦ b) <$> mx] = Measure.dirac b := by
  rw [map_eq_bind_pure_comp]
  simp only [Function.comp_def, evalDist_bind_const, evalDist_pure]

end OracleComp
