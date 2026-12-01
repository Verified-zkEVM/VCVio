/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

module
public import VCVio.OracleComp.StatefulOracle.Stages
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Lazy sampling and eager tables

With an empty side interface, a lazy cache has the law of a uniformly sampled complete table.
An equivalence of keys and an equivalence of answer types at each key transport the table law.
-/

public section

namespace StatefulOracle

open OracleComp OracleSpec MeasureTheory

variable {ι κ α : Type} {spec : OracleSpec ι} {source : OracleSpec κ}

/-- Read a source table at the corresponding key and decode the answer. -/
@[expose, simps] def transportTable (key : spec.Domain ≃ source.Domain)
    (answer : ∀ q, spec.Range q ≃ source.Range (key q))
    (table : QueryImpl source Id) : QueryImpl spec Id :=
  ⟨fun q => (answer q).symm (table (key q))⟩

private def tableEquiv (key : spec.Domain ≃ source.Domain)
    (answer : ∀ q, spec.Range q ≃ source.Range (key q)) :
    QueryImpl source Id ≃ ((q : ι) → spec.Range q) :=
  (⟨fun t => t.toFun, QueryImpl.ofFn, fun t => by cases t; rfl, fun _ => rfl⟩ :
    QueryImpl source Id ≃ ((q : κ) → source.Range q)).trans (key.piCongr answer).symm

/-- Forward private coins while answering keyed queries from a fixed table. -/
@[expose] def fixedTableImpl (table : QueryImpl spec Id) :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + spec)) ProbComp :=
  unifSpec.passthrough + ((⟨fun q => nomatch q⟩ : QueryImpl []ₒ ProbComp) +
    table.liftTarget ProbComp)

@[simps -isSimp] private def dropEmpty :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + spec)) (OracleComp (unifSpec + spec)) :=
  ⟨fun
    | .inl q => liftM ((unifSpec + spec).query (.inl q))
    | .inr (.inl q) => nomatch q
    | .inr (.inr q) => liftM ((unifSpec + spec).query (.inr q))⟩

private theorem experiment_eq_rom [DecidableEq ι] [∀ q, SampleableType (spec.Range q)]
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    experiment (StatefulOracle.empty.prod (.cached spec)) program =
      (simulateQ spec.romImpl (simulateQ dropEmpty program)).run' ∅ := by
  unfold experiment StatefulOracle.runGame
  simp only [StatefulOracle.prod, StatefulOracle.empty, StatefulOracle.ofStateless,
    StatefulOracle.cached,
    pure_bind]
  let base : QueryImpl (unifSpec + ([]ₒ + spec)) (StateT spec.QueryCache ProbComp) :=
    ⟨fun
      | .inl q => spec.romImpl (.inl q)
      | .inr (.inl q) => nomatch q
      | .inr (.inr q) => spec.romImpl (.inr q)⟩
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := base)]
  · unfold StatefulOracle.runStage
    apply run'_simulateQ_eq_of_query_map_eq _ base Prod.snd
    rintro (q | q | q) ⟨st, cache⟩
    · simp [base, unifFwdImpl, QueryImpl.liftTarget, Prod.map]
    · exact q.elim
    · simp [base, OracleSpec.romImpl, QueryImpl.parallelStateT_apply, Prod.map]
  · rintro (q | q | q)
    · exact simulateQ_spec_query spec.romImpl (.inl q)
    · exact q.elim
    · exact simulateQ_spec_query spec.romImpl (.inr q)

private theorem simulateQ_transport_dropEmpty (table : QueryImpl spec Id)
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    simulateQ (unifFwdAnswerImpl table) (simulateQ dropEmpty program) =
      simulateQ (fixedTableImpl table) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q)
  · exact simulateQ_spec_query (unifFwdAnswerImpl table) (.inl q)
  · exact q.elim
  · exact simulateQ_spec_query (unifFwdAnswerImpl table) (.inr q)

/-- The initializer has uniform law on the full table with its discrete measurable structure. -/
abbrev HasUniformTableLaw (init : ProbComp (QueryImpl source Id)) : Prop :=
  let : MeasurableSpace (QueryImpl source Id) := ⊤
  𝒟[init] = ProbabilityTheory.uniformOn Set.univ

/-- The standard uniform sampler satisfies the initializer hypothesis. -/
theorem hasUniformTableLaw_selectElem (sampler : SampleableType (QueryImpl source Id)) :
    HasUniformTableLaw sampler.selectElem := by
  let : MeasurableSpace (QueryImpl source Id) := ⊤
  exact sampler.evalDist_selectElem_eq_uniform

/-- Mapping a uniform draw bijectively onto the table type gives a uniform initializer. -/
theorem hasUniformTableLaw_map {β : Type} [SampleableType β]
    (e : β ≃ QueryImpl source Id) : HasUniformTableLaw (e <$> ($ᵗ β)) :=
  hasUniformTableLaw_selectElem (SampleableType.ofEquiv e)

/-- Compare lazy keyed sampling with an eager uniform table on the corresponding source keys.
Both experiments forward the program’s private draws. -/
theorem experiment_empty_cached_evalDistEq_eager [DecidableEq ι] [Finite ι]
    [∀ q, SampleableType (spec.Range q)]
    (init : ProbComp (QueryImpl source Id)) (hInit : HasUniformTableLaw init)
    (key : spec.Domain ≃ source.Domain)
    (answer : ∀ q, spec.Range q ≃ source.Range (key q))
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    experiment (StatefulOracle.empty.prod (.cached spec)) program =ᵈ
      (init >>= fun table =>
        simulateQ (fixedTableImpl (transportTable key answer table)) program) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ q, Fintype (spec.Range q) := fun q => Fintype.ofFinite (spec.Range q)
  let : Nonempty ((q : ι) → spec.Range q) := ⟨fun q => Classical.arbitrary (spec.Range q)⟩
  let : SampleableType ((q : ι) → spec.Range q) := SampleableType.ofFintype _
  let : MeasurableSpace α := ⊤
  have hEager : experiment (StatefulOracle.empty.prod (.cached spec)) program =ᵈ
      ($ᵗ ((q : ι) → spec.Range q) >>= fun g =>
        simulateQ (fixedTableImpl (QueryImpl.ofFn g)) program) := by
    apply EvalDistEq.of_evalDist_eq
    rw [experiment_eq_rom, evalDist_simulateQ_romImpl_run'_eq_completeTable]
    simp only [completeTable_empty, simulateQ_transport_dropEmpty]
  let run (g : (q : ι) → spec.Range q) :=
    simulateQ (fixedTableImpl (QueryImpl.ofFn g)) program
  let : MeasurableSpace (QueryImpl source Id) := ⊤
  let : MeasurableSpace ((q : ι) → spec.Range q) := ⊤
  have hLegacy : tableEquiv key answer <$> init =ᵈ
      ($ᵗ ((q : ι) → spec.Range q) : ProbComp _) := by
    apply EvalDistEq.of_evalDist_eq
    rw [evalDist_map_of_discrete, show 𝒟[init] = _ from hInit,
      SampleableType.evalDist_uniformSample]
    exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete
      (tableEquiv key answer).bijective
  refine hEager.trans ?_
  have hLegacyBind := hLegacy.bind_left run
  rw [bind_map_left] at hLegacyBind
  exact hLegacyBind.symm

end StatefulOracle
