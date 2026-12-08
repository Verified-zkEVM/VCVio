/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.GenerateSeed

/-!
# Eager Random Oracle

This file defines `eagerRandomOracle`, an oracle that answers queries from answers sampled before
the run. Its state is a seed of type `QuerySeed spec`, which holds a list of answers for each
input. On a query at `t`, it returns the first answer in the list at `t` and removes it from the
list. When that list is empty, it samples a fresh answer with `$ᵗ spec.Range t` and leaves the seed
unchanged. Two queries at the same input use different seed values and get independent answers.
The lazy random oracle `OracleSpec.randomOracle` instead answers every query at the same input
with the same answer.

`OracleComp.generateSeed spec qc js` samples the seed up front: `qc j` independent uniform answers
for each input `j` in the list `js`. Run against such a seed, the eager random oracle has the
output distribution `𝒟[oa]` of the computation itself under the answer measures of
`OracleSpec.UniformAnswerMeasure`, in which each query gets an independent uniform answer. The
equivalence of the lazy random oracle with an answer table sampled up front is in
`RandomOracle/EagerTable.lean` and `RandomOracle/DependentTable.lean`.

## Main definitions

* `eagerRandomOracle`: answers each query with the next seed value at its input, and with a fresh
  uniform sample when the seed has none left.

## Main statements

* `eagerRandomOracle.evalDist_simulateQ_run'_empty`: from the empty seed, the eager random oracle
  has the output distribution `𝒟[oa]`.
* `eagerRandomOracle_evalDist_generateSeed_bind`: from a seed sampled by `generateSeed`, the
  eager random oracle has the output distribution `𝒟[oa]`.

## Implementation notes

`eagerRandomOracle` is definitionally equal to `uniformSampleImpl.withPregen`, defined in
`QueryTracking/SeededOracle.lean`. It works in `ProbComp`, while `OracleSpec.seededOracle` falls
back to querying the oracle in `OracleComp spec` when the seed is empty.
-/

@[expose] public section

open OracleComp OracleSpec

universe u v w

open scoped OracleSpec.PrimitiveQuery

variable {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}

/-- The eager random oracle: it answers queries from a seed of pre-sampled answers, one list per
input, and samples uniformly when the list at the queried input is empty. On a query `t`:
- If `seed t` is not empty, it returns the head and replaces `seed t` by the tail.
- If `seed t` is empty, it samples `$ᵗ spec.Range t` and leaves the seed unchanged.

Each query uses a different seed value. Two queries at the same input therefore get independent
answers, while `OracleSpec.randomOracle` gives them the same answer.

This is definitionally equal to `uniformSampleImpl.withPregen` (from `SeededOracle.lean`). -/
@[inline, simps] def eagerRandomOracle {ι} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] :
    QueryImpl spec (StateT (QuerySeed spec) ProbComp) where
  toFun t := StateT.mk fun seed =>
    match seed t with
    | u :: us => pure (u, seed.update t us)
    | [] => (·, seed) <$> ($ᵗ spec.Range t)

namespace eagerRandomOracle

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]

lemma apply_eq (t : spec₀.Domain) :
    (eagerRandomOracle (spec := spec₀)) t = StateT.mk fun seed =>
      match seed t with
      | u :: us => pure (u, seed.update t us)
      | [] => (·, seed) <$> ($ᵗ spec₀.Range t) := rfl

/-- A seeded eager query consumes the head value through `QuerySeed.update`. -/
lemma run_cons {t : spec₀.Domain} {seed : QuerySeed spec₀} {u : spec₀.Range t}
    {us : List (spec₀.Range t)} (h : seed t = u :: us) :
    (eagerRandomOracle t).run seed = pure (u, seed.update t us) := by
  rw [apply_eq, StateT.run_mk, h]

/-- An eager query with no seed value samples uniformly and preserves the seed. -/
lemma run_nil {t : spec₀.Domain} {seed : QuerySeed spec₀} (h : seed t = []) :
    (eagerRandomOracle t).run seed = (·, seed) <$> ($ᵗ spec₀.Range t) := by
  rw [apply_eq, StateT.run_mk, h]

variable [OracleSpec.UniformAnswerMeasure spec₀]

/-- With an empty seed, the eager random oracle reduces to uniform sampling: every query falls
through to a fresh uniform answer with no state change. -/
theorem evalDist_simulateQ_run'_empty {α : Type} [MeasurableSpace α] (oa : OracleComp spec₀ α) :
    𝒟[(simulateQ (eagerRandomOracle (spec := spec₀)) oa).run' ∅] = 𝒟[oa] := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    let : MeasurableSpace (spec₀.Range t) := ⊤
    rw [simulateQ_bind,
      show simulateQ eagerRandomOracle (liftM (query t)) = eagerRandomOracle t by
        rw [simulateQ_query]; simp [OracleQuery.cont_query, OracleQuery.input_query, id_map]]
    have hsimp : (eagerRandomOracle t >>= fun u =>
        simulateQ eagerRandomOracle (f u)).run' (∅ : QuerySeed spec₀) =
        $ᵗ spec₀.Range t >>= fun u => (simulateQ eagerRandomOracle (f u)).run' ∅ := by
      change Prod.fst <$> ((eagerRandomOracle t).run ∅ >>= fun p =>
          (simulateQ eagerRandomOracle (f p.1)).run p.2) =
        $ᵗ spec₀.Range t >>= fun u => Prod.fst <$> (simulateQ eagerRandomOracle (f u)).run ∅
      simp [eagerRandomOracle_apply]
    rw [hsimp]
    exact evalDist_bind_eq_query_bind_of_uniform t _ SampleableType.evalDist_uniformSample _ f ih

end eagerRandomOracle

/-- Helper: the `run'` of the eager oracle bind reduces to uniform sampling
when `seed t = []`. -/
private lemma eagerRandomOracle_run'_nil {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]
    {α : Type} (t : spec₀.Domain) (f : spec₀.Range t → OracleComp spec₀ α)
    (seed : QuerySeed spec₀) (ht : seed t = []) :
    (eagerRandomOracle t >>= fun u => simulateQ eagerRandomOracle (f u)).run' seed =
    ($ᵗ spec₀.Range t) >>= fun u => (simulateQ eagerRandomOracle (f u)).run' seed := by
  change Prod.fst <$> ((eagerRandomOracle t).run seed >>= fun p =>
      (simulateQ eagerRandomOracle (f p.1)).run p.2) = _
  have h : (eagerRandomOracle (spec := spec₀) t).run seed =
      (fun u => (u, seed)) <$> ($ᵗ spec₀.Range t) := by
    exact eagerRandomOracle.run_nil ht
  rw [h]; simp

/-- Helper: the `run'` of the eager oracle bind consumes the head
when `seed t = u :: us`. -/
private lemma eagerRandomOracle_run'_cons {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]
    {α : Type} (t : spec₀.Domain) (f : spec₀.Range t → OracleComp spec₀ α)
    (seed : QuerySeed spec₀) (u : spec₀.Range t) (us : List (spec₀.Range t))
    (ht : seed t = u :: us) :
    (eagerRandomOracle t >>= fun v => simulateQ eagerRandomOracle (f v)).run' seed =
    (simulateQ eagerRandomOracle (f u)).run' (seed.update t us) := by
  change Prod.fst <$> ((eagerRandomOracle t).run seed >>= fun p =>
      (simulateQ eagerRandomOracle (f p.1)).run p.2) = _
  have h : (eagerRandomOracle (spec := spec₀) t).run seed =
      pure (u, seed.update t us) := by
    exact eagerRandomOracle.run_cons ht
  rw [h, pure_bind]
  exact (StateT.run'_eq (simulateQ eagerRandomOracle (f u)) (seed.update t us)).symm

/-- Sampling a seed with `generateSeed spec₀ qc js` and running `oa` against the eager random
oracle from it gives the output distribution `𝒟[oa]` of `oa` itself, in which each query gets an
independent uniform answer. The seed values are independent uniform answers, each used once.

This is the analog of `seededOracle.evalDist_liftComp_generateSeed_bind_simulateQ_run'` for
`eagerRandomOracle`, which falls back to `ProbComp` rather than `OracleComp spec`. -/
theorem eagerRandomOracle_evalDist_generateSeed_bind {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀}
    [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]
    [OracleSpec.UniformAnswerMeasure spec₀]
    {α : Type} [MeasurableSpace α] (oa : OracleComp spec₀ α) (qc : ι₀ → ℕ) (js : List ι₀) :
    𝒟[do
      let seed ← generateSeed spec₀ qc js
      (simulateQ (eagerRandomOracle (spec := spec₀)) oa).run' seed] = 𝒟[oa] := by
  classical
  revert qc js
  induction oa using OracleComp.inductionOn with
  | pure a => intro qc js; simp
  | query_bind t f ih =>
    let : MeasurableSpace (spec₀.Range t) := ⊤
    intro qc js
    have hsimQ : ∀ seed : QuerySeed spec₀,
        (simulateQ eagerRandomOracle (liftM (query t) >>= f)).run' seed =
        (eagerRandomOracle t >>= fun u => simulateQ eagerRandomOracle (f u)).run' seed :=
      fun _ => by congr 1
    simp_rw [hsimQ]
    by_cases hcount : qc t * js.count t = 0
    · -- Every generated seed is empty at `t`, so the query falls through to a fresh draw.
      rw [evalDist_bind_congr_of_support _ _
          (fun seed => $ᵗ spec₀.Range t >>= fun u =>
            (simulateQ eagerRandomOracle (f u)).run' seed) fun seed hs => by
          rw [eagerRandomOracle_run'_nil t f seed
            (eq_nil_of_mem_support_generateSeed spec₀ qc js seed t hs hcount)],
        OracleComp.evalDist_bind_bind_swap]
      exact evalDist_bind_eq_query_bind_of_uniform t _ SampleableType.evalDist_uniformSample _ f
        fun u => ih u qc js
    · -- Every generated seed starts with a uniform answer at `t`, consumed by the query.
      have hpos : 0 < qc t * js.count t := Nat.pos_of_ne_zero hcount
      rw [((evalDistEq_generateSeed_prependValues spec₀ qc js hpos).bind_left _).evalDist_eq]
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_eq_query_bind_of_uniform t _ SampleableType.evalDist_uniformSample _ f
        fun u => ?_
      refine Eq.trans (evalDist_bind_congr _ _ _ fun s' => ?_) (ih u _ js.dedup)
      rw [eagerRandomOracle_run'_cons t f _ u (s' t) (QuerySeed.prependValues_singleton s' u)]
      simp only [QuerySeed.prependValues, List.singleton_append, QuerySeed.update_idem,
        QuerySeed.update_eq_self]
