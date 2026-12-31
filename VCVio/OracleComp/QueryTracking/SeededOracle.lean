/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.PFunctor.Supply.Sample
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Constructions.GenerateSeed
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.Structures

import VCVio.OracleComp.Coercions.SubSpec.Measure

/-!
# Answering Oracle Queries from Pre-generated Seeds

This file defines the handler transformer `QueryImpl.withPregen` and the seeded oracle
`OracleSpec.seededOracle`. Given a handler `so : QueryImpl spec m`, the handler `so.withPregen`
keeps a seed of type `QuerySeed spec`, a list of pre-generated answers for each oracle index, in
a `StateT` layer over `m`. On a query `t` whose seed list is `u :: us`, it returns `u` without
calling `so` and leaves `us` at `t`. On a query whose seed list is empty, it calls `so t` and
leaves the seed unchanged.

`OracleSpec.seededOracle` applies the transformer to the forwarding handler `QueryImpl.id' spec`,
which answers each query by making it: it answers from the seed while the seed lasts and makes
the query otherwise. Run it as `(simulateQ spec.seededOracle oa).run' seed`. The seed-based
forking lemma `OracleComp.seededFork` (in `CryptoFoundations/SeededFork.lean`) samples a seed
with `OracleComp.generateSeed`, runs the adversary against `seededOracle`, and runs it again on
the seed cut after the fork point and extended with a fresh answer.

## Main definitions

* `QueryImpl.withPregen`: the handler transformer that answers each query from a
  `QuerySeed spec` while the seed has an answer at that index, and from the base handler
  otherwise.
* `OracleSpec.seededOracle`: `(QueryImpl.id' spec).withPregen`, which answers a computation's
  queries from a seed and makes the query when the seed has run out at that index.

## Main statements

* `QueryImpl.withPregen_run_cons`, `QueryImpl.withPregen_run_nil`: one step of `so.withPregen`
  when the seed list at the query is nonempty and when it is empty.
* `seededOracle.run'_bind_query_eq_pop`: a query followed by a continuation either consumes the
  answer popped by `QuerySeed.pop` or makes a fresh query.
* `seededOracle.evalDist_liftComp_generateSeed_bind_simulateQ_run'`: running `oa` against
  `seededOracle` on a seed sampled by `generateSeed` has the same output distribution as `oa`.
* `seededOracle.evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue`: appending a
  uniformly sampled answer at one index to the seed does not change the output distribution.
* `seededOracle.evalDistEq_liftComp_generateSeed_takeAtIndex_run'`: cutting a generated seed
  after the first `k` answers at index `i₀` does not change the joint distribution of the cut
  seed and the output.
* `seededOracle.isPerIndexQueryBound_run'_of_seedCoverage`: if `oa` satisfies the per-index
  query bound `qb` and the seed holds at least `qb t - residual t` answers at each `t`, the
  seeded run makes at most `residual t` live queries at each `t`.
* `seededOracle.isPerIndexQueryBound_run'_takeAtIndex`: running from a seed cut after `k`
  answers at index `i` makes live queries only at `i`, at most `qb i - k` of them.
* `OracleComp.IsTotalQueryBound.simulateQ_run_withPregen`, with the variants for
  `IsQueryBoundP` and `IsPerIndexQueryBound`: a query bound on `oa` also bounds
  `(simulateQ so.withPregen oa).run seed` when each `so t` makes at most one query.

## Implementation notes

The order of transformers matters. In `so.withCaching.withPregen` the seed is checked first,
and an answer taken from the seed is not cached. In `so.withPregen.withCaching` the cache is
checked first, and on a miss the answer, whether it comes from the seed or from `so`, is cached.
-/

@[expose] public section

open OracleComp OracleSpec

universe u v w

open scoped OracleSpec.PrimitiveQuery

variable {ι : Type u} {spec : OracleSpec ι} [DecidableEq ι]

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

/-- Answer queries from a seed of pre-generated answers before calling `so`. The handler
`so.withPregen` keeps a seed of type `QuerySeed spec` in a `StateT` layer over `m`. On a query `t`
whose seed list is `u :: us`, it returns `u` without calling `so` and leaves `us` at `t`. On a
query whose seed list is empty, it calls `so t` and leaves the seed unchanged. -/
def withPregen (so : QueryImpl spec m) :
    QueryImpl spec (StateT (QuerySeed spec) m) where
  toFun t := StateT.mk fun seed =>
    match seed t with
    | u :: us => pure (u, seed.update t us)
    | [] => (·, seed) <$> so t

@[simp, grind =]
lemma withPregen_apply (so : QueryImpl spec m) (t : spec.Domain) :
    so.withPregen t = StateT.mk fun seed =>
      match seed t with
      | u :: us => pure (u, seed.update t us)
      | [] => (·, seed) <$> so t := rfl

/-- Seed-hit: `withPregen` returns the head of the seed list without invoking `so`. -/
lemma withPregen_run_cons (so : QueryImpl spec m) {t : spec.Domain}
    {seed : QuerySeed spec} {u : spec.Range t} {us : List (spec.Range t)}
  (h : seed t = u :: us) :
    (so.withPregen t).run seed = pure (u, seed.update t us) := by
  rw [withPregen_apply, StateT.run_mk, h]

/-- Seed-miss: `withPregen` falls back to a single call of `so`, threading the seed unchanged. -/
lemma withPregen_run_nil (so : QueryImpl spec m) {t : spec.Domain}
    {seed : QuerySeed spec} (h : seed t = []) :
    (so.withPregen t).run seed = (·, seed) <$> so t := by
  rw [withPregen_apply, StateT.run_mk, h]

/-! ## Forward query bounds for `withPregen`

A wrapped step makes ≤ 1 underlying query (zero on a seed-hit, one on a seed-miss), so any
bound on `so t` transfers to `(so.withPregen t).run seed`. -/

section QueryBound

variable {ι' : Type u} {spec' : OracleSpec ι'}

lemma isQueryBoundP_run_withPregen
    (so : QueryImpl spec (OracleComp spec')) (t : spec.Domain)
    {p : ι' → Prop} [DecidablePred p] {n : ℕ}
    (h : OracleComp.IsQueryBoundP (so t) p n) (seed : QuerySeed spec) :
    OracleComp.IsQueryBoundP ((so.withPregen t).run seed) p n := by
  cases hseed : seed t with
  | nil =>
      rw [withPregen_run_nil _ hseed]
      exact (OracleComp.isQueryBoundP_map_iff (p := p) _ _ _).mpr h
  | cons u us =>
      rw [withPregen_run_cons _ hseed]
      exact OracleComp.isQueryBoundP_pure _ _ _

lemma isTotalQueryBound_run_withPregen
    (so : QueryImpl spec (OracleComp spec')) (t : spec.Domain) {n : ℕ}
    (h : OracleComp.IsTotalQueryBound (so t) n) (seed : QuerySeed spec) :
    OracleComp.IsTotalQueryBound ((so.withPregen t).run seed) n := by
  cases hseed : seed t with
  | nil =>
      rw [withPregen_run_nil _ hseed]
      exact (OracleComp.isTotalQueryBound_map_iff _ _ _).mpr h
  | cons u us =>
      rw [withPregen_run_cons _ hseed]
      exact OracleComp.isTotalQueryBound_pure _ _

lemma isPerIndexQueryBound_run_withPregen
    (so : QueryImpl spec (OracleComp spec)) (t : spec.Domain) {qb : ι → ℕ}
    (h : OracleComp.IsPerIndexQueryBound (so t) qb) (seed : QuerySeed spec) :
    OracleComp.IsPerIndexQueryBound ((so.withPregen t).run seed) qb := by
  cases hseed : seed t with
  | nil =>
      rw [withPregen_run_nil _ hseed]
      exact (OracleComp.isPerIndexQueryBound_map_iff _ _ _).mpr h
  | cons u us =>
      rw [withPregen_run_cons _ hseed]
      exact OracleComp.isPerIndexQueryBound_pure _ _

end QueryBound

end QueryImpl

/-! ### Parametric `simulateQ` lifts for `withPregen` -/

namespace OracleComp

variable {ι' : Type u} {spec' : OracleSpec ι'} {α : Type u}

/-- If `oa` makes at most `n` queries satisfying `p`, each `so t` with `p t` makes at most one
query satisfying `q`, and each `so t` with `¬ p t` makes none, then
`(simulateQ so.withPregen oa).run seed` makes at most `n` queries satisfying `q`. -/
theorem IsQueryBoundP.simulateQ_run_withPregen
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (so : QueryImpl spec (OracleComp spec'))
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → IsQueryBoundP (so t) q 1)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (so t) q 0)
    (seed : QuerySeed spec) :
    IsQueryBoundP ((simulateQ so.withPregen oa).run seed) q n :=
  IsQueryBoundP.simulateQ_run_of_step h
    (fun t hp s' => QueryImpl.isQueryBoundP_run_withPregen so t (hstep_p t hp) s')
    (fun t hnp s' => QueryImpl.isQueryBoundP_run_withPregen so t (hstep_np t hnp) s')
    seed

/-- If `oa` makes at most `n` queries and each `so t` makes at most one, then
`(simulateQ so.withPregen oa).run seed` makes at most `n` queries. -/
theorem IsTotalQueryBound.simulateQ_run_withPregen
    (so : QueryImpl spec (OracleComp spec))
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t, IsTotalQueryBound (so t) 1)
    (seed : QuerySeed spec) :
    IsTotalQueryBound ((simulateQ so.withPregen oa).run seed) n :=
  IsTotalQueryBound.simulateQ_run_of_step h
    (fun t s' => QueryImpl.isTotalQueryBound_run_withPregen so t (hstep t) s')
    seed

/-- If `oa` satisfies the per-index query bound `qb` and each `so t` queries only `t`, at most
once, then `(simulateQ so.withPregen oa).run seed` also satisfies `qb`. -/
theorem IsPerIndexQueryBound.simulateQ_run_withPregen
    (so : QueryImpl spec (OracleComp spec))
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep : ∀ t, IsPerIndexQueryBound (so t) (Function.update 0 t 1))
    (seed : QuerySeed spec) :
    IsPerIndexQueryBound ((simulateQ so.withPregen oa).run seed) qb :=
  IsPerIndexQueryBound.simulateQ_run_of_uniform_step h
    (fun t s' => QueryImpl.isPerIndexQueryBound_run_withPregen so t (hstep t) s')
    seed

end OracleComp

/-- The seeded oracle for `spec`: `(QueryImpl.id' spec).withPregen`. It keeps a seed of type
`QuerySeed spec`. On a query `t` it returns and removes the next pre-generated answer at `t`, and
makes the query `t` to `spec` when the seed has no answer left at `t`. Run it as
`(simulateQ spec.seededOracle oa).run' seed`. The seeded forking lemma `OracleComp.seededFork`
runs an adversary against it on a seed sampled by `OracleComp.generateSeed`. -/
def OracleSpec.seededOracle :
    QueryImpl spec (StateT (QuerySeed spec) (OracleComp spec)) :=
  (QueryImpl.id' spec).withPregen

namespace seededOracle

/-- Definitional unfold of `seededOracle` as the pregen handler over the lifting handler. -/
lemma eq_withPregen :
    (spec.seededOracle : QueryImpl spec (StateT (QuerySeed spec) (OracleComp spec))) =
      (QueryImpl.id' spec).withPregen := rfl

/-- Seed-hit: `seededOracle t` returns the head of the seed list with no underlying query. -/
lemma run_cons {t : spec.Domain} {seed : QuerySeed spec} {u : spec.Range t}
    {us : List (spec.Range t)} (h : seed t = u :: us) :
    (seededOracle t).run seed = pure (u, seed.update t us) :=
  QueryImpl.withPregen_run_cons _ h

/-- Seed-miss: `seededOracle t` falls back to a single underlying `query t`. -/
lemma run_nil {t : spec.Domain} {seed : QuerySeed spec} (h : seed t = []) :
    (seededOracle t).run seed = (·, seed) <$> (liftM (query t) : OracleComp spec _) := by
  rw [eq_withPregen, QueryImpl.withPregen_run_nil _ h, QueryImpl.id'_apply]

@[simp]
lemma apply_eq (t : spec.Domain) :
    seededOracle t = StateT.mk fun seed =>
      match seed t with
      | u :: us => pure (u, seed.update t us)
      | [] => (·, seed) <$> OracleSpec.query t := rfl

lemma run_bind_query_eq_pop {α : Type u}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) (seed : QuerySeed spec) :
    (((seededOracle t) >>= fun u => simulateQ seededOracle (mx u)).run seed) =
      match seed.pop t with
      | none => do
          let u ← spec.query t
          (simulateQ seededOracle (mx u)).run seed
      | some (u, seed') =>
          (simulateQ seededOracle (mx u)).run seed' := by
  cases hst : seed t <;>
    simp [seededOracle.apply_eq, StateT.run_bind, QuerySeed.pop, hst]

/-- `run'` form of `run_bind_query_eq_pop`: querying `t` then continuing splits on `seed.pop t`,
either falling back to a fresh `query t` or consuming the popped head. -/
lemma run'_bind_query_eq_pop {α : Type u}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) (seed : QuerySeed spec) :
    (((seededOracle t) >>= fun u => simulateQ seededOracle (mx u)).run' seed) =
      match seed.pop t with
      | none => liftM (query t) >>= fun u => (simulateQ seededOracle (mx u)).run' seed
      | some (u, s') => (simulateQ seededOracle (mx u)).run' s' := by
  change Prod.fst <$>
    (seededOracle t >>= fun u => simulateQ seededOracle (mx u)).run seed = _
  rw [run_bind_query_eq_pop]
  cases seed.pop t with
  | none => simp [map_bind]
  | some p => rfl

section supply

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}

/-- The seeded oracle consumes exactly the answers removed by running with a supply. -/
theorem run_simulateQ_seededOracle {α : Type} (oa : OracleComp spec α) (seed : QuerySeed spec) :
    (simulateQ spec.seededOracle oa).run seed =
      PFunctor.Supply.runOr (P := spec.toPFunctor) oa seed := by
  induction oa using OracleComp.inductionOn generalizing seed with
  | pure => rfl
  | query_bind t mx ih =>
    rw [run_simulateQ_query_bind]
    cases h : seed t with
    | nil =>
      rw [seededOracle.run_nil h, bind_map_left]
      simp only [ih]
      exact (@PFunctor.Supply.runOr_liftBind_of_nil spec.toPFunctor _ α t mx seed h).symm
    | cons u us =>
      rw [seededOracle.run_cons h, pure_bind, ih]
      exact (@PFunctor.Supply.runOr_liftBind_of_cons spec.toPFunctor _ α t mx seed u us h).symm

/-- The seeded oracle runs a computation against its seed as a supply. -/
theorem run'_simulateQ_seededOracle {α : Type} (oa : OracleComp spec α) (seed : QuerySeed spec) :
    (simulateQ spec.seededOracle oa).run' seed =
      (Prod.fst <$> PFunctor.Supply.runOr (P := spec.toPFunctor) oa seed :
        OracleComp spec α) := by
  exact congrArg (fun x => (Prod.fst <$> x : OracleComp spec α))
    (run_simulateQ_seededOracle oa seed)

/-- **Eager equals lazy for the seeded oracle.** For any answer measures on countable answers,
sampling a seed with one query for each listed position and running the seeded oracle on it has
the output measure of the computation. -/
theorem evalDist_sample_bind_run'_seededOracle [spec.AnswerMeasure]
    [∀ t, Countable (spec.Range t)] (positions : List ι) {α : Type} [MeasurableSpace α]
    (oa : OracleComp spec α) :
    𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) positions : OracleComp spec (QuerySeed spec))
      >>= fun seed => (simulateQ spec.seededOracle oa).run' seed] = 𝒟[oa] := by
  rw [funext (run'_simulateQ_seededOracle oa)]
  let _ : ∀ t, MeasurableSpace (spec.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec.toPFunctor.B t) := ‹_›
  exact PFunctor.Supply.measureFold_sample_bind_runOr AnswerMeasure.toMeasure positions oa

/-! ## `generateSeed` samples a supply -/

private theorem prependValues_cons (rest : QuerySeed spec) {j : ι} (x : spec.Range j)
    (xs : List (spec.Range j)) :
    rest.prependValues (x :: xs) =
      PFunctor.Supply.cons (P := spec.toPFunctor) (rest.prependValues xs) j x := by
  funext i
  by_cases hi : i = j <;>
    simp [hi, QuerySeed.prependValues, PFunctor.Supply.cons, QuerySeed.update]

section Generate

variable [∀ i, SampleableType (spec.Range i)] [unifSpec ⊂ₒ spec] [unifSpec ˡ⊂ₒ spec]
  [spec.UniformAnswerMeasure]

/-- The positions `generateSeed` samples: for each listed index `j`, `qc j` entries `j`. -/
def seedPositions (qc : ι → ℕ) (js : List ι) : List ι :=
  js.flatMap fun j => List.replicate (qc j) j

omit [DecidableEq ι] in
/-- A lifted uniform sample is a query. -/
theorem evalDist_liftComp_uniformSample_bind {β : Type} [MeasurableSpace β] (j : ι)
    (g : spec.Range j → OracleComp spec β) :
    𝒟[liftComp ($ᵗ spec.Range j) spec >>= g] =
      𝒟[(liftM (OracleSpec.query j) : OracleComp spec (spec.Range j)) >>= g] := by
  let _ : MeasurableSpace (spec.Range j) := ⊤
  exact evalDist_bind_eq_query_bind_of_uniform j _
    (by rw [evalDist_liftComp_uniform, SampleableType.evalDist_uniformSample]) g g fun _ => rfl

private theorem evalDist_replicate_bind (j : ι) {β : Type} [MeasurableSpace β]
    (M : OracleComp spec (QuerySeed spec)) (ps : List ι)
    (hM : ∀ g : QuerySeed spec → OracleComp spec β, 𝒟[M >>= g] =
      𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) ps : OracleComp spec _) >>= g]) :
    ∀ (n : ℕ) (g : QuerySeed spec → OracleComp spec β),
      𝒟[liftComp (replicate n ($ᵗ spec.Range j)) spec >>= fun xs =>
          M >>= fun rest => g (rest.prependValues xs)] =
        𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) (List.replicate n j ++ ps) :
          OracleComp spec _) >>= g]
  | 0, g => by
      simp only [replicate, liftComp_pure, pure_bind, QuerySeed.prependValues_nil,
        List.replicate_zero, List.nil_append]
      exact hM g
  | n + 1, g => by
      simp only [replicate, liftComp_bind, liftComp_pure, bind_assoc, pure_bind,
        prependValues_cons]
      rw [evalDist_liftComp_uniformSample_bind]
      change _ = 𝒟[(liftM (OracleSpec.query j) : OracleComp spec (spec.Range j)) >>= fun u =>
        (PFunctor.Supply.cons (P := spec.toPFunctor) · j u) <$>
          (PFunctor.Supply.sample (P := spec.toPFunctor) (List.replicate n j ++ ps) :
            OracleComp spec _) >>= g]
      refine evalDist_bind_congr _ _ _ fun u => ?_
      exact (evalDist_replicate_bind j M ps hM n
        fun s => g (PFunctor.Supply.cons (P := spec.toPFunctor) s j u)).trans
          (congrArg evalDist (bind_map_left _ _ _).symm)

/-- Under uniform answer measures, `generateSeed` lifted into the specification samples a supply
at `seedPositions qc js`. -/
theorem evalDist_liftComp_generateSeed_bind (qc : ι → ℕ) {β : Type} [MeasurableSpace β] :
    ∀ (js : List ι) (g : QuerySeed spec → OracleComp spec β),
      𝒟[liftComp (generateSeed spec qc js) spec >>= g] =
        𝒟[(PFunctor.Supply.sample (P := spec.toPFunctor) (seedPositions qc js) :
          OracleComp spec _) >>= g]
  | [], g => rfl
  | j :: js, g => by
      simp only [generateSeed, liftComp_bind, liftComp_pure, bind_assoc, pure_bind,
        seedPositions, List.flatMap_cons]
      exact evalDist_replicate_bind j _ _
        (fun g => evalDist_liftComp_generateSeed_bind qc js g) (qc j) g

/-! ## The square step of the seeded forking lemma -/

/-- **The square step of the seeded forking lemma.** Under uniform answer measures, the square of
the probability of an event is at most the probability that it holds in both runs of the seeded
fork without its collision guard: one run against a generated seed, one against the seed cut
before answer `n` at `i` with a fresh uniform answer appended there. This is PolyFun's fork
against a cut supply (`PFunctor.Supply.sq_measureFold_le_measureFold_forkAt`). -/
theorem sq_prEvent_le_prEvent_seeded_pair (qc : ι → ℕ) (js : List ι) (i : ι) (n : ℕ)
    {α : Type} (main : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← main}[p x] ^ 2 ≤
      Pr{let r ← (do
        let σ ← liftComp (generateSeed spec qc js) spec
        let a ← (simulateQ seededOracle main).run' σ
        let u ← liftComp ($ᵗ spec.Range i) spec
        let b ← (simulateQ seededOracle main).run' ((σ.takeAtIndex i n).addValue i u)
        return (a, b) : OracleComp spec (α × α))}[p r.1 ∧ p r.2] := by
  let _ : MeasurableSpace α := ⊤
  let _ : ∀ t, MeasurableSpace (spec.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec.toPFunctor.B t) := UniformAnswerMeasure.countable_range
  rw [prEvent_eq_evalDist main p measurable_from_top,
    prEvent_eq_evalDist _ (fun r : α × α => p r.1 ∧ p r.2)
      ((measurable_from_top.comp measurable_fst).and (measurable_from_top.comp measurable_snd))]
  simp_rw [run'_simulateQ_seededOracle]
  refine (PFunctor.Supply.sq_measureFold_le_measureFold_forkAt AnswerMeasure.toMeasure
    (seedPositions qc js) main i n (S := {x : α | p x})
      MeasurableSpace.measurableSet_top).trans_eq ?_
  symm
  refine congrArg (fun μ : MeasureTheory.Measure (α × α) => μ {r | p r.1 ∧ p r.2}) ?_
  refine (evalDist_liftComp_generateSeed_bind qc js _).trans ?_
  refine evalDist_bind_congr _ _ _ fun σ => evalDist_bind_congr _ _ _ fun a => ?_
  exact evalDist_liftComp_uniformSample_bind i _

end Generate

end supply

/-- A uniform answer draw lifted into the oracle computation keeps its uniform measure. -/
private lemma evalDist_liftComp_uniformSample {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [∀ i, SampleableType (spec₀.Range i)] [unifSpec ⊂ₒ spec₀] [unifSpec ˡ⊂ₒ spec₀]
    [OracleSpec.UniformAnswerMeasure spec₀] (t : ι₀) [MeasurableSpace (spec₀.Range t)]
    [DiscreteMeasurableSpace (spec₀.Range t)] :
    𝒟[liftComp ($ᵗ spec₀.Range t) spec₀] = ProbabilityTheory.uniformOn Set.univ :=
  (evalDist_liftComp_uniform _).trans SampleableType.evalDist_uniformSample

section uniformSeeds

variable {ι₀ : Type} {spec₀ : OracleSpec ι₀} [DecidableEq ι₀]
  [∀ i, SampleableType (spec₀.Range i)] [unifSpec ⊂ₒ spec₀] [unifSpec ˡ⊂ₒ spec₀]
  [OracleSpec.UniformAnswerMeasure spec₀]

/-- The lifted seed distribution splits off a uniform head answer at `t` whenever `t` has a
positive answer count, as `evalDistEq_generateSeed_prependValues` does before lifting. -/
private lemma evalDistEq_liftComp_generateSeed_prependValues (qc : ι₀ → ℕ) (js : List ι₀)
    {t : ι₀} (hpos : 0 < qc t * js.count t) :
    liftComp (generateSeed spec₀ qc js) spec₀ =ᵈ (do
      let u ← liftComp ($ᵗ spec₀.Range t) spec₀
      let s' ← liftComp (generateSeed spec₀
        (Function.update (fun i => qc i * js.count i) t (qc t * js.count t - 1)) js.dedup) spec₀
      return s'.prependValues [u]) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace (QuerySeed spec₀) := ⊤
  have hlift : (liftComp (do
      let u ← $ᵗ spec₀.Range t
      let s' ← generateSeed spec₀
        (Function.update (fun i => qc i * js.count i) t (qc t * js.count t - 1)) js.dedup
      return s'.prependValues [u]) spec₀ : OracleComp spec₀ (QuerySeed spec₀)) = (do
      let u ← liftComp ($ᵗ spec₀.Range t) spec₀
      let s' ← liftComp (generateSeed spec₀
        (Function.update (fun i => qc i * js.count i) t (qc t * js.count t - 1)) js.dedup) spec₀
      return s'.prependValues [u]) := by
    simp only [liftComp_bind, liftComp_pure]
  rw [← hlift, evalDist_liftComp_uniform, evalDist_liftComp_uniform]
  exact evalDistEq_iff_evalDist_eq.mp (evalDistEq_generateSeed_prependValues spec₀ qc js hpos)

/-- A computation given a uniformly generated seed has its original output measure. -/
theorem evalDist_liftComp_generateSeed_bind_simulateQ_run' (qc : ι₀ → ℕ) (js : List ι₀)
    {α : Type} [MeasurableSpace α] (oa : OracleComp spec₀ α) :
    𝒟[(do
      let seed ← liftComp (generateSeed spec₀ qc js) spec₀
      (simulateQ seededOracle oa).run' seed : OracleComp spec₀ α)] = 𝒟[oa] := by
  have _ : ∀ t, Countable (spec₀.Range t) := UniformAnswerMeasure.countable_range
  rw [evalDist_liftComp_generateSeed_bind]
  exact evalDist_sample_bind_run'_seededOracle _ oa

/-- Appending one fresh uniform answer to a seed preserves the output measure. -/
theorem evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue (σ : QuerySeed spec₀)
    (i : ι₀) {α : Type} [MeasurableSpace α] (oa : OracleComp spec₀ α) :
    𝒟[(do
      let u ← liftComp ($ᵗ spec₀.Range i) spec₀
      (simulateQ seededOracle oa).run' (σ.addValue i u) : OracleComp spec₀ α)] =
    𝒟[((simulateQ seededOracle oa).run' σ : OracleComp spec₀ α)] := by
  have : ∀ t, Countable (spec₀.Range t) := UniformAnswerMeasure.countable_range
  rw [evalDist_liftComp_uniformSample_bind]
  let σ' : PFunctor.Supply spec₀.toPFunctor := σ
  have h (u : spec₀.Range i) : σ.addValue i u =
      σ' ++ PFunctor.Supply.cons (P := spec₀.toPFunctor) ∅ i u :=
    PFunctor.Supply.addValues_eq_append σ' u
  simp_rw [run'_simulateQ_seededOracle, h]
  let _ : ∀ t, MeasurableSpace (spec₀.toPFunctor.B t) := fun _ => ⊤
  have _ : ∀ t, MeasurableSingletonClass (spec₀.toPFunctor.B t) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ t, Countable (spec₀.toPFunctor.B t) := ‹_›
  exact PFunctor.Supply.measureFold_sample_bind_runOr_append AnswerMeasure.toMeasure σ' [i] oa

private lemma takeAtIndex_prependValues_singleton_self_aux {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [DecidableEq ι₀] (t : ι₀) (k : ℕ) (hk : 0 < k) (u₀ : spec₀.Range t) (s' : QuerySeed spec₀) :
    (s'.prependValues [u₀]).takeAtIndex t k =
      (s'.takeAtIndex t (k - 1)).prependValues [u₀] := by
  funext j; by_cases hj : j = t
  · subst hj
    simp only [QuerySeed.takeAtIndex_apply_self, QuerySeed.prependValues_singleton]
    conv_lhs => rw [show k = (k - 1) + 1 from (Nat.succ_pred_eq_of_pos hk).symm]
    rw [List.take_succ_cons]
  · simp [QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hj, QuerySeed.prependValues_of_ne _ _ hj]

private lemma takeAtIndex_prependValues_singleton_of_ne_aux {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [DecidableEq ι₀] (t i₀ : ι₀) (hti : t ≠ i₀) (k : ℕ) (u₀ : spec₀.Range t)
    (s' : QuerySeed spec₀) :
    (s'.prependValues [u₀]).takeAtIndex i₀ k = (s'.takeAtIndex i₀ k).prependValues [u₀] := by
  funext j; by_cases hji : j = i₀
  · subst hji
    simp [QuerySeed.takeAtIndex_apply_self, QuerySeed.prependValues_of_ne _ _ (Ne.symm hti)]
  · rw [QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hji]
    by_cases hjt : j = t
    · subst hjt; simp [QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hti]
    · simp [QuerySeed.prependValues_of_ne _ _ hjt, QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hji]

private lemma takeAtIndex_zero_prependValues_singleton_aux {ι₀ : Type} {spec₀ : OracleSpec ι₀}
    [DecidableEq ι₀] (t : ι₀) (u₀ : spec₀.Range t) (s' : QuerySeed spec₀) :
    (s'.prependValues [u₀]).takeAtIndex t 0 = s'.takeAtIndex t 0 := by
  funext j; by_cases hj : j = t
  · subst hj; simp [QuerySeed.takeAtIndex_apply_self]
  · simp [QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hj, QuerySeed.prependValues_of_ne _ _ hj]

/-- Truncating a uniformly generated seed after the `k`-th answer at `i₀` does not change the joint
distribution of that prefix and the seeded run's output: the discarded answers are fresh uniform
values, exactly as the oracle would answer after the truncated seed runs out. -/
theorem evalDistEq_liftComp_generateSeed_takeAtIndex_run' (qc : ι₀ → ℕ) (js : List ι₀)
    (i₀ : ι₀) (k : ℕ) {α : Type} (oa : OracleComp spec₀ α) :
    letI : MeasurableSpace (QuerySeed spec₀ × α) := ⊤
    𝒟[(do
      let σ ← liftComp (generateSeed spec₀ qc js) spec₀
      let z ← (simulateQ seededOracle oa).run' σ
      return (σ.takeAtIndex i₀ k, z) : OracleComp spec₀ (QuerySeed spec₀ × α))] =
    𝒟[(do
      let σ ← liftComp (generateSeed spec₀ qc js) spec₀
      let z ← (simulateQ seededOracle oa).run' (σ.takeAtIndex i₀ k)
      return (σ.takeAtIndex i₀ k, z) : OracleComp spec₀ (QuerySeed spec₀ × α))] := by
  classical
  let : MeasurableSpace (QuerySeed spec₀ × α) := ⊤
  revert qc js k
  induction oa using OracleComp.inductionOn with
  | pure a => intro qc js k; simp
  | query_bind t mx ih =>
    let : MeasurableSpace (spec₀.Range t) := ⊤
    intro qc js k
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    simp_rw [run'_bind_query_eq_pop t mx]
    by_cases hcount : qc t * js.count t = 0
    · -- No generated seed has an answer at `t`, before or after truncation.
      have hnil : ∀ s ∈ support (liftComp (generateSeed spec₀ qc js) spec₀), s t = [] :=
        fun s hs => eq_nil_of_mem_support_generateSeed spec₀ qc js s t
          (by rwa [support_liftComp] at hs) hcount
      have htake : ∀ s ∈ support (liftComp (generateSeed spec₀ qc js) spec₀),
          (s.takeAtIndex i₀ k) t = [] := by
        intro s hs
        by_cases hti : t = i₀
        · subst hti; simp [QuerySeed.takeAtIndex, hnil s hs]
        · rw [QuerySeed.takeAtIndex_apply_of_ne _ _ _ _ hti]; exact hnil s hs
      refine Eq.trans (evalDist_bind_congr_of_support _ _
          (fun s => (liftM (query t) : OracleComp spec₀ _) >>= fun u =>
            (simulateQ seededOracle (mx u)).run' s >>= fun z => pure (s.takeAtIndex i₀ k, z))
          fun s hs => by rw [(QuerySeed.pop_eq_none_iff s t).mpr (hnil s hs), bind_assoc])
        (Eq.trans ?_ (evalDist_bind_congr_of_support _ _
          (fun s => (liftM (query t) : OracleComp spec₀ _) >>= fun u =>
            (simulateQ seededOracle (mx u)).run' (s.takeAtIndex i₀ k) >>= fun z =>
              pure (s.takeAtIndex i₀ k, z))
          fun s hs => by
            rw [(QuerySeed.pop_eq_none_iff _ t).mpr (htake s hs), bind_assoc]).symm)
      rw [OracleComp.evalDist_bind_bind_swap]
      conv_rhs => rw [OracleComp.evalDist_bind_bind_swap]
      exact evalDist_bind_congr _ _ _ fun u => by simpa only [bind_assoc] using ih u qc js k
    · -- Every generated seed starts with a uniform answer at `t`.
      have hpos : 0 < qc t * js.count t := Nat.pos_of_ne_zero hcount
      rw [((evalDistEq_liftComp_generateSeed_prependValues qc js hpos).bind_left _).evalDist_eq,
        ((evalDistEq_liftComp_generateSeed_prependValues qc js hpos).bind_left _).evalDist_eq]
      simp only [bind_assoc, pure_bind, QuerySeed.pop_prependValues_singleton]
      set qc' := Function.update (fun i => qc i * js.count i) t (qc t * js.count t - 1)
      -- Transport the inductive hypothesis along a relabelling of the observed prefix.
      have hmap : ∀ (u : spec₀.Range t) (k' : ℕ) (F : QuerySeed spec₀ → QuerySeed spec₀),
          𝒟[liftComp (generateSeed spec₀ qc' js.dedup) spec₀ >>= fun s' =>
            (simulateQ seededOracle (mx u)).run' s' >>= fun z =>
              pure (F (s'.takeAtIndex i₀ k'), z)] =
          𝒟[liftComp (generateSeed spec₀ qc' js.dedup) spec₀ >>= fun s' =>
            (simulateQ seededOracle (mx u)).run' (s'.takeAtIndex i₀ k') >>= fun z =>
              pure (F (s'.takeAtIndex i₀ k'), z)] := by
        intro u k' F
        have h := ((EvalDistEq.of_evalDist_eq (ih u qc' js.dedup k')).map
          (fun p : QuerySeed spec₀ × α => (F p.1, p.2))).evalDist_eq
        simpa only [map_bind, map_pure] using h
      by_cases hti : t = i₀
      · subst hti
        by_cases hk : k = 0
        · -- The truncated seed has no answer at `t`: the query goes to the oracle.
          subst hk
          have hpop0 : ∀ s' : QuerySeed spec₀, (s'.takeAtIndex t 0).pop t = none := fun s' =>
            (QuerySeed.pop_eq_none_iff _ t).mpr (by simp [QuerySeed.takeAtIndex])
          simp only [takeAtIndex_zero_prependValues_singleton_aux, hpop0, bind_assoc]
          conv_rhs => rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_bind_swap]
          exact evalDist_bind_eq_query_bind_of_uniform t _
            (evalDist_liftComp_uniformSample t) _ _ fun u =>
            hmap u 0 id
        · -- Both runs consume the head answer; the prefix shortens by one.
          have hk' : 0 < k := Nat.pos_of_ne_zero hk
          simp only [takeAtIndex_prependValues_singleton_self_aux t k hk',
            QuerySeed.pop_prependValues_singleton]
          exact evalDist_bind_congr _ _ _ fun u =>
            hmap u (k - 1) fun τ => τ.prependValues [u]
      · -- Both runs consume the head answer at `t ≠ i₀`; the prefix is unchanged.
        simp only [takeAtIndex_prependValues_singleton_of_ne_aux t i₀ hti k,
          QuerySeed.pop_prependValues_singleton]
        exact evalDist_bind_congr _ _ _ fun u => hmap u k fun τ => τ.prependValues [u]

end uniformSeeds

section queryBounds

variable {α : Type u}

/-- If a pre-generated seed already supplies all but `residual t` of the answers allowed by the
structural per-index query bound `qb`, then running `oa` against `seededOracle` can make at most
those residual live queries.

This theorem is the core replay-cost statement for seeded simulations: a large enough seed turns
most oracle interactions into deterministic table lookups, leaving only the uncovered suffix of
the computation as genuine oracle queries. -/
theorem isPerIndexQueryBound_run'_of_seedCoverage
    {oa : OracleComp spec α} {qb residual : ι → ℕ} {seed : QuerySeed spec}
    (hqb : IsPerIndexQueryBound oa qb)
    (hcover : ∀ t, qb t - residual t ≤ (seed t).length) :
    IsPerIndexQueryBound ((simulateQ seededOracle oa).run' seed) residual := by
  revert qb residual seed
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro qb residual seed _ _
      simp
  | query_bind t mx ih =>
      intro qb residual seed hqb hcover
      rw [isPerIndexQueryBound_query_bind_iff] at hqb
      rw [show (simulateQ seededOracle (liftM (query t) >>= mx)).run' seed =
            ((seededOracle t >>= fun r => simulateQ seededOracle (mx r)).run' seed) by simp,
        run'_bind_query_eq_pop t mx seed]
      cases hpop : seed.pop t with
      | none =>
          rw [isPerIndexQueryBound_query_bind_iff]
          have hres_pos : 0 < residual t := by
            have hcov_t := hcover t
            rw [QuerySeed.pop_eq_none_iff] at hpop
            simp [hpop] at hcov_t
            lia
          refine ⟨hres_pos, ?_⟩
          intro u
          simpa using
            (ih u
              (qb := Function.update qb t (qb t - 1))
              (residual := Function.update residual t (residual t - 1))
              (seed := seed)
              (hqb := hqb.2 u)
              (by
                intro j
                have hcov_j := hcover j
                by_cases hj : j = t
                · subst hj
                  simp only [Function.update_self]
                  lia
                · simpa [Function.update_of_ne hj, hj] using hcov_j))
      | some p =>
          rcases p with ⟨u, seed'⟩
          simpa using
            (ih u
              (qb := Function.update qb t (qb t - 1))
              (residual := residual)
              (seed := seed')
              (hqb := hqb.2 u)
              (by
                intro j
                have hcov_j := hcover j
                by_cases hj : j = t
                · subst hj
                  have hlen : (seed j).length = (seed' j).length + 1 := by
                    rw [← QuerySeed.cons_of_pop_eq_some seed j u seed' hpop, List.length_cons]
                  simp only [Function.update_self]
                  lia
                · rw [QuerySeed.rest_eq_update_tail_of_pop_eq_some seed t u seed' hpop]
                  simpa [Function.update_of_ne hj, hj] using hcov_j))

/-- A seed that covers the full structural query bound eliminates all live oracle queries. -/
theorem isPerIndexQueryBound_run'_zero
    {oa : OracleComp spec α} {qb : ι → ℕ} {seed : QuerySeed spec}
    (hqb : IsPerIndexQueryBound oa qb)
    (hcover : ∀ t, qb t ≤ (seed t).length) :
    IsPerIndexQueryBound ((simulateQ seededOracle oa).run' seed) 0 :=
  isPerIndexQueryBound_run'_of_seedCoverage (oa := oa) (qb := qb) (residual := 0)
    (seed := seed) hqb fun t => by simpa using hcover t

/-- If the seed stores only the first `k` answers for oracle `i`, then the replay can make live
queries only to `i`, and at most `qb i - k` of them remain.

This is the structural query-bound form of the usual forking-lemma intuition: after rewinding to
the `k`-th query to oracle `i`, every earlier answer is fixed by the prefix seed, so only the
suffix after the fork point can still hit the live oracle. -/
theorem isPerIndexQueryBound_run'_takeAtIndex
    {oa : OracleComp spec α} {qb : ι → ℕ} {seed : QuerySeed spec} {i : ι} {k : ℕ}
    (hqb : IsPerIndexQueryBound oa qb)
    (hcover : ∀ t, qb t ≤ (seed t).length)
    (hk : k ≤ qb i) :
    IsPerIndexQueryBound
      ((simulateQ seededOracle oa).run' (seed.takeAtIndex i k))
      (Function.update 0 i (qb i - k)) := by
  refine isPerIndexQueryBound_run'_of_seedCoverage
    (oa := oa) (qb := qb) (residual := Function.update 0 i (qb i - k))
    (seed := seed.takeAtIndex i k) hqb ?_
  intro t
  grind [QuerySeed.takeAtIndex_apply_of_ne, Function.update_of_ne]

/-- After rewinding to query index `s` and appending one fresh answer at oracle `i`, the replayed
run can still make live queries only to `i`, with at most `qb i - (s + 1)` such queries left. -/
theorem isPerIndexQueryBound_run'_takeAtIndex_addValue
    {oa : OracleComp spec α} {qb : ι → ℕ} {seed : QuerySeed spec} {i : ι}
    (hqb : IsPerIndexQueryBound oa qb)
    (hcover : ∀ t, qb t ≤ (seed t).length)
    (s : Fin (qb i + 1)) (u : spec.Range i) :
    IsPerIndexQueryBound
      ((simulateQ seededOracle oa).run' ((seed.takeAtIndex i ↑s).addValue i u))
      (Function.update 0 i (qb i - (↑s + 1))) := by
  refine isPerIndexQueryBound_run'_of_seedCoverage
    (oa := oa) (qb := qb) (residual := Function.update 0 i (qb i - (↑s + 1)))
    (seed := (seed.takeAtIndex i ↑s).addValue i u) hqb ?_
  intro t
  by_cases ht : t = i
  · subst ht
    have hs' : ↑s ≤ (seed t).length := le_trans (Nat.lt_succ_iff.mp s.isLt) (hcover t)
    simp [QuerySeed.addValue, QuerySeed.addValues]
    omega
  · simp [QuerySeed.addValue, QuerySeed.addValues, ht, hcover t]

end queryBounds

/-! ### Forward query bounds for `seededOracle`

Forward only — the reverse fails because pregenerated values strictly reduce the count. -/

theorem isTotalQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec ι₀}
    {α : Type} {oa : OracleComp spec₀ α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n) (seed : QuerySeed spec₀) :
    OracleComp.IsTotalQueryBound ((simulateQ spec₀.seededOracle oa).run seed) n := by
  rw [eq_withPregen]
  exact OracleComp.IsTotalQueryBound.simulateQ_run_withPregen (QueryImpl.ofLift spec₀ _) h
    (fun t => (OracleComp.isTotalQueryBound_query_iff t 1).mpr Nat.one_pos) seed

theorem isQueryBoundP_run_simulateQ {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec ι₀}
    {α : Type} {oa : OracleComp spec₀ α}
    {p : ι₀ → Prop} [DecidablePred p] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n) (seed : QuerySeed spec₀) :
    OracleComp.IsQueryBoundP ((simulateQ spec₀.seededOracle oa).run seed) p n := by
  rw [eq_withPregen]
  exact OracleComp.IsQueryBoundP.simulateQ_run_withPregen _ h
    (fun t _ => (OracleComp.isQueryBoundP_query_iff p t 1).mpr (fun _ => Nat.one_pos))
    (fun t hnp => (OracleComp.isQueryBoundP_query_iff p t 0).mpr (fun hpt => absurd hpt hnp))
    seed

theorem isPerIndexQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec ι₀}
    {α : Type} {oa : OracleComp spec₀ α} {qb : ι₀ → ℕ}
    (h : OracleComp.IsPerIndexQueryBound oa qb) (seed : QuerySeed spec₀) :
    OracleComp.IsPerIndexQueryBound ((simulateQ spec₀.seededOracle oa).run seed) qb := by
  rw [eq_withPregen]
  refine OracleComp.IsPerIndexQueryBound.simulateQ_run_withPregen _ h ?_ seed
  intro t
  rw [QueryImpl.id'_apply]
  exact (OracleComp.isPerIndexQueryBound_query_iff t (Function.update 0 t 1)).mpr (by
    simp [Function.update_self])

/-- State-preserving variant of `isPerIndexQueryBound_run'_zero`: when the seed covers `qb`
at every index, the simulation makes zero further queries even with the seed in scope. -/
theorem isPerIndexQueryBound_run_simulateQ_zero
    {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec ι₀}
    {α : Type}
    {oa : OracleComp spec₀ α} {qb : ι₀ → ℕ} {seed : QuerySeed spec₀}
    (hqb : OracleComp.IsPerIndexQueryBound oa qb)
    (hseed : ∀ t, qb t ≤ (seed t).length) :
    OracleComp.IsPerIndexQueryBound ((simulateQ spec₀.seededOracle oa).run seed) 0 := by
  have h := isPerIndexQueryBound_run'_zero (oa := oa) (qb := qb) (seed := seed) hqb hseed
  rw [StateT.run'] at h
  exact (OracleComp.isPerIndexQueryBound_map_iff _ Prod.fst 0).mp h

/-- State-preserving variant of `isPerIndexQueryBound_run'_of_seedCoverage`: any uncovered
suffix of the seed becomes the residual budget in the result spec. -/
theorem isPerIndexQueryBound_run_simulateQ_of_seedCoverage
    {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec ι₀}
    {α : Type}
    {oa : OracleComp spec₀ α} {qb residual : ι₀ → ℕ} {seed : QuerySeed spec₀}
    (hqb : OracleComp.IsPerIndexQueryBound oa qb)
    (hcover : ∀ t, qb t - residual t ≤ (seed t).length) :
    OracleComp.IsPerIndexQueryBound ((simulateQ spec₀.seededOracle oa).run seed) residual := by
  have h := isPerIndexQueryBound_run'_of_seedCoverage (oa := oa) (qb := qb)
    (residual := residual) (seed := seed) hqb hcover
  rw [StateT.run'] at h
  exact (OracleComp.isPerIndexQueryBound_map_iff _ Prod.fst residual).mp h

end seededOracle
