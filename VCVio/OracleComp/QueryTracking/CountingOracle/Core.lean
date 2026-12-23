/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.PFunctor.Handler.Charge
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.QueryTracking.Tracing.Core

/-!
# Query counting and query cost

This file defines handlers that charge a cost for each oracle query and accumulate the charges in
a writer monad. The charge for a query `t` is `costFn t`, a function of the query input alone.
These handlers count or weigh oracle queries; they do not measure the time a computation spends
between queries or the time a handler takes to answer one.

The handler transformer `QueryImpl.withCost so costFn` answers each query `t` like `so` and first
writes `costFn t` into a `WriterT ω` layer over the base monad, for any monoid `ω`.
`QueryImpl.withCounting` is the special case that adds one query at `t` to a count
`OracleSpec.QueryCount ι` in an additive writer. Applying a transformer to the forwarding handler
`QueryImpl.id' spec` gives an oracle that runs a computation against its own oracles and records
its cost: `costOracle costFn` and `OracleSpec.countingOracle`. Mapping `Prod.fst` over an
instrumented run recovers the run with the original handler. Security proofs use the counting
oracle to bound how many queries a computation, such as an adversary, makes at each index on every
execution.

## Main definitions

* `QueryImpl.withCost`: answers each query `t` like the given handler and first writes the charge
  `costFn t` into a `WriterT ω` layer.
* `QueryImpl.withAddCost`: the same with additive charges, in an `AddWriterT ω` layer.
* `costOracle`: `(QueryImpl.id' spec).withCost costFn`; runs a computation against its own oracles
  and records the product of its query charges.
* `QueryImpl.withCounting`: answers each query `t` like the given handler and first adds one query
  at `t` to an `AddWriterT (OracleSpec.QueryCount ι)` count.
* `OracleSpec.countingOracle`: `(QueryImpl.id' spec).withCounting`; runs a computation against its
  own oracles and records how many times it queried each index.
* `countingOracle.simulate`: runs a computation under `OracleSpec.countingOracle` and adds a
  starting count to the recorded count.

## Main statements

* `QueryImpl.fst_map_run_withCost`: dropping the cost from `simulateQ (so.withCost costFn) mx`
  recovers `simulateQ so mx`.
* `QueryImpl.withAddCost_eq_withChargeW`: over a lawful monad, `impl.withAddCost costFn` is
  `QueryImpl.ofHandler (impl.toHandler.withChargeW costFn)`, PolyFun's charge writer on `impl`.
* `QueryImpl.run_simulateQ_withCost_const_one`: when every charge is `1`, the cost is always `1`.
* `QueryImpl.fst_map_runAdd_withCounting`: dropping the count recovers `simulateQ so mx`.
* `costOracle.fst_map_run_simulateQ`, `countingOracle.fst_map_run_simulateQ`: dropping the cost
  or the count from a run under `costOracle costFn` or `OracleSpec.countingOracle` recovers `oa`.
* `countingOracle.mem_support_simulate_iff`: the reachable results from a starting count `qc` are
  the reachable results from `0` with `qc` added to the count.
* `countingOracle.mem_support_simulate_zero_iff_path`: the reachable results from `0` are the
  outputs of the completed paths of `oa`, each with the number of queries its path makes at every
  index.
* `countingOracle.mem_support_simulate_queryBind_iff`: `z` is a reachable result of
  `query t >>= oa` exactly when its count at `t` is nonzero and, with one query at `t` removed, it
  is a reachable result of `oa u` for some answer `u`.
* `countingOracle.exists_mem_support_of_mem_support`: every possible output of `oa` occurs, with
  some count, among the results of the counting run.

## Implementation notes

`QueryImpl.withCost` is `QueryImpl.withTraceBefore costFn`: it writes the charge before it runs
the handler, and the writer multiplies the charges in execution order. An abort in the base monad
can discard the whole writer result, including the charges written before the abort.

`QueryImpl.withCounting` writes into `AddWriterT (OracleSpec.QueryCount ι) m`, which is
`WriterT (Multiplicative (OracleSpec.QueryCount ι)) m`. Use `AddWriterT.runAdd` to read the count
as an ordinary `OracleSpec.QueryCount ι` with pointwise addition.

A cost trace reads only the query input. `QueryImpl.withCost` and `costOracle` therefore let the
index universe differ from the response universe. A query count is a value in the writer, which
shares the universe of the results. `QueryImpl.withCounting` and `OracleSpec.countingOracle` take
the index type in the response universe.
-/

public section

open OracleSpec OracleComp

universe uι u v w

open scoped OracleSpec.PrimitiveQuery

/-! ## Cost traces

A cost trace reads only the query input, so the index universe `uι` is independent of the
response universe `u`, which the writer shares with the results. -/

section CostTrace

variable {ι : Type uι} {spec : OracleSpec.{uι, u} ι} {α β γ : Type u}

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

section withCost

variable {ω : Type u} [Monoid ω]

/-- `so.withCost costFn` answers each query `t` like `so` and first writes the charge `costFn t`
into a `WriterT ω` layer. The charge depends only on the query input `t`: it does not see the
answer, and it does not measure the work the program does between queries. Run it with
`(simulateQ (so.withCost costFn) oa).run : m (α × ω)`; the writer output is the product of the
charges in execution order. The definition is `so.withTraceBefore costFn`.

With `WriterT ω Option`, a failing call returns `none` and discards the accumulated log.
With the transformers in the other order,
`OptionT (WriterT ω Id)` can return `(none, w)` with the charges accumulated before failure.

The same run collects a side-channel trace at query boundaries. For example, emitting one label per
query in a free monoid records the sequence of labels. A `Unit`-valued trace is always `()`
when returned, even for a program that makes no queries. To record an observation elsewhere
in the program, emit an event with `observe` and collect it with `runObs`.

The trace lives in an arbitrary monoid. For additive charges over a lawful monad,
`QueryImpl.withAddCost` records them in `Multiplicative ω`, where the instrumentation is
PolyFun's charge writer `PFunctor.Handler.withChargeW` (`QueryImpl.withAddCost_eq_withChargeW`). -/
@[expose] def withCost (so : QueryImpl spec m) (costFn : spec.Domain → ω) :
    QueryImpl spec (WriterT ω m) :=
  so.withTraceBefore costFn

lemma withCost_eq_withTraceBefore (so : QueryImpl spec m) (costFn : spec.Domain → ω) :
    so.withCost costFn = so.withTraceBefore costFn := rfl

@[simp, grind =]
lemma withCost_apply (so : QueryImpl spec m) (costFn : spec.Domain → ω)
    (t : spec.Domain) :
    so.withCost costFn t = (do tell (costFn t); so t) := by
  exact withTraceBefore_apply so costFn t

/-- Dropping the accumulated cost recovers the simulation with `so` in the base monad. -/
lemma fst_map_run_withCost [LawfulMonad m]
    (so : QueryImpl spec m) (costFn : spec.Domain → ω) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withCost costFn) mx).run = simulateQ so mx :=
  fst_map_run_withTraceBefore so costFn mx

/-- When every query costs the monoid identity `1`, the trace is always `1`,
so `withCost` is a no-op up to pairing with `1`. -/
@[simp]
lemma run_simulateQ_withCost_const_one [LawfulMonad m]
    (so : QueryImpl spec m) (mx : OracleComp spec α) :
    (simulateQ (so.withCost (fun _ => (1 : ω))) mx).run =
      (·, 1) <$> simulateQ so mx :=
  run_simulateQ_withTraceBefore_const_one so mx

/-- The simulation has the same possible return values after dropping the cost. This follows
by applying `support` to `fst_map_run_withCost`. -/
lemma support_fst_run_withCost [LawfulMonad m] [MonadAttach m]
    (so : QueryImpl spec m) (costFn : spec.Domain → ω) (mx : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (so.withCost costFn) mx).run) =
      support (simulateQ so mx) :=
  support_fst_run_withTraceBefore so costFn mx

end withCost

end QueryImpl

/-- `costOracle costFn` runs a computation against its own oracles and records the product of its
query charges in a `WriterT ω` layer. It is `(QueryImpl.id' spec).withCost costFn`: each query `t`
writes `costFn t` and is then made unchanged. Run it with
`(simulateQ (costOracle costFn) oa).run : OracleComp spec (α × ω)`; dropping the cost gives back
`oa` (`costOracle.fst_map_run_simulateQ`). Its additive form is `addCostOracle`. -/
@[expose] def costOracle {ω : Type u} [Monoid ω] (costFn : spec.Domain → ω) :
    QueryImpl spec (WriterT ω (OracleComp spec)) :=
  (QueryImpl.id' spec).withCost costFn

/-- Pointwise behavior of the generic cost oracle. -/
@[simp]
lemma costOracle_apply {ω : Type u} [Monoid ω] (costFn : spec.Domain → ω)
    (t : spec.Domain) :
    costOracle costFn t =
      (do tell (costFn t); liftM (liftM (spec.query t) : OracleComp spec _)) := by
  rw [costOracle, QueryImpl.withCost_apply, QueryImpl.id'_apply]

namespace costOracle

variable {ω : Type u} [Monoid ω]

/-- Dropping the cost from a run under `costOracle costFn` recovers `oa`. -/
@[simp]
lemma fst_map_run_simulateQ (costFn : spec.Domain → ω) (oa : OracleComp spec α) :
    Prod.fst <$> (simulateQ (costOracle costFn) oa).run = oa := by
  rw [costOracle, QueryImpl.fst_map_run_withCost, simulateQ_id']
lemma support_run_simulateQ
    (costFn : spec.Domain → ω) (oa : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (costOracle costFn) oa).run) = support oa := by
  rw [fst_map_run_simulateQ]

end costOracle

end CostTrace

namespace QueryImpl

variable {ι : Type uι} {spec : OracleSpec.{uι, u} ι} {m : Type u → Type v} [Monad m]

/-- `impl.withAddCost costFn` answers each query `t` like `impl` and first adds the charge
`costFn t` to an additive cost in an `AddWriterT ω` layer. The charge depends only on the query
input; it does not measure the work the program does between queries. Read the result and the
total cost with `(simulateQ (impl.withAddCost costFn) oa).runAdd : m (α × ω)`. The definition is
`impl.withCost` with the charge `Multiplicative.ofAdd (costFn t)`. -/
@[expose] def withAddCost {ω : Type u} [AddMonoid ω]
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) :
    QueryImpl spec (AddWriterT ω m) :=
  QueryImpl.withCost (spec := spec) (m := m) impl
    (fun t ↦ Multiplicative.ofAdd (costFn t))

/-- Over a lawful monad, additive cost instrumentation is PolyFun's charge writer: each query
writes its charge before the implementation runs. -/
theorem withAddCost_eq_withChargeW [LawfulMonad m] {ω : Type u} [AddMonoid ω]
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) :
    impl.withAddCost costFn = ofHandler (impl.toHandler.withChargeW costFn) :=
  congrArg ofHandler (PFunctor.Handler.withChargeW_eq_withTraceBefore impl.toHandler costFn).symm

end QueryImpl

/-! ## Per-index query counting

A query count `QueryCount ι` is written into a writer over the response universe, so here the
index shares that universe. -/

section Counting

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α β γ : Type u}

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

/-- `so.withCounting` answers each query `t` like `so` and first adds one query at `t` to a count
`QueryCount ι`, which maps each index to a natural number. It is `so.withAddCost QueryCount.single`,
written into `AddWriterT (QueryCount ι) m`. Read the count
with `(simulateQ so.withCounting oa).runAdd : m (α × QueryCount ι)`. Counting happens before
the implementation runs; failure in the base monad can discard the writer result. -/
@[expose] def withCounting [DecidableEq ι] (so : QueryImpl spec m) :
    QueryImpl spec (AddWriterT (QueryCount ι) m) :=
  so.withAddCost QueryCount.single

@[simp, grind =]
lemma withCounting_apply [DecidableEq ι] (so : QueryImpl spec m) (t : spec.Domain) :
    so.withCounting t = (do AddWriterT.addTell (QueryCount.single t); so t) := by
  exact withCost_apply so (fun t => Multiplicative.ofAdd (QueryCount.single t)) t

lemma withCounting_eq_withCost [DecidableEq ι] (so : QueryImpl spec m) :
    so.withCounting = so.withCost (fun t => Multiplicative.ofAdd (QueryCount.single t)) := rfl

lemma fst_map_run_withCounting [DecidableEq ι] [LawfulMonad m]
    (so : QueryImpl spec m) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withCounting) mx).run = simulateQ so mx :=
  fst_map_run_withCost so _ mx

/-- Forgetting the additive query count preserves the underlying computation. -/
lemma fst_map_runAdd_withCounting [DecidableEq ι] [LawfulMonad m]
    (so : QueryImpl spec m) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ so.withCounting mx).runAdd = simulateQ so mx := by
  rw [AddWriterT.fst_map_runAdd, fst_map_run_withCounting]

end QueryImpl

/-- `spec.countingOracle` runs a computation against its own oracles and records how many times
it queried each index. It is `(QueryImpl.id' spec).withCounting`: each query `t` adds one at `t`
to a count `QueryCount ι` and is then made unchanged. Run it with
`(simulateQ spec.countingOracle oa).runAdd : OracleComp spec (α × QueryCount ι)`; dropping the
count gives back `oa` (`countingOracle.fst_map_run_simulateQ`). The count is a function from
indices to counts, which is finer than a single total. -/
@[expose] def OracleSpec.countingOracle [DecidableEq ι] :
    QueryImpl spec (AddWriterT (QueryCount ι) (OracleComp spec)) :=
  (QueryImpl.id' spec).withCounting

/-- Pointwise behavior of the per-index counting oracle. -/
@[simp]
lemma OracleSpec.countingOracle_apply [DecidableEq ι] (t : spec.Domain) :
    spec.countingOracle t =
      (do
        AddWriterT.addTell (QueryCount.single t)
        liftM (liftM (spec.query t) : OracleComp spec _)) := by
  rw [OracleSpec.countingOracle, QueryImpl.withCounting_apply, QueryImpl.id'_apply]

lemma countingOracle_eq_costOracle [DecidableEq ι] :
    spec.countingOracle = costOracle (fun t => Multiplicative.ofAdd (QueryCount.single t)) := rfl

namespace countingOracle

variable [DecidableEq ι]

/-- Dropping the count from a run under `OracleSpec.countingOracle` recovers `oa`. -/
@[simp]
lemma fst_map_run_simulateQ (oa : OracleComp spec α) :
    Prod.fst <$> (simulateQ countingOracle oa).run = oa := by
  rw [countingOracle, QueryImpl.fst_map_run_withCounting, simulateQ_id']

@[simp]
lemma run_simulateQ_bind_fst (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    ((simulateQ countingOracle oa).run >>= fun x => ob x.1) = oa >>= ob := by
  rw [← bind_map_left Prod.fst, fst_map_run_simulateQ]

lemma support_fst_map_run_simulateQ {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} [DecidableEq ι₀]
    {α : Type} (oa : OracleComp spec₀ α) :
    support (Prod.fst <$> (simulateQ (spec₀.countingOracle) oa).run) = support oa := by
  rw [fst_map_run_simulateQ]

section support

/-- `simulate oa qc` runs `oa` under `OracleSpec.countingOracle` and returns each result with
the recorded count plus the starting count `qc`. -/
@[expose] def simulate (oa : OracleComp spec α) (qc : QueryCount ι) :
    OracleComp spec (α × QueryCount ι) :=
  Prod.map id (qc + ·) <$> (simulateQ countingOracle oa).runAdd

lemma simulate_eq_map_simulate_zero (oa : OracleComp spec α) (qc : QueryCount ι) :
    simulate oa qc = Prod.map id (qc + ·) <$> simulate oa 0 := by
  simp only [simulate, Functor.map_map]
  congr 1
  funext ⟨x, q⟩
  simp

/-- We can always reduce simulation with counting to start with `0`,
and add the initial count back at the end. -/
lemma support_simulate (oa : OracleComp spec α) (qc : QueryCount ι) :
    support (simulate oa qc) = Prod.map id (qc + ·) '' support (simulate oa 0) := by
  rw [simulate_eq_map_simulate_zero]
  simp

/-- Reduce membership in support of simulation with counting to simulation starting from `0`. -/
lemma mem_support_simulate_iff (oa : OracleComp spec α) (qc : QueryCount ι)
    (z : α × QueryCount ι) :
    z ∈ support (simulate oa qc) ↔
      ∃ qc', (z.1, qc') ∈ support (simulate oa 0) ∧ qc + qc' = z.2 := by
  rw [support_simulate]
  aesop

/-- The results of counting from `0` are the pairs of the output of a completed path of `oa` and
the number of queries that path makes at each index. -/
lemma mem_support_simulate_zero_iff_path (oa : OracleComp spec α) (z : α × QueryCount ι) :
    z ∈ support (simulate oa 0) ↔
      ∃ p : PFunctor.FreeM.Path oa,
        (PFunctor.FreeM.output oa p, PFunctor.FreeM.Path.charge QueryCount.single oa p) = z := by
  have h : support (simulateQ countingOracle oa).run =
      Set.range fun p : PFunctor.FreeM.Path oa =>
        (PFunctor.FreeM.output oa p,
          Multiplicative.ofAdd (PFunctor.FreeM.Path.charge QueryCount.single oa p)) := by
    rw [countingOracle, QueryImpl.withCounting, QueryImpl.withAddCost_eq_withChargeW]
    exact PFunctor.Handler.support_run_liftM_id_withChargeW _ oa
  rw [simulate, AddWriterT.runAdd, support_map, support_map, h]
  simp [Set.mem_image, Set.mem_range]

lemma mem_support_simulate_iff_of_le (oa : OracleComp spec α) (qc : QueryCount ι)
    (z : α × QueryCount ι) (hz : qc ≤ z.2) :
    z ∈ support (simulate oa qc) ↔ (z.1, z.2 - qc) ∈ support (simulate oa 0) := by
  rw [mem_support_simulate_iff oa qc z]
  refine ⟨?_, ?_⟩
  · rintro ⟨qc', hmem, hq⟩
    convert hmem using 2
    funext i
    have hqi : qc i + qc' i = z.2 i := congrFun hq i
    simpa [Pi.sub_apply, hqi] using (Nat.add_sub_cancel_left (qc i) (qc' i))
  · refine fun hmem => ⟨z.2 - qc, hmem, ?_⟩
    funext i
    simp [Pi.add_apply, Pi.sub_apply, Nat.add_sub_of_le (hz i)]

lemma le_of_mem_support_simulate {oa : OracleComp spec α} {qc : QueryCount ι}
    {z : α × QueryCount ι} (h : z ∈ support (simulate oa qc)) : qc ≤ z.2 := by
  obtain ⟨qc', _, hq⟩ := (mem_support_simulate_iff oa qc z).1 h
  exact fun i => le_of_le_of_eq (Nat.le_add_right _ _) (congrFun hq i)

section snd_map

lemma mem_support_snd_map_simulate_iff (oa : OracleComp spec α)
    (qc qc' : QueryCount ι) :
    qc' ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa qc) :
      OracleComp spec (QueryCount ι)) ↔
      ∃ qc'', ∃ x, (x, qc'') ∈ support (simulate oa 0) ∧ qc + qc'' = qc' := by
  simp only [support_map, Set.mem_image, Prod.exists, exists_eq_right]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨qc'', x, hmem, hq⟩ => ?_⟩
  · obtain ⟨qc'', hmem, hq⟩ := (mem_support_simulate_iff oa qc (x, qc')).1 hx
    exact ⟨qc'', x, hmem, hq⟩
  · exact ⟨x, (mem_support_simulate_iff oa qc (x, qc')).2 ⟨qc'', hmem, hq⟩⟩

lemma mem_support_snd_map_simulate_iff_of_le (oa : OracleComp spec α)
    {qc qc' : QueryCount ι} (hqc : qc ≤ qc') :
    qc' ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa qc) :
      OracleComp spec (QueryCount ι)) ↔
      qc' - qc ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa 0) :
        OracleComp spec (QueryCount ι)) := by
  rw [mem_support_snd_map_simulate_iff]
  simp only [support_map, Set.mem_image, Prod.exists, exists_eq_right]
  refine ⟨fun ⟨qc'', x, hmem, hq⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨qc' - qc, x, hx, ?_⟩⟩
  · convert hmem using 2
    funext i
    simp [Pi.sub_apply, ← congrFun hq i]
  · funext i
    simp [Pi.add_apply, Pi.sub_apply, Nat.add_sub_of_le (hqc i)]

lemma le_of_mem_support_snd_map_simulate {oa : OracleComp spec α}
    {qc qc' : QueryCount ι}
    (h : qc' ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa qc) :
      OracleComp spec (QueryCount ι))) : qc ≤ qc' := by
  obtain ⟨qc'', _, _, hq⟩ := (mem_support_snd_map_simulate_iff oa qc qc').1 h
  exact fun i => le_of_le_of_eq (Nat.le_add_right _ _) (congrFun hq i)

lemma sub_mem_support_snd_map_simulate {oa : OracleComp spec α}
    {qc qc' : QueryCount ι}
    (h : qc' ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa qc) :
      OracleComp spec (QueryCount ι))) :
    qc' - qc ∈ support (((fun z : α × QueryCount ι => z.2) <$> simulate oa 0) :
      OracleComp spec (QueryCount ι)) :=
  (mem_support_snd_map_simulate_iff_of_le (oa := oa)
    (hqc := le_of_mem_support_snd_map_simulate h)).1 h

end snd_map

lemma add_mem_support_simulate {oa : OracleComp spec α} {qc : QueryCount ι}
    {z : α × QueryCount ι} (hz : z ∈ support (simulate oa qc)) (qc' : QueryCount ι) :
    (z.1, z.2 + qc') ∈ support (simulate oa (qc + qc')) := by
  rcases (mem_support_simulate_iff oa qc z).1 hz with ⟨qc1, hmem, hq⟩
  refine (mem_support_simulate_iff oa (qc + qc') (z.1, z.2 + qc')).2 ?_
  refine ⟨qc1, hmem, ?_⟩
  funext i
  have hi : qc i + qc1 i = z.2 i := by simpa [Pi.add_apply] using congrFun hq i
  simp only [Pi.add_apply]
  omega

lemma add_right_mem_support_simulate_iff (oa : OracleComp spec α)
    (qc qc' : QueryCount ι) (x : α) :
    (x, qc + qc') ∈ support (simulate oa qc) ↔ (x, qc') ∈ support (simulate oa 0) := by
  rw [mem_support_simulate_iff]
  aesop

lemma add_left_mem_support_simulate_iff (oa : OracleComp spec α)
    (qc qc' : QueryCount ι) (x : α) :
    (x, qc' + qc) ∈ support (simulate oa qc) ↔ (x, qc') ∈ support (simulate oa 0) := by
  rw [add_comm qc' qc]
  exact add_right_mem_support_simulate_iff oa qc qc' x

lemma mem_support_simulate_pure_iff (x : α) (qc : QueryCount ι)
    (z : α × QueryCount ι) :
    z ∈ support (simulate (pure x : OracleComp spec α) qc) ↔ z = (x, qc) := by
  simp [simulate]

lemma apply_ne_zero_of_mem_support_simulate_queryBind {t : spec.Domain}
    {oa : spec.Range t → OracleComp spec α} {qc : QueryCount ι} {z : α × QueryCount ι}
    (hz : z ∈ support (simulate ((query t : OracleComp spec _) >>= oa) qc)) :
    z.2 t ≠ 0 := by
  obtain ⟨q0, hq0mem, hqsum⟩ :=
    (mem_support_simulate_iff (oa := ((query t : OracleComp spec _) >>= oa)) qc z).1 hz
  obtain ⟨u, b, _hb, hq0⟩ := (by
    simpa [simulate, countingOracle, QueryImpl.withCounting_apply] using hq0mem)
  have hqt : qc t + q0 t = z.2 t := congrFun hqsum t
  have hq0t : q0 t = QueryCount.single t t + b t := by
    simpa [Pi.add_apply] using (congrFun hq0 t).symm
  simp only [QueryCount.single, Pi.single_eq_same] at hq0t
  omega

lemma exists_mem_support_of_mem_support_simulate_queryBind {t : spec.Domain}
    {oa : spec.Range t → OracleComp spec α} {qc : QueryCount ι} {z : α × QueryCount ι}
    (hz : z ∈ support (simulate ((query t : OracleComp spec _) >>= oa) qc)) :
    ∃ u, (z.1, Function.update z.2 t (z.2 t - 1)) ∈ support (simulate (oa u) qc) := by
  obtain ⟨q0, hq0mem, hqsum⟩ :=
    (mem_support_simulate_iff (oa := ((query t : OracleComp spec _) >>= oa)) qc z).1 hz
  obtain ⟨u, b, hb, hq0⟩ := (by
    simpa [simulate, countingOracle, QueryImpl.withCounting_apply] using hq0mem)
  have hb0 : (z.1, b) ∈ support (simulate (oa u) 0) := by
    simpa [simulate, countingOracle] using hb
  refine ⟨u, (mem_support_simulate_iff (oa := oa u) qc
    (z := (z.1, Function.update z.2 t (z.2 t - 1)))).2 ⟨b, hb0, ?_⟩⟩
  funext j
  have hqj : qc j + q0 j = z.2 j := congrFun hqsum j
  have hq0j : q0 j = QueryCount.single t j + b j := by
    simpa [Pi.add_apply] using (congrFun hq0 j).symm
  rcases eq_or_ne j t with rfl | hj
  · simp only [Pi.add_apply, QueryCount.single, Pi.single_eq_same, Function.update_self]
      at hq0j ⊢
    omega
  · simp only [Pi.add_apply, QueryCount.single, Pi.single_eq_of_ne hj,
          Function.update_of_ne hj] at hq0j ⊢
    omega

/-- A result `z` is reachable for `query t >>= oa` from starting count `qc` exactly when its count
at `t` is nonzero and, with that count lowered by one, `z` is reachable for `oa u` from `qc` for
some answer `u`. -/
lemma mem_support_simulate_queryBind_iff (t : spec.Domain)
    (oa : spec.Range t → OracleComp spec α) (qc : QueryCount ι) (z : α × QueryCount ι) :
    z ∈ support (simulate ((query t : OracleComp spec _) >>= oa) qc) ↔
      z.2 t ≠ 0 ∧
      ∃ u, (z.1, Function.update z.2 t (z.2 t - 1)) ∈ support (simulate (oa u) qc) := by
  refine ⟨?_, ?_⟩
  · intro hz
    exact ⟨apply_ne_zero_of_mem_support_simulate_queryBind hz,
      exists_mem_support_of_mem_support_simulate_queryBind hz⟩
  · rintro ⟨hz0, hu⟩
    rcases hu with ⟨u, hu⟩
    rcases (mem_support_simulate_iff (oa := oa u) qc
      (z := (z.1, Function.update z.2 t (z.2 t - 1)))).1 hu with ⟨b, hb0, hbEq⟩
    have hbRun : (z.1, b) ∈ support ((simulateQ countingOracle (oa u)).runAdd) := by
      simpa [simulate] using hb0
    have hbRun' : (z.1, b) ∈
        support ((simulateQ (QueryImpl.id' spec).withCounting (oa u)).runAdd) := by
      simpa [countingOracle] using hbRun
    let q0 : QueryCount ι := QueryCount.single t + b
    have hq0mem : (z.1, q0) ∈ support (simulate ((query t : OracleComp spec _) >>= oa) 0) := by
      have hex :
          ∃ i a b', (a, b') ∈ support (simulateQ (QueryImpl.id' spec).withCounting (oa i)).runAdd ∧
            (a, QueryCount.single t + b') = (z.1, q0) :=
        ⟨u, z.1, b, hbRun', by simp [q0]⟩
      simpa [simulate, countingOracle, QueryImpl.withCounting_apply] using hex
    have hqsum : qc + q0 = z.2 := by
      funext j
      have hbEqj : qc j + b j = (Function.update z.2 t (z.2 t - 1)) j := by
        simpa [Pi.add_apply] using congrFun hbEq j
      rcases eq_or_ne j t with rfl | hj
      · have hzpos : 0 < z.2 j := Nat.pos_of_ne_zero hz0
        simp only [q0, Pi.add_apply, QueryCount.single, Pi.single_eq_same, Function.update_self]
          at hbEqj ⊢
        omega
      · simp only [q0, Pi.add_apply, QueryCount.single, Pi.single_eq_of_ne hj,
          Function.update_of_ne hj] at hbEqj ⊢
        omega
    exact (mem_support_simulate_iff (oa := ((query t : OracleComp spec _) >>= oa))
      qc z).2 ⟨q0, hq0mem, hqsum⟩

/-- Every possible output `x` of `oa` occurs, with some count, among the results of
`simulate oa qc`. -/
lemma exists_mem_support_of_mem_support {oa : OracleComp spec α} {x : α} (hx : x ∈ support oa)
    (qc : QueryCount ι) : ∃ qc', (x, qc') ∈ support (simulate oa qc) := by
  have hx' : x ∈ support (Prod.fst <$> (simulateQ countingOracle oa).runAdd) := by
    simpa [fst_map_run_simulateQ] using hx
  rw [support_map] at hx'
  obtain ⟨z, hz, rfl⟩ := hx'
  refine ⟨qc + z.2, (mem_support_simulate_iff (oa := oa) qc (z := (z.1, qc + z.2))).2
    ⟨z.2, ?_, rfl⟩⟩
  rw [simulate, support_map]
  exact ⟨z, hz, by simp [Prod.map]⟩

end support

end countingOracle

end Counting
