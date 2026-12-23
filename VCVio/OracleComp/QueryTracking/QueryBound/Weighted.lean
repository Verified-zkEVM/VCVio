/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.CostModel
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import PolyFun.Control.Monad.Hom.Writer
import PolyFun.PFunctor.Handler.Demand

/-! # Weighted budgets through handlers

A weighted budget is PolyFun's prefix charge bound `PFunctor.FreeM.IsChargeBound oa w W`: along
every path, each prefix of `oa` spends at most `W`, where a query at `t` costs `w t`. It charges a
query even when that query has no possible answer, so it is stronger than the completed-path bound
`WorstCaseCostBound`, which it implies (`worstCaseCostBound_of_isChargeBound`); the converse needs
every reachable query to have an answer and nonnegative costs
(`WorstCaseCostBound.toIsChargeBound`).
Predicate-targeted budgets are its indicator case (`isQueryBoundP_iff_isChargeBound`), and
budgets on several predicates, which may overlap, combine into one weighted budget
(`isChargeBound_of_predicates`, with disjoint kinds as `isChargeBound_of_per_kind`).

Through a handler whose every step stays within the charge of its query, the simulation stays
within the same budget. `isChargeBound_run_simulateQ` covers stateful handlers,
`isChargeBound_simulateQ` stateless ones, and `isChargeBound_run_run_simulateQ` and
`isChargeBound_writerT_run_simulateQ` the handlers of each kind that also write a log. The first
two are PolyFun's `IsChargeBound.run_liftM` and `IsChargeBound.liftM`, stated for `simulateQ`.
Erasing a log changes only the result of a run, so the other two follow from them. With counting
steps, a weighted budget of the source program becomes a query count of the simulation
(`isQueryBoundP_run_simulateQ_of_isChargeBound`).
A total count with a bound on each query's weight gives a weighted budget
(`isChargeBound_of_isTotalQueryBound`).
-/

public section

open OracleSpec

namespace OracleComp

universe u v w i j

variable {ι : Type i} {spec : OracleSpec.{i, u} ι} {α : Type u}

section Transfer

variable {ι' : Type j} {spec' : OracleSpec.{j, u} ι'} {ω : Type w}
  [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]

/-- A stateful handler whose every step stays within the charge of its query, from every state,
transfers a weighted budget from the source program to the simulation. -/
theorem isChargeBound_run_simulateQ {σ : Type u}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {c : ι → ω} {d : ι' → ω}
    (hstep : ∀ t s, PFunctor.FreeM.IsChargeBound ((impl t).run s) d (c t))
    {oa : OracleComp spec α} {W : ω} (h : PFunctor.FreeM.IsChargeBound oa c W) (s : σ) :
    PFunctor.FreeM.IsChargeBound ((simulateQ impl oa).run s) d W := by
  rw [simulateQ]
  exact PFunctor.FreeM.IsChargeBound.run_liftM impl.toHandler hstep h s

/-- A stateless handler whose every step stays within the charge of its query transfers a
weighted budget from the source program to the simulation. -/
theorem isChargeBound_simulateQ
    {impl : QueryImpl spec (OracleComp spec')} {c : ι → ω} {d : ι' → ω}
    (hstep : ∀ t, PFunctor.FreeM.IsChargeBound (impl t) d (c t))
    {oa : OracleComp spec α} {W : ω} (h : PFunctor.FreeM.IsChargeBound oa c W) :
    PFunctor.FreeM.IsChargeBound (simulateQ impl oa) d W := by
  rw [simulateQ]
  exact PFunctor.FreeM.IsChargeBound.liftM impl hstep h

/-- Suppose a handler writes a log, and each of its steps stays within the charge of its query.
Then the simulation stays within the weighted budget of the source program. -/
theorem isChargeBound_writerT_run_simulateQ {L : Type u} [EmptyCollection L] [Append L]
    {impl : QueryImpl spec (WriterT L (OracleComp spec'))} {c : ι → ω} {d : ι' → ω}
    (hstep : ∀ t, PFunctor.FreeM.IsChargeBound (impl t).run d (c t))
    {oa : OracleComp spec α} {W : ω} (h : PFunctor.FreeM.IsChargeBound oa c W) :
    PFunctor.FreeM.IsChargeBound (simulateQ impl oa).run d W := by
  -- Erasing the log changes only the result, so the stateless rule applies.
  let erase := WriterT.eraseHom (m := OracleComp spec') (∅ : L) (· ++ ·)
  rw [← PFunctor.FreeM.isChargeBound_map_iff' Prod.fst, simulateQ]
  change (erase (PFunctor.FreeM.liftM impl oa)).IsChargeBound d W
  rw [PFunctor.FreeM.liftM_natural]
  exact PFunctor.FreeM.IsChargeBound.liftM _
    (fun t => (PFunctor.FreeM.isChargeBound_map_iff' Prod.fst _).2 (hstep t)) h

/-- Suppose a stateful handler writes a log, and each of its steps stays within the charge of its
query, from every state. Then the simulation stays within the weighted budget of the source
program. -/
theorem isChargeBound_run_run_simulateQ {σ L : Type u} [EmptyCollection L] [Append L]
    {impl : QueryImpl spec (StateT σ (WriterT L (OracleComp spec')))}
    {c : ι → ω} {d : ι' → ω}
    (hstep : ∀ t s, PFunctor.FreeM.IsChargeBound ((impl t).run s).run d (c t))
    {oa : OracleComp spec α} {W : ω} (h : PFunctor.FreeM.IsChargeBound oa c W) (s : σ) :
    PFunctor.FreeM.IsChargeBound ((simulateQ impl oa).run s).run d W := by
  -- Erasing the log under the state changes only the result, so the stateful rule applies.
  let erase := StateT.mapHom (σ := σ)
    (WriterT.eraseHom (m := OracleComp spec') (∅ : L) (· ++ ·))
  have herase : erase (simulateQ impl oa) = simulateQ ⟨fun t => erase (impl t)⟩ oa :=
    PFunctor.FreeM.liftM_natural impl.toHandler erase oa
  rw [← PFunctor.FreeM.isChargeBound_map_iff' Prod.fst]
  change ((erase (simulateQ impl oa)).run s).IsChargeBound d W
  rw [herase]
  exact isChargeBound_run_simulateQ (impl := ⟨fun t => erase (impl t)⟩)
    (fun t s => (PFunctor.FreeM.isChargeBound_map_iff' Prod.fst _).2 (hstep t s)) h s

/-- Suppose each step of a stateful handler at `t` makes at most `cost t` queries that satisfy `p`,
from every state. Then a weighted budget `N` of the source program bounds the number of such
queries of the simulation by `N`. With `cost t = if p t then 1 else 0` this is
`IsQueryBoundP.simulateQ_run_StateT_of_step`. -/
theorem isQueryBoundP_run_simulateQ_of_isChargeBound {σ : Type u}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {p : ι' → Prop} [DecidablePred p] {cost : ι → ℕ}
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) p (cost t)) {oa : OracleComp spec α} {N : ℕ}
    (h : PFunctor.FreeM.IsChargeBound oa cost N) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) p N := by
  rw [isQueryBoundP_iff_isChargeBound]
  exact isChargeBound_run_simulateQ
    (fun t s => (isQueryBoundP_iff_isChargeBound _ _ _).1 (hstep t s)) h s

/-- Suppose each step of a handler that writes a log makes at most one query satisfying `q` at the
queries satisfying `p`, and none at the others. Then a `p`-budget of the source program is a
`q`-budget of the simulation. This is the `WriterT` counterpart of
`IsQueryBoundP.simulateQ_run_of_step`. -/
theorem IsQueryBoundP.simulateQ_run_writerT_of_step {L : Type u} [EmptyCollection L] [Append L]
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (WriterT L (OracleComp spec'))} {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n) (hstep_p : ∀ t, p t → IsQueryBoundP (impl t).run q 1)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (impl t).run q 0) :
    IsQueryBoundP (simulateQ impl oa).run q n :=
  isChargeBound_writerT_run_simulateQ (fun t => by
    by_cases ht : p t
    · simpa [ht] using! hstep_p t ht
    · simpa [ht] using! hstep_np t ht) h

end Transfer

/-- Budgets `n k` on query predicates `p k`, which may overlap, give the weighted budget
`∑ k, c k * n k` for the charge summing the weights `c k` of the predicates a query satisfies.
Queries satisfying no predicate are free. -/
theorem isChargeBound_of_predicates {K : Type v} [Fintype K]
    (p : K → ι → Prop) [∀ k, DecidablePred (p k)] (c n : K → ℕ) {oa : OracleComp spec α}
    (h : ∀ k, IsQueryBoundP oa (p k) (n k)) :
    PFunctor.FreeM.IsChargeBound oa (fun t => ∑ k, if p k t then c k else 0)
      (∑ k, c k * n k) := by
  have hv : PFunctor.FreeM.IsChargeBound oa (fun t k => if p k t then 1 else 0) n :=
    PFunctor.FreeM.isChargeBound_pi_iff.2 fun k => (isQueryBoundP_iff_isChargeBound _ _ _).1 (h k)
  simpa [mul_ite] using hv.price c (fun k => Nat.zero_le (c k))

/-- Per-kind query budgets give the weighted budget that charges `c k` for a query of kind `k`:
the sum of the costs times their respective budgets. -/
theorem isChargeBound_of_per_kind {K : Type v} [Fintype K] [DecidableEq K]
    (κ : ι → K) (c n : K → ℕ) {oa : OracleComp spec α}
    (h : ∀ k, IsQueryBoundP oa (fun t => κ t = k) (n k)) :
    PFunctor.FreeM.IsChargeBound oa (fun t => c (κ t)) (∑ k, c k * n k) := by
  simpa [Finset.sum_ite_eq] using isChargeBound_of_predicates (fun k t => κ t = k) c n h

/-- At most `N` queries, each of weight at most `B`, give the weighted budget `N * B`. -/
theorem isChargeBound_of_isTotalQueryBound {w : ι → ℕ} {B N : ℕ} {oa : OracleComp spec α}
    (hN : IsTotalQueryBound oa N) (hw : AllQueriesSatisfy oa fun t => w t ≤ B) :
    PFunctor.FreeM.IsChargeBound oa w (N * B) := by
  induction oa using OracleComp.inductionOn generalizing N with
  | pure x => exact PFunctor.FreeM.isChargeBound_pure x
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at hN
    rw [allQueriesSatisfy_query_bind_iff] at hw
    -- The first query costs at most `B`, and the rest makes at most `N - 1` queries.
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    refine (PFunctor.FreeM.isChargeBound_lift_bind_iff' (P := spec.toPFunctor) (c := w) t k).2
      ⟨by rw [zero_add, Nat.succ_mul]; omega, fun u => ?_⟩
    have hrest := (ih u (hN.2 u) (hw.2 u)).add_left (w t)
    rw [add_zero, Nat.add_sub_cancel] at hrest
    rw [zero_add]
    exact hrest.mono (by rw [Nat.succ_mul]; omega)

/-- Per-kind bounds imply the corresponding weighted worst-case cost bound. -/
theorem worstCaseCostBound_of_per_kind
    {K : Type v}
    [Fintype K] [DecidableEq K] (κ : ι → K) (c n : K → ℕ)
    {oa : OracleComp spec α}
    (h : ∀ k, IsQueryBoundP oa (fun t => κ t = k) (n k)) :
    WorstCaseCostBound oa (fun t => c (κ t)) (∑ k, c k * n k) :=
  worstCaseCostBound_of_isChargeBound (isChargeBound_of_per_kind κ c n h)

end OracleComp
