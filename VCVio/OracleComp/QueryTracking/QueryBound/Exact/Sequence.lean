/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound.Exact
public import ToMathlib.Control.Monad.Fold
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact query counts of finite sequences and folds

Lemmas about `OracleComp.QueryBound.ExactQueryCount`, defined in
`VCVio/OracleComp/QueryTracking/QueryBound/Exact.lean`, for two ways of running computations one
after another: `Fin.mOfFn`, which runs a finite family in order and returns the tuple of results,
and the monadic list fold `List.foldlM`.

## Main statements

* `OracleComp.QueryBound.ExactQueryCount.fin_mOfFn`: if each `f index` makes exactly `count index`
  queries, `Fin.mOfFn size f` makes exactly `∑ index, count index` queries.
* `OracleComp.QueryBound.ExactQueryCount.foldlM`: if every step makes exactly `count` queries, a
  fold over `items` makes exactly `items.length * count` queries. An item that occurs twice in
  `items` is counted twice. The item and state types may live in independent universes.
-/

public section
open scoped BigOperators
open OracleComp.QueryBound (ExactQueryCount)

namespace OracleComp.QueryBound.ExactQueryCount

/-- If each `f index` makes exactly `count index` queries, then `Fin.mOfFn size f`, which runs
`f 0`, ..., `f (size - 1)` in order, makes exactly `∑ index, count index` queries. -/
theorem fin_mOfFn.{i, a, r} {ι : Type i} {spec : OracleSpec.{i, a} ι} {α : Type r} {size : Nat} :
    ∀ (f : Fin size → OracleComp spec α) (count : Fin size → Nat),
      (∀ index, ExactQueryCount (f index) (count index)) →
      ExactQueryCount (Fin.mOfFn size f) (∑ index, count index) := by
  induction size with
  | zero =>
      intro f count hcount
      exact ExactQueryCount.pure (Fin.elim0 : Fin 0 → α)
  | succ size ih =>
      intro f count hcount
      rw [Fin.mOfFn_succ, Fin.sum_univ_succ]
      exact (hcount 0).bind _ _ fun first =>
        (ih _ _ fun index => hcount index.succ).bind _ 0 fun rest => .pure _

/-- If every step `f state item` makes exactly `count` queries, the fold
`items.foldlM f initial` makes exactly `items.length * count` queries: each item of the list,
repeated items included, is counted once per occurrence. -/
theorem foldlM.{i, a, r, t} {ι : Type i} {spec : OracleSpec.{i, a} ι}
    {Item : Type t} {State : Type r} (items : List Item)
    (f : State → Item → OracleComp spec State) (count : Nat) :
    (∀ state item, ExactQueryCount (f state item) count) → ∀ initial : State,
      ExactQueryCount (items.foldlM f initial) (items.length * count) := by
  intro hcount
  induction items with
  | nil =>
      intro initial
      rw [List.length_nil, Nat.zero_mul]
      exact .pure initial
  | cons item items ih =>
      intro initial
      rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact (hcount initial item).bind _ _ ih

end OracleComp.QueryBound.ExactQueryCount
