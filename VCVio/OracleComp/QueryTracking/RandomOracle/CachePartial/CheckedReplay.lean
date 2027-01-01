/-
Copyright (c) 2026 Alexander Hicks, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
public import VCVio.OracleComp.SimSemantics.SimulateQ.Support

/-!
# Checked replay from partial answers

A partial answer function `g : QueryImpl spec Option` answers some queries and fails on the
others. Simulating a computation through `g` returns `some a` exactly when `g` answers every query
that the computation makes along the path fixed by those answers. The output `a` is then
determined by those answers. Since the computation may choose each query from earlier answers,
`g` needs answers only on that path, not on every query that the computation could make. For
example, an adaptive verifier may pick its second query from the answer to its first. A cache read
with `OracleSpec.QueryCache.toPartialImpl` is such a function, and
`VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial` states the corresponding lemmas for
caches.

This file replays a computation from partial answers and logs the queries the replay makes. A
successful replay gives the same output under every total answer function that extends `g`. A
total run and its log are recovered from partial answers that agree with the total answers on the
logged queries alone. `OracleComp.checkedReplay g check oa` keeps the output of the logged replay
only when the Boolean test `check` accepts the log. With this log a verifier can compare the
queries that the replay made with the query positions that the prover submitted. The argument
verifier makes this comparison in the interactive argument that Chiesa and Yogev build from an IOP
[CY24, Chapter 24].

## Main definitions

* `OracleComp.checkedReplay g check oa`: replay `oa` from the partial answers `g` with logging,
  and return the output only when `check` accepts the log.

## Main statements

* `OracleComp.simulateQ_eq_of_simulateQ_eq_some`: a successful replay from `g` gives the same
  output under every total answer function that extends `g`.
* `OracleComp.simulateQ_withQueryLog_eq_some_of_log`: partial answers that agree with a total
  answer function on the queries of its logged run replay that run, log included.
* `OracleComp.mem_support_of_simulateQ_eq_some`: the output of a successful replay is a possible
  output of the computation.
* `OracleComp.checkedReplay_eq_some_iff`: a checked replay returns `result` exactly when the
  logged replay returns `result` with a log that the check accepts.
* `OracleComp.simulateQ_eq_of_checkedReplay_eq_some`: a successful checked replay gives the
  output of the replay without logging.

## References

* [Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*, Version 1.2, Chapter 24,
  the construction in Section 24.1](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L16998-L17059).
-/

public section

open OracleSpec

universe u

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- If the partial answers `g` replay `oa` to `r`, then every total answer function `f` that
extends `g` runs `oa` to `r`. The computation may choose each query from earlier answers. This is
`OracleSpec.QueryCache.evalWithAnswerFn_eq_of_agreesWithFn` for the cache
`OracleSpec.QueryCache.ofFn g`. -/
theorem simulateQ_eq_of_simulateQ_eq_some (g : QueryImpl spec Option) (f : QueryImpl spec Id)
    (hfg : ∀ q u, g q = some u → f q = u) (oa : OracleComp spec α) :
    ∀ r, simulateQ g oa = some r → (simulateQ f oa : Id α) = r := fun _ h =>
  QueryCache.evalWithAnswerFn_eq_of_agreesWithFn (cache := QueryCache.ofFn fun q => g q)
    (fun q u hq => hfg q u hq) oa h

/-- Let `f` be a total answer function. If the partial answers `g` agree with `f` on every query
in the log of the run of `oa` under `f`, then the logged replay of `oa` from `g` returns the output
and the log of that run. -/
theorem simulateQ_withQueryLog_eq_some_of_log (g : QueryImpl spec Option)
    (f : QueryImpl spec Id) (oa : OracleComp spec α) :
    (∀ e ∈ ((simulateQ f.withLogging oa).run : α × QueryLog spec).2, g e.1 = some (f e.1)) →
    simulateQ g oa.withQueryLog =
      some ((simulateQ f.withLogging oa).run : α × QueryLog spec) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _; rfl
  | query_bind t k ih =>
      intro h
      have hrun : ((simulateQ f.withLogging (liftM (spec.query t) >>= k)).run :
            α × QueryLog spec) =
          (((simulateQ f.withLogging (k (f t))).run : α × QueryLog spec).1,
            ⟨t, f t⟩ :: ((simulateQ f.withLogging (k (f t))).run : α × QueryLog spec).2) := by
        simp [simulateQ_bind, QueryImpl.withLogging]
        rfl
      rw [hrun] at h ⊢
      have h0 := h ⟨t, f t⟩ (by simp)
      have hk := ih (f t) (fun e he => h e (by simp [he]))
      rw [withQueryLog, ← OracleSpec.loggingOracle, run_simulateQ_loggingOracle_query_bind,
        simulateQ_bind, simulateQ_spec_query]
      dsimp only at h0
      rw [h0]
      simp only [Option.bind_eq_bind, Option.bind_some, simulateQ_map]
      rw [withQueryLog, ← OracleSpec.loggingOracle] at hk
      rw [hk]
      rfl

/-- The output of a successful replay of `oa` from the partial answers `g` is a possible output
of `oa`. -/
theorem mem_support_of_simulateQ_eq_some (g : QueryImpl spec Option) (oa : OracleComp spec α)
    {r : α} (h : simulateQ g oa = some r) : r ∈ support oa := by
  apply support_simulateQ_subset g oa
  rw [h, MonadAttach.Option.support_some]
  exact Set.mem_singleton r

/-- Replay `oa` from the partial answers `g` and log its queries, then return the output only when
`check` accepts the log. The log lists the queries and their answers in execution order, repeated
queries included. -/
@[expose] def checkedReplay (g : QueryImpl spec Option) (check : QueryLog spec → Bool)
    (oa : OracleComp spec α) : Option α := do
  let (result, log) ← simulateQ g oa.withQueryLog
  if check log then some result else none

/-- A checked replay returns `result` exactly when the logged replay returns `result` with a log
that `check` accepts. A caller can use this log to account for the queries that it checked. -/
theorem checkedReplay_eq_some_iff (g : QueryImpl spec Option) (check : QueryLog spec → Bool)
    (oa : OracleComp spec α) (result : α) :
    checkedReplay g check oa = some result ↔
      ∃ log, simulateQ g oa.withQueryLog = some (result, log) ∧ check log = true := by
  unfold checkedReplay
  cases simulateQ g oa.withQueryLog with
  | none => simp
  | some pair =>
    obtain ⟨value, log⟩ := pair
    cases h : check log <;> simp [h]

/-- Dropping the log of the logged replay of `oa` from the partial answers `g` gives the replay
without logging. Both fail on the same missing answer. -/
theorem simulateQ_eq_map_fst_withQueryLog (g : QueryImpl spec Option) (oa : OracleComp spec α) :
    simulateQ g oa = Prod.fst <$> simulateQ g oa.withQueryLog := by
  rw [← simulateQ_map, withQueryLog, ← OracleSpec.loggingOracle,
    loggingOracle.fst_map_run_simulateQ]

/-- If the checked replay of `oa` from the partial answers `g` returns `result`, then the replay
of `oa` from `g` without logging also returns `result`. -/
theorem simulateQ_eq_of_checkedReplay_eq_some (g : QueryImpl spec Option)
    (check : QueryLog spec → Bool) (oa : OracleComp spec α) {result : α}
    (h : checkedReplay g check oa = some result) : simulateQ g oa = some result := by
  obtain ⟨log, hlog, _⟩ := (checkedReplay_eq_some_iff g check oa result).mp h
  rw [simulateQ_eq_map_fst_withQueryLog, hlog]
  rfl

end OracleComp
