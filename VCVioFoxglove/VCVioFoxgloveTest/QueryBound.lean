/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxgloveExamples.MultiExtractability

/-! # Regressions: the query bound of the multi-extractability example

Two tests of the hypotheses of `cm_multiExtractable`.

* `t ≥ 2N` is needed.  With one commitment and a one-bit hash, the adversary `guess` makes no
  query, commits to `0`, and opens to a fixed opening.  The check's own query is fresh, so the
  commitment is valid with probability `1/2`, while the extractor saw an empty trace.  The
  displayed bound at `N = 1`, `t = 0` is `0` (`not_multiExtractionBound_zero`).
* The query bound is syntactic.  `thirdIfDiffer` repeats a query and makes a third query only
  when the two answers differ.  Under the random oracle they never differ
  (`lowerState_thirdIfDiffer`), yet the program is not a two-query program
  (`not_isTotalQueryBound_thirdIfDiffer`): `IsTotalQueryBound` counts every path. -/

public section

namespace Foxglove.Test

open Iris BI Interp OracleSpec OracleComp ProbSpace Examples.MultiExtractability

open scoped ENNReal

/-! ### `t ≥ 2N` is needed -/

section Guess

variable {ℓ s : ℕ}

/-- The opening `guess` reveals. -/
@[expose] def zeroOpening (ℓ s : ℕ) : Opening ℓ s :=
  (Vector.replicate ℓ false, Vector.replicate s false)

/-- An adversary making no query: it commits to `0` and opens to `zeroOpening`. -/
@[expose] def guess (ℓ s : ℕ) : Adversary 1 ℓ s 1 Unit where
  init := ()
  commit _ _ := pure (0#1, ())
  «open» _ := pure fun _ ↦ zeroOpening ℓ s

lemma isTotalQueryBound_guess : IsTotalQueryBound (guess ℓ s).run 0 := by
  rw [isTotalQueryBound_zero_iff]
  exact ⟨fun _ ↦ zeroOpening ℓ s, by simp [Adversary.run, guess, List.finRange_succ]⟩

/-- Against `guess` the game is one check: a fresh query compared with `0`. -/
lemma multiExtractGame_guess :
    multiExtractGame (guess ℓ s) (cmMultiExtractor 1 ℓ s)
      = (fun cm ↦ decide (cm = 0#1)) <$>
        ((hashSpec 1).query (encode ℓ s (zeroOpening ℓ s)) :
          OracleComp (hashSpec 1) (BitVec 1)) := by
  simp only [multiExtractGame, guess, cmMultiExtractor, searchTrace, List.findSome?_append,
    List.finRange_succ, Nat.reduceAdd, Fin.isValue, List.finRange_zero, List.map_nil,
    List.foldlM_cons, commitStep, withQueryLog_pure, List.nil_append, List.findSome?_nil,
    Option.none_or, bind_pure_comp, map_pure, List.foldlM_nil, bind_pure, check, commit,
    Functor.map_map, pure_bind, Bool.false_or]
  refine congrArg (· <$> _) (funext fun a ↦ ?_)
  simp

/-- Against `guess` the game is won with probability `1/2`. -/
theorem lawSt_guess_true :
    PMF.map Prod.fst (lawSt (multiExtractGame (guess ℓ s) (cmMultiExtractor 1 ℓ s)) ∅) true
      = 1 / 2 := by
  rw [multiExtractGame_guess, lawSt_map, lawSt_query]
  simp only [hashQueryLaw, QueryCache.empty_apply]
  rw [PMF.map_comp, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  change (PMF.unifFintype (BitVec 1)).toOuterMeasure {u | decide (u = 0#1) = true} = 1 / 2
  rw [show {u : BitVec 1 | decide (u = 0#1) = true} = {0#1} from by ext u; simp,
    PMF.toOuterMeasure_apply_singleton, PMF.unifFintype_apply, Fintype.card_bitVec]
  norm_num

/-- The same in VCVio's semantics: under the lazy random oracle `guess` wins with probability
`1/2`. -/
theorem prEvent_guess_true :
    Pr{let v ← (simulateQ (hashSpec 1).randomOracle
        (multiExtractGame (guess ℓ s) (cmMultiExtractor 1 ℓ s))).run ∅}[v.1 = true] = 1 / 2 := by
  rw [prEvent_randomOracle_run_map_eq _ _ Prod.fst, lawSt_guess_true]

/-- The bound of `cm_multiExtractable` at `N = 1`, `t = 0` is `0`, and it fails: the
hypothesis `t ≥ 2N` cannot be dropped. -/
theorem not_multiExtractionBound_zero :
    ¬MultiExtractionBound (cmMultiExtractor 1 ℓ s) 1 0
      (1 / 2 * (((0 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 1) + (1 : ℕ) * (0 : ℕ) / 2 ^ 1) := by
  intro h
  have h' := map_lawSt_of_wp Prod.fst (φ := fun μ ↦ μ true ≤ _)
    (h Unit (guess ℓ s) isTotalQueryBound_guess)
  rw [lawSt_guess_true] at h'
  norm_num at h'

end Guess

/-! ### The query bound is syntactic -/

section ThirdIfDiffer

/-- Repeat a query, and make a third query only when the two answers differ. -/
@[expose] def thirdIfDiffer (q q' : List Bool) : OracleComp (hashSpec 1) Unit := do
  let a ← (liftM ((hashSpec 1).query q) : OracleComp (hashSpec 1) (BitVec 1))
  let b ← (liftM ((hashSpec 1).query q) : OracleComp (hashSpec 1) (BitVec 1))
  if a = b then pure () else do
    let _ ← (liftM ((hashSpec 1).query q') : OracleComp (hashSpec 1) (BitVec 1))
    pure ()

/-- The path on which the answers differ makes three queries. -/
theorem not_isTotalQueryBound_thirdIfDiffer (q q' : List Bool) :
    ¬IsTotalQueryBound (thirdIfDiffer q q') 2 := by
  intro h
  unfold thirdIfDiffer at h
  rw [isTotalQueryBound_query_bind_iff] at h
  have h₁ := h.2 0#1
  rw [isTotalQueryBound_query_bind_iff] at h₁
  have h₂ := h₁.2 1#1
  rw [ite_eq_right (show ¬(0#1 : BitVec 1) = 1#1 by decide),
    isTotalQueryBound_query_bind_iff] at h₂
  exact absurd h₂.1 (by decide)

/-- Under the random oracle that path is never taken: the run makes one draw and no third
query. -/
theorem lowerState_thirdIfDiffer (q q' : List Bool) :
    lowerState ∅ (simulateQ (hashImpl 1) (thirdIfDiffer q q'))
      = sampleBits 1 >>= fun u ↦ pure ((), (∅ : Cache 1).cacheQuery q u) := by
  simp only [thirdIfDiffer, bind_pure_comp, simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_ite, simulateQ_pure,
    simulateQ_map, lowerState_bind, lowerState_hashImpl, QueryCache.empty_apply, bind_map_left,
    QueryCache.cacheQuery_self, pure_bind, ↓reduceIte, lowerState_pure]

end ThirdIfDiffer

end Foxglove.Test
