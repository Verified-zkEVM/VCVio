/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Resumption.Truncate
public import ToMathlib.MeasureTheory.Measure.Monotone
public import VCVio.EvalDist.MeasureSemantics

/-!
# Measure semantics of resumptions

PolyFun's `PFunctor.Resumption P β` represents computations that may make infinitely many
visible queries and never return. This file gives them output distributions, with each query
answered by the distribution given by `P.AnswerMeasure`. It builds them from
`Resumption.truncate k`, which runs a computation for at most `k` visible queries.

`truncateMeasure k computation` is a measure on `Option β`, where `none` records that the
computation did not return within `k` visible queries. When the answer types are discrete it is a
probability measure (`isProbabilityMeasure_truncateMeasure`). `outputMeasure k computation`
discards the `none` mass and keeps the values returned within `k` queries; its total mass is at
most one. `returnedMeasure computation` is the supremum over `k` of these measures, the
distribution of returned values with no bound on the number of queries. Its missing mass is the
probability that the computation never returns.

## Main definitions

* `PFunctor.Resumption.truncateMeasure k computation`: the distribution on `Option β` of the
  computation cut off after `k` visible queries.
* `PFunctor.Resumption.outputMeasure k computation`: the measure of the values returned within
  `k` visible queries.
* `PFunctor.Resumption.returnedMeasure computation`: the supremum over `k` of
  `outputMeasure k computation`, for discrete answer types.

## Main statements

* `PFunctor.Resumption.monotone_outputMeasure`: `outputMeasure k computation` increases with `k`.
* `PFunctor.Resumption.returnedMeasure_apply`: on a measurable event, `returnedMeasure` is the
  supremum of the probabilities of the event under `outputMeasure k`.
* `PFunctor.Resumption.returnedMeasure_apply_univ_le_one`: `returnedMeasure` has total mass at
  most one.
* `PFunctor.Resumption.returnedMeasure_toResumption`: for a finite program `c : FreeM P α` with a
  bound on its number of queries, `returnedMeasure` of `c` viewed as a resumption is the measure
  `FreeM.denote c` of `c`.

## Implementation notes

The cut-off measure `truncateMeasure` and the returned-output measures are kept separate. A
computation that never returns is not a failed ordinary result: the returned-output measures
record it as missing mass rather than as an outcome.

This file defines no measure on infinite traces. Such a measure is not determined by treating an
arbitrary Lean continuation as measurable. It would be built from a measurable coalgebra with
Mathlib kernels and the Ionescu–Tulcea theorem, and its finite marginals would have to agree with
the measures in this file.
-/

@[expose] public section

open MeasureTheory

universe u uA

namespace PFunctor.Resumption

variable {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure]
  {β : Type u}

/-- The distribution on `Option β` of `computation` run for at most `k` visible queries: `some b`
when it returns `b` within `k` queries, and `none` when it reaches a further query. -/
noncomputable def truncateMeasure [MeasurableSpace β] (k : ℕ)
    (computation : Resumption P β) : Measure (Option β) :=
  FreeM.denote (truncate k computation)

/-- The submeasure of values returned within `k` visible queries. Cutoff mass is discarded. -/
noncomputable def outputMeasure [MeasurableSpace β] (k : ℕ)
    (computation : Resumption P β) : Measure β :=
  (truncateMeasure k computation).dropNone

@[simp]
theorem truncateMeasure_pure [MeasurableSpace β] (k : ℕ) (result : β) :
    truncateMeasure k (pure (p := P) result) = Measure.dirac (some result) := by
  simp [truncateMeasure]

@[simp]
theorem truncateMeasure_query_zero [MeasurableSpace β] (position : P.A)
    (next : P.B position → Resumption P β) :
    truncateMeasure 0 (query position next) = Measure.dirac none := by
  simp [truncateMeasure]

@[simp]
theorem outputMeasure_pure [MeasurableSpace β] (k : ℕ) (result : β) :
    outputMeasure k (pure (p := P) result) = Measure.dirac result := by
  simp [outputMeasure]

@[simp]
theorem outputMeasure_query_zero [MeasurableSpace β] (position : P.A)
    (next : P.B position → Resumption P β) :
    outputMeasure 0 (query position next) = 0 := by
  simp [outputMeasure]

/-- After a visible query, successful output mass is the Giry bind of the answer measure with the
successful output mass of each continuation. -/
theorem outputMeasure_query_succ [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (k : ℕ) (position : P.A)
    (next : P.B position → Resumption P β) :
    outputMeasure (k + 1) (query position next) =
      Measure.bind (AnswerMeasure.toMeasure position) fun direction =>
        outputMeasure k (next direction) := by
  rw [outputMeasure, truncateMeasure, truncate_query_succ,
    FreeM.denote_liftBind _ _ Measurable.of_discrete.aemeasurable]
  unfold Measure.dropNone
  rw [Measure.bind_bind Measurable.of_discrete.aemeasurable
    Measure.measurable_dropNoneKernel.aemeasurable]
  rfl

/-- Every finite truncation has total mass one when oracle responses are discrete. -/
theorem isProbabilityMeasure_truncateMeasure [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (k : ℕ) (computation : Resumption P β) :
    IsProbabilityMeasure (truncateMeasure k computation) :=
  FreeM.isProbabilityMeasure_denote _

/-- Returned-output mass at finite fuel is at most one. -/
theorem outputMeasure_apply_univ_le_one [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (k : ℕ) (computation : Resumption P β) :
    outputMeasure k computation Set.univ ≤ 1 := by
  calc
    outputMeasure k computation Set.univ ≤ truncateMeasure k computation Set.univ :=
      Measure.dropNone_apply_univ_le _
    _ = 1 := (isProbabilityMeasure_truncateMeasure k computation).measure_univ

/-! ## The returned-output limit -/

/-- Returned-output mass grows monotonically as more visible queries are observed. -/
theorem outputMeasure_le_succ [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (k : ℕ) (computation : Resumption P β) :
    outputMeasure k computation ≤ outputMeasure (k + 1) computation := by
  induction k generalizing computation with
  | zero =>
      rcases hdest : dest computation with result | node
      · have hcomputation : computation = pure (p := P) result :=
          eq_of_dest_eq (by simpa using hdest)
        subst computation
        simp
      · have hcomputation : computation = query node.fst node.snd :=
          eq_of_dest_eq (by simpa using hdest)
        subst computation
        rw [outputMeasure_query_zero]
        exact bot_le
  | succ k ih =>
      rcases hdest : dest computation with result | node
      · have hcomputation : computation = pure (p := P) result :=
          eq_of_dest_eq (by simpa using hdest)
        subst computation
        simp
      · have hcomputation : computation = query node.fst node.snd :=
          eq_of_dest_eq (by simpa using hdest)
        subst computation
        rw [outputMeasure_query_succ, outputMeasure_query_succ]
        gcongr with direction
        · exact Measurable.of_discrete.aemeasurable
        · exact Measurable.of_discrete.aemeasurable
        · exact ih (node.snd direction)

/-- The finite returned-output observations form an increasing sequence of measures. -/
theorem monotone_outputMeasure [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (computation : Resumption P β) :
    Monotone fun k => outputMeasure k computation :=
  monotone_nat_of_le_succ fun k => outputMeasure_le_succ k computation

/-- The fuel-free measure of returned values. Divergence is represented by missing total mass. -/
noncomputable def returnedMeasure [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (computation : Resumption P β) : Measure β :=
  ⨆ k, outputMeasure k computation

@[simp]
theorem returnedMeasure_pure [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (result : β) :
    returnedMeasure (pure (p := P) result) = Measure.dirac result := by
  simp [returnedMeasure]

/-- Every finite observation is below the returned-output limit. -/
theorem outputMeasure_le_returnedMeasure [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (k : ℕ) (computation : Resumption P β) :
    outputMeasure k computation ≤ returnedMeasure computation :=
  le_iSup (fun fuel => outputMeasure fuel computation) k

/-- On a measurable event, the returned-output measure is the supremum of its finite-fuel
probabilities. -/
theorem returnedMeasure_apply [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (computation : Resumption P β) (event : Set β)
    (hEvent : MeasurableSet event) :
    returnedMeasure computation event = ⨆ k, outputMeasure k computation event :=
  Measure.iSup_apply_of_monotone _ (monotone_outputMeasure computation) event hEvent

/-- The fuel-free returned-output denotation is a subprobability measure. -/
theorem returnedMeasure_apply_univ_le_one [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace β] (computation : Resumption P β) :
    returnedMeasure computation Set.univ ≤ 1 := by
  rw [returnedMeasure_apply computation Set.univ MeasurableSet.univ]
  exact iSup_le fun k => outputMeasure_apply_univ_le_one k computation

section FinitePrograms

variable {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)]
  [∀ a, DiscreteMeasurableSpace (P.B a)] [P.AnswerMeasure]
  {α : Type u} [MeasurableSpace α]

/-- Truncation beyond a total query bound returns the finite program with no cutoff. -/
theorem truncateMeasure_toResumption (c : FreeM P α) {k : ℕ}
    (h : c.IsTotalRollBound k) :
    Resumption.truncateMeasure k (FreeM.toResumption c) = (FreeM.denote c).map some := by
  rw [Resumption.truncateMeasure,
    Resumption.truncate_toResumption_eq_map_some h,
    FreeM.denote_map_of_measurable c some Option.measurable_some]

/-- Beyond a total query bound, returned outputs have exactly the finite-program measure. -/
theorem outputMeasure_toResumption (c : FreeM P α) {k : ℕ}
    (h : c.IsTotalRollBound k) :
    Resumption.outputMeasure k (FreeM.toResumption c) = FreeM.denote c := by
  rw [Resumption.outputMeasure, truncateMeasure_toResumption c h, Measure.dropNone_map_some]

/-- The limiting output measure agrees with the denotation of a uniformly bounded program. -/
theorem returnedMeasure_toResumption (c : FreeM P α) {k : ℕ}
    (h : c.IsTotalRollBound k) :
    Resumption.returnedMeasure (FreeM.toResumption c) = FreeM.denote c := by
  apply le_antisymm
  · apply iSup_le
    intro j
    calc
      Resumption.outputMeasure j (FreeM.toResumption c) ≤
          Resumption.outputMeasure (max j k) (FreeM.toResumption c) :=
        Resumption.monotone_outputMeasure _ (le_max_left j k)
      _ = FreeM.denote c := outputMeasure_toResumption c (h.mono (le_max_right j k))
  · rw [← outputMeasure_toResumption c h]
    exact Resumption.outputMeasure_le_returnedMeasure k _

end FinitePrograms

end PFunctor.Resumption
