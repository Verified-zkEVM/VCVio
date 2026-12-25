/-
Copyright (c) 2026 Devon Tuma, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.PFunctor.Free.Cursor.Fork
public import ToCslib.Probability.UniformOn
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# Forking lemma for oracle computations

This file proves the probabilistic core of the forking lemma for a computation
`main : OracleComp spec α` whose oracle answers follow an answer distribution
`[OracleSpec.AnswerMeasure spec]`.

The fork `OracleComp.observedForkPair main i n observe` runs `main` once. If that run makes at
least `n + 1` queries with input `i`, the fork keeps the run up to its `n`-th such query
(counting from `0`), makes that query again and runs the rest of `main` a second time. The two
runs share the prefix: every query and answer before the forked query. They differ from the
forked query on: each run has its own answer to it and its own answers to all later queries.
The fork returns the outputs of both runs, each passed through `observe`, or `none` when the
first run makes at most `n` queries with input `i`.

`OracleComp.prEvent_sq_le_observedForkPair` is the forking-lemma inequality for the fixed index
`n`. Let `acc` be the probability that `observe` maps the output of `main` to `some value`. If
every run with that outcome makes the `n`-th query with input `i`, then both runs of the fork
have that outcome with probability at least `acc ^ 2`. A second group of results bounds the
probability that the two runs receive the same answer at the forked query: given the first run,
it is the probability of the first run's answer under the answer distribution of `i`, which is
`1 / |spec.Range i|` when that distribution is uniform.

## Main definitions

* `OracleComp.observedForkPair main i n observe`: run `main`, fork it at its `n`-th query with
  input `i`, and return the two observed outputs.
* `OracleComp.OutputSelectsOccurrence main i n observe value`: every run whose output `observe`
  maps to `some value` makes the `n`-th query with input `i`.
* `OracleComp.Cursor.withPath`, `OracleComp.Cursor.splitAtValid`, `OracleComp.Cursor.complete`,
  `OracleComp.Cursor.completeFork`, `OracleComp.Cursor.completeOccurrence`: the PolyFun
  operations of the same names on the query tree, stated for `OracleComp`.

## Main statements

* `OracleComp.prEvent_sq_le_observedForkPair`: `acc ^ 2` is at most the probability that both
  runs of the fork map to `some value`.
* `OracleComp.evalDist_map_answer_completeOccurrence`: when a run is completed from a prefix,
  the answer at the selected query is distributed as a fresh answer to `query i`.
* `OracleComp.prEvent_focusCollision_fork`: given the first run, the second run repeats its
  answer at the forked query with the probability of that answer.
* `OracleComp.prEvent_focusCollision_fork_le_of_uniform`: for uniform answers, this collision
  probability is at most `1 / |spec.Range i|`.

## Implementation notes

The answer distributions need not be uniform. Events are stated with `Pr{...}[...]` and need no
measurable-space instance on intermediate values such as paths and fork views.
-/

public section

open OracleSpec ENNReal MeasureTheory
open scoped PFunctor

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}

namespace Cursor

/-- Run `main` and return the path through its query tree that the run took. The output of `main`
can be read off the path with `PFunctor.FreeM.output`. This is `PFunctor.FreeM.withPath` as an
`OracleComp`. -/
@[expose, reducible]
def withPath (main : OracleComp spec α) : OracleComp spec (PFunctor.FreeM.Path main) :=
  ofFreeM (PFunctor.FreeM.withPath (toFreeM main))

@[simp] private theorem map_output_withPath (main : OracleComp spec α) :
    (PFunctor.FreeM.output main <$> withPath main : OracleComp spec α) = main :=
  PFunctor.FreeM.map_output_withPath main

/-- Run `main` up to, but not including, its `n`-th query with input `i` (counting from `0`).
The result is `found` with the prefix when the run makes that query, and `missing` with the
whole path otherwise. The attached proof of `PFunctor.FreeM.Cursor.Split.Valid` says that a
`missing` path makes at most `n` queries with input `i`. This is
`PFunctor.FreeM.Cursor.splitAtValid` as an `OracleComp`. -/
@[expose, reducible]
def splitAtValid [DecidableEq ι] (main : OracleComp spec α) (i : ι) (n : Nat) :
    OracleComp spec {split : PFunctor.FreeM.Cursor.Split i main n // split.Valid} :=
  ofFreeM (PFunctor.FreeM.Cursor.splitAtValid i (toFreeM main) n)

/-- Finish a split run and return the whole path. A `found` split makes the selected query and
runs the rest of `main`; a `missing` split returns its path. This is
`PFunctor.FreeM.Cursor.Split.complete` as an `OracleComp`. -/
@[expose, reducible]
def complete {main : OracleComp spec α} {i : ι} {n : Nat}
    (split : PFunctor.FreeM.Cursor.Split i main n) : OracleComp spec (PFunctor.FreeM.Path main) :=
  ofFreeM split.complete

/-- Finish a `found` split twice: each completion makes the selected query and runs the rest of
`main` with its own answers. The two completions share the prefix and are returned as a
`PFunctor.FreeM.Cursor.ForkView`. A `missing` split returns `none`. This is
`PFunctor.FreeM.Cursor.Split.completeFork` as an `OracleComp`. -/
@[expose, reducible]
def completeFork {main : OracleComp spec α} {i : ι} {n : Nat}
    (split : PFunctor.FreeM.Cursor.Split i main n) :
    OracleComp spec (Option (PFunctor.FreeM.Cursor.ForkView i main n)) :=
  ofFreeM split.completeFork

/-- From a prefix that stops before a selected query, make that query and run the rest of
`main` once. The result records the answer and the path of the rest. This is
`PFunctor.FreeM.Cursor.Occurrence.complete` as an `OracleComp`. -/
@[expose, reducible]
def completeOccurrence {main : OracleComp spec α} {i : ι} {n : Nat}
    (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) :
    OracleComp spec occurrence.Completion :=
  ofFreeM occurrence.complete

end Cursor

section answer

variable [AnswerMeasure spec]

/-- The answer in a completion of an occurrence is distributed as a fresh answer to `query i`:
its law is `AnswerMeasure.toMeasure i`, trimmed to the given σ-algebra on `spec.Range i`. -/
@[simp↓ high, grind norm↓]
theorem evalDist_map_answer_completeOccurrence {main : OracleComp spec α} {i : ι} {n : Nat}
    (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun completion ↦ completion.answer) <$> Cursor.completeOccurrence occurrence] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by
  simp only [Cursor.completeOccurrence, PFunctor.FreeM.Cursor.Occurrence.complete,
    PFunctor.FreeM.liftBind_eq, ofFreeM_bind, ofFreeM_map, map_bind, Functor.map_map]
  calc
    _ = 𝒟[(liftM (OracleSpec.query i) : OracleComp spec (spec.Range i)) >>=
        fun answer ↦ pure answer] := by
      apply evalDist_bind_congr
      intro answer
      simp only [OracleComp.evalDist_map_const, evalDist_pure]
    _ = _ := by
      simpa only [bind_pure] using evalDist_liftM_query (spec := spec) i

/-- An event on the answer of an occurrence completion has the probability it has for the
answer to a fresh `query i`. -/
@[simp↓ high, grind norm↓]
theorem prEvent_answer_completeOccurrence {main : OracleComp spec α} {i : ι} {n : Nat}
    (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) (p : spec.Range i → Prop) :
    Pr{let completion ← Cursor.completeOccurrence occurrence}[p completion.answer] =
      Pr{let answer ← (query i : OracleComp spec (spec.Range i))}[p answer] := by
  let : MeasurableSpace (spec.Range i) := ⊤
  rw [← prEvent_map (Cursor.completeOccurrence occurrence) (fun c ↦ c.answer) p,
    prEvent_eq_evalDist_of_discrete, evalDist_map_answer_completeOccurrence,
    prEvent_eq_evalDist_of_discrete, evalDist_query]

/-- For a fork of a fixed first run, the second run's answer at the forked query is distributed
as a fresh answer to `query i`. -/
@[simp↓ high, grind norm↓]
theorem evalDist_map_secondAnswer_fork {main : OracleComp spec α} {i : ι} {n : Nat}
    {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun view ↦ view.secondAnswer) <$> ofFreeM located.fork] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by
  rw [PFunctor.FreeM.Cursor.Located.fork_eq_map_complete, ofFreeM_map, Functor.map_map]
  simpa only [Function.comp_def, PFunctor.FreeM.Cursor.ForkView.secondAnswer_mk,
    Cursor.completeOccurrence] using evalDist_map_answer_completeOccurrence located.occurrence

/-- For a fork of a fixed first run, the probability that the second run receives the same
answer at the forked query is the probability `AnswerMeasure.toMeasure i {a}` of the first run's
answer `a`. -/
@[simp↓ high, grind norm↓]
theorem prEvent_focusCollision_fork {main : OracleComp spec α} {i : ι} {n : Nat}
    {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) :
    Pr{let view ← ofFreeM located.fork}[view.firstAnswer = view.secondAnswer] =
      AnswerMeasure.toMeasure (spec := spec) i {located.completion.answer} := by
  rw [PFunctor.FreeM.Cursor.Located.fork_eq_map_complete, ofFreeM_map, prEvent_map]
  simp only [PFunctor.FreeM.Cursor.ForkView.firstAnswer_mk,
    PFunctor.FreeM.Cursor.ForkView.secondAnswer_mk]
  let : MeasurableSpace (spec.Range i) := ⊤
  rw [prEvent_answer_completeOccurrence, prEvent_eq_evalDist_of_discrete, evalDist_query,
    MeasureTheory.trim_eq_self]
  congr 1
  ext answer
  simp [eq_comm]

/-- Adding a condition `accept` on the first run's output to the collision event of
`prEvent_focusCollision_fork` can only lower its probability. -/
theorem prEvent_focusCollision_fork_le {main : OracleComp spec α} {i : ι} {n : Nat}
    {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) (accept : α → Prop) :
    Pr{let view ← ofFreeM located.fork}[view.firstAnswer = view.secondAnswer ∧
      accept (PFunctor.FreeM.output main view.firstPath)] ≤
      AnswerMeasure.toMeasure (spec := spec) i {located.completion.answer} :=
  (prEvent_mono _ _ _ fun _ h ↦ h.1).trans_eq (prEvent_focusCollision_fork located)

/-- When the answers to `query i` are uniform on a finite type, the probability that the two runs
of a fork receive the same answer at the forked query (and the first output satisfies
`accept`) is at most `1 / |spec.Range i|`. -/
theorem prEvent_focusCollision_fork_le_of_uniform {main : OracleComp spec α} {i : ι}
    [AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    {n : Nat} {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path n) (accept : α → Prop) :
    Pr{let view ← ofFreeM located.fork}[view.firstAnswer = view.secondAnswer ∧
      accept (PFunctor.FreeM.output main view.firstPath)] ≤
      (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (spec.Range i) := ⊤
  have : Nonempty (spec.Range i) := ⟨located.completion.answer⟩
  refine (prEvent_focusCollision_fork_le located accept).trans_eq ?_
  rw [AnswerMeasure.IsUniformAt.toMeasure_eq_uniformOn,
    ProbabilityTheory.uniformOn_univ_apply_singleton]

end answer

/-- Run `main`, fork it at its `n`-th query with input `i` (counting from `0`), and return the
outputs of both runs passed through `observe`. The second run shares every query and answer
before the forked query, then makes the forked query and all later queries again. The result
is `none` when the first run makes at most `n` queries with input `i`. -/
@[expose] def observedForkPair [DecidableEq ι]
    (main : OracleComp spec α) (i : ι) (n : Nat)
    (observe : α → β) : OracleComp spec (Option (β × β)) :=
  Option.map (fun view =>
    (observe (PFunctor.FreeM.output main view.firstPath),
      observe (PFunctor.FreeM.output main view.secondPath))) <$>
        PFunctor.FreeM.Cursor.locateAndForkAt (P := spec.toPFunctor) i main n

/-- Every execution path of `main` whose output `observe` maps to `some value` contains the
`n`-th query with input `i`: `PFunctor.FreeM.Cursor.locateAt?` finds it on the path. By
`PFunctor.FreeM.Cursor.locateAt?_isSome_iff_lt_occurrences`, this means the path makes more than
`n` queries with input `i`. It is the hypothesis of `prEvent_sq_le_observedForkPair`. -/
@[expose] def OutputSelectsOccurrence [DecidableEq ι]
    (main : OracleComp spec α) (i : ι) (n : Nat)
    (observe : α → Option β) (value : β) : Prop :=
  ∀ path : PFunctor.FreeM.Path main,
    observe (PFunctor.FreeM.output main path) = some value →
      (PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path n).isSome

private theorem splitAtValid_bind_complete_oracleComp [DecidableEq ι]
    (main : OracleComp spec α) (i : ι) (n : Nat) :
    (Cursor.splitAtValid main i n >>= fun certified => Cursor.complete certified.val) =
      Cursor.withPath main :=
  PFunctor.FreeM.Cursor.splitAtValid_bind_complete i main n

private theorem splitAtValid_bind_completeFork_oracleComp [DecidableEq ι]
    (main : OracleComp spec α) (i : ι) (n : Nat) :
    (Cursor.splitAtValid main i n >>= fun certified => Cursor.completeFork certified.val) =
      PFunctor.FreeM.Cursor.locateAndForkAt (P := spec.toPFunctor) i main n :=
  (PFunctor.FreeM.Cursor.splitAtValid_bind_completeFork i main n).trans
    (PFunctor.FreeM.Cursor.forkAt_eq_locateAndForkAt i main n)

private theorem map_completeFork_found_oracleComp {main : OracleComp spec α} {i : ι} {n : Nat}
    (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n) {γ : Type}
    (observe : PFunctor.FreeM.Cursor.ForkView i main n → γ) :
    Option.map observe <$> Cursor.completeFork (PFunctor.FreeM.Cursor.Split.found occurrence) =
      (Cursor.completeOccurrence occurrence >>= fun first =>
        (fun second => some (observe { occurrence, first, second })) <$>
          Cursor.completeOccurrence occurrence) :=
  PFunctor.FreeM.Cursor.Split.map_completeFork_found occurrence observe

/-- Under `OutputSelectsOccurrence`, a valid `missing` split (a run that makes at most `n`
queries with input `i`) has an output that `observe` does not map to `some value`. -/
lemma ne_some_of_valid_missing [DecidableEq ι]
    {main : OracleComp spec α} {i : ι} {n : Nat}
    {observe : α → Option β} {value : β}
    (hselect : OutputSelectsOccurrence main i n observe value)
    (path : PFunctor.FreeM.Path main)
    (hvalid : (PFunctor.FreeM.Cursor.Split.missing path :
      PFunctor.FreeM.Cursor.Split i main n).Valid) :
    observe (PFunctor.FreeM.output main path) ≠ some value :=
  fun hvalue => Nat.not_lt_of_ge hvalid
    ((PFunctor.FreeM.Cursor.locateAt?_isSome_iff_lt_occurrences _ _ _ _).mp
      (hselect path hvalue))

/-- **Forking lemma** at a fixed index. Let `acc` be the probability that `observe` maps the
output of `main` to `some value`. If every such run makes the `n`-th query with input `i`
(`OutputSelectsOccurrence`), then both runs of `observedForkPair main i n observe` map to
`some value` with probability at least `acc ^ 2`. The answer distributions need not be uniform.
The proof splits `main` at the forked query and applies `prEvent_bind_sq_le_bind_pair` to the
two independent runs after the common prefix. -/
theorem prEvent_sq_le_observedForkPair [DecidableEq ι]
    [AnswerMeasure spec]
    (main : OracleComp spec α) (i : ι) (n : Nat) (observe : α → Option β) (value : β)
    (hselect : OutputSelectsOccurrence main i n observe value) :
    Pr{let output ← main}[observe output = some value] ^ 2 ≤
      Pr{let pair ← observedForkPair main i n observe}[pair = some (some value, some value)] := by
  let source := Cursor.splitAtValid main i n
  let kernel := fun certified : {split : PFunctor.FreeM.Cursor.Split i main n // split.Valid} ↦
    (observe ∘ PFunctor.FreeM.output main) <$> Cursor.complete certified.val
  have hprogram : observe <$> main = source >>= kernel := by
    simp only [source, kernel, ← map_bind, splitAtValid_bind_complete_oracleComp]
    calc
      _ = observe <$> (PFunctor.FreeM.output main <$> Cursor.withPath main) := by
        rw [Cursor.map_output_withPath]
      _ = _ := by simp only [Functor.map_map, Function.comp_def]
  have hsuccess : Pr{let output ← main}[observe output = some value] =
      Pr{let output ← source >>= kernel}[output = some value] := by
    rw [← hprogram, prEvent_map]
  rw [hsuccess]
  refine (prEvent_bind_sq_le_bind_pair source kernel (· = some value)).trans_eq ?_
  let observeView := fun view : PFunctor.FreeM.Cursor.ForkView i main n ↦
    (observe (PFunctor.FreeM.output main view.firstPath),
      observe (PFunctor.FreeM.output main view.secondPath))
  have hfork : observedForkPair main i n observe =
      source >>= fun certified ↦ Option.map observeView <$> Cursor.completeFork certified.val := by
    unfold observedForkPair
    rw [← splitAtValid_bind_completeFork_oracleComp, map_bind]
  rw [hfork]
  let pairKernel := fun certified ↦ (do
    let a ← kernel certified
    let b ← kernel certified
    return (a, b))
  have hpair :
      Pr{let x ← source; let a ← kernel x; let b ← kernel x}[a = some value ∧ b = some value] =
        Pr{let pair ← source >>= pairKernel}[pair.1 = some value ∧ pair.2 = some value] := by
    simp only [pairKernel, map_bind, bind_pure_comp, Functor.map_map]
  rw [hpair]
  refine prEvent_bind_congr source pairKernel _ _ _ ?_
  rintro ⟨split, hvalid⟩
  cases split with
  | missing path =>
      have hne := ne_some_of_valid_missing hselect path hvalid
      simp [pairKernel, kernel, Cursor.complete, Cursor.completeFork,
        PFunctor.FreeM.Cursor.Split.complete_missing,
        PFunctor.FreeM.Cursor.Split.completeFork_missing, hne]
  | found occurrence =>
      rw [map_completeFork_found_oracleComp]
      simp only [pairKernel, kernel, Cursor.complete,
        PFunctor.FreeM.Cursor.Split.complete_found,
        PFunctor.FreeM.Cursor.Occurrence.completePath, Cursor.completeOccurrence,
        ofFreeM_map, bind_map_left, map_bind, bind_pure_comp,
        Functor.map_map, Option.some.injEq, Prod.mk.injEq,
        PFunctor.FreeM.Cursor.ForkView.firstPath_mk,
        PFunctor.FreeM.Cursor.ForkView.secondPath_mk,
        observeView, Function.comp_def]

end OracleComp
