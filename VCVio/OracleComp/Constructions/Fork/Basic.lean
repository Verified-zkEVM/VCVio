/-
Copyright (c) 2026 Devon Tuma, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.PFunctor.Free.Cursor.Fork
public import PolyFun.PFunctor.Free.Measure.Fork
import VCVio.ProgramLogic.Unary.HoareTriple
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

universe u

namespace PFunctor.FreeM.Cursor

variable {P : PFunctor.{0, u}} {α : Type} {target : P.A} {program : FreeM P α} {n : ℕ}

namespace Occurrence

/-- A typed occurrence stops the corresponding numbered rule. -/
@[simp]
theorem atCall_toCursor [DecidableEq P.A] (occ : Occurrence target program n) :
    atCall target n occ.toCursor = true :=
  decide_eq_true ⟨rfl, occ.occurrences_before⟩

/-- Cutting a completed occurrence retains the answer and the entire suffix. -/
private theorem cut_plug [DecidableEq P.A] (occ : Occurrence target program n) (b : P.B target)
    (p : Path (occ.resume b)) :
    Path.cut program (atCall target n) (occ.plug b p) =
      ⟨occ.toCursor, (⟨b, p⟩ : Path (FreeM.liftBind target occ.resume))⟩ := by
  induction occ with
  | here next => exact Path.cut_of_stop (atCall_root_self target next) ⟨b, p⟩
  | stepSame a tail ih =>
    change Path (tail.resume b) at p
    rw [plug_stepSame, Path.cut_of_not_stop (atCall_root_self_succ _ _ _)]
    simp only [atCall_down_self, ih]
    rfl
  | stepOther h a tail ih =>
    change Path (tail.resume b) at p
    rw [plug_stepOther, Path.cut_of_not_stop (atCall_root_of_ne h _ _)]
    simp only [atCall_down_of_ne h, ih]
    rfl

end Occurrence

/-- Forget the call number while retaining both paths and the shared cursor. -/
@[expose] def ForkView.toForked (view : ForkView target program n) : Path.Forked program :=
  ⟨view.occurrence.toCursor,
    (⟨view.first.answer, view.first.suffix⟩ : Path (FreeM.liftBind target view.occurrence.resume)),
    (⟨view.second.answer, view.second.suffix⟩ :
      Path (FreeM.liftBind target view.occurrence.resume))⟩

@[simp, grind =]
theorem ForkView.fst_toForked (v : ForkView target program n) :
    v.toForked.fst = v.firstPath := rfl

@[simp, grind =]
theorem ForkView.snd_toForked (v : ForkView target program n) :
    v.toForked.snd = v.secondPath := rfl

@[simp, grind =]
theorem ForkView.diverges_toForked (v : ForkView target program n) :
    v.toForked.Diverges ↔ v.firstAnswer ≠ v.secondAnswer := Iff.rfl

/-- Rerunning at a located call agrees as a program with completing the occurrence again. -/
theorem Located.rerun_cut [DecidableEq P.A] {path : Path program}
    (loc : Located target program path n) :
    (Path.cut program (atCall target n) path).rerun =
      FreeM.map ForkView.toForked loc.fork := by
  conv => lhs; rw [← loc.path_eq, Occurrence.Completion.path, Occurrence.cut_plug]
  unfold Path.Pointed.rerun Located.fork
  simp only [Occurrence.residual_toCursor, withPath_liftBind, map_liftBind, ← FreeM.comp_map]
  rfl

/-- If the path misses the numbered call, its cut is terminal. -/
theorem head?_cut_eq_none_of_locateAt?_eq_none [DecidableEq P.A] {path : Path program}
    (h : locateAt? target program path n = none) :
    head? (Path.cut program (atCall target n) path).1.residual = none := by
  grind [locateAt?_isSome_iff_lt_occurrences, Path.head?_residual_cut_atCall_ne_none_iff]

/-- Observe a rerun at a numbered call. On paths that miss the call the two paths
coincide, so only the value of the observation there matters. -/
theorem map_rerun_cut_atCall [DecidableEq P.A] {β : Type} (i : P.A) (t : FreeM P α)
    (k : ℕ) (path : Path t) (f : Path.Forked t → β) (b : β)
    (miss : locateAt? i t path k = none →
      ∀ r : Path.Forked t, r.fst = path → ¬ r.Diverges → f r = b) :
    FreeM.map f (Path.cut t (atCall i k) path).rerun =
      match locateAt? i t path k with
      | none => pure b
      | some loc => FreeM.map (fun v => f v.toForked) loc.fork := by
  cases hl : locateAt? i t path k with
  | some loc => simp only [loc.rerun_cut, ← FreeM.comp_map]; rfl
  | none =>
    have hend := head?_cut_eq_none_of_locateAt?_eq_none hl
    have hpath := Path.toPath_cut t (atCall i k) path
    generalize Path.cut t (atCall i k) path = p at *
    rcases p with ⟨⟨r, spine⟩, suffix⟩
    cases r using FreeM.rec with
    | pure x =>
      exact congrArg FreeM.pure (miss hl ⟨⟨.pure x, spine⟩, suffix, suffix⟩ hpath id)
    | liftBind => contradiction

/-- A fixed fork can be observed through the stopping rule whenever a missing call
gives the default result. -/
theorem map_locateAndForkAt_eq_forkUntil [DecidableEq P.A] {β : Type}
    (i : P.A) (t : FreeM P α) (k : ℕ) (f : Path.Forked t → β) (b : β)
    (miss : ∀ path, locateAt? i t path k = none →
      ∀ r : Path.Forked t, r.fst = path → ¬ r.Diverges → f r = b) :
    FreeM.map (fun v => v.elim b fun w => f w.toForked) (locateAndForkAt i t k) =
      FreeM.map f (forkUntil t (atCall i k)) := by
  rw [map_locateAndForkAt, ← withPath_bind_rerun_cut, FreeM.map_bind]
  apply congrArg (FreeM.bind (withPath t))
  funext path
  rw [map_rerun_cut_atCall i t k path f b (miss path)]
  cases locateAt? i t path k <;> rfl

end PFunctor.FreeM.Cursor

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
  exact (prEvent_focusCollision_fork_le located accept).trans_eq
    (AnswerMeasure.IsUniformAt.toMeasure_singleton i _)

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

/-- The probability of an event is the fold of the integration spec at its indicator. -/
theorem prEvent_eq_wpFold_lintegral [OracleSpec.AnswerMeasure spec] {β : Type}
    (oa : OracleComp spec β) (p : β → Prop) [DecidablePred p] :
    Pr{let x ← oa}[p x] =
      PFunctor.FreeM.wpFold
        (@PFunctor.OpSpec.lintegral spec.toPFunctor (fun _ => ⊤)
          OracleSpec.AnswerMeasure.toMeasure)
        oa (fun x => if p x then 1 else 0) := by
  rw [ProgramLogic.prEvent_eq_wp_indicator, ProgramLogic.wp, ProgramLogic.wp_eq_wpFold]

open PFunctor.FreeM in
/-- Evaluate an event on a located fork using the stopping rule. On paths where the
numbered query is missing, the event must reject the coincident pair. -/
theorem prEvent_locateAndForkAt [DecidableEq ι] [AnswerMeasure spec]
    (main : OracleComp spec α) (i : ι) (n : ℕ) (p : Path.Forked main → Prop)
    (miss : ∀ path, Cursor.locateAt? (P := spec.toPFunctor) i main path n = none →
      ∀ r : Path.Forked main, r.fst = path → ¬r.Diverges → ¬p r) :
    Pr{let v ← ofFreeM (Cursor.locateAndForkAt (P := spec.toPFunctor) i main n)}[
      v.elim False fun w => p w.toForked] =
    Pr{let r ← ofFreeM (forkUntil main (Cursor.atCall (P := spec.toPFunctor) i n))}[p r] := by
  classical
  have heq := Cursor.map_locateAndForkAt_eq_forkUntil (P := spec.toPFunctor) i main n
    (fun r => decide (p r)) false (fun path h r hr hd => decide_eq_false (miss path h r hr hd))
  rw [← prEvent_map _ (fun r => decide (p r)) (· = true) |>.trans
    (prEvent_congr _ _ p fun _ => decide_eq_true_iff), ← ofFreeM_map (fun r => decide (p r)),
    ← heq, ofFreeM_map, prEvent_map]
  apply prEvent_congr
  rintro (_ | v) <;> simp

open PFunctor.FreeM in
/-- **Forking lemma** at a fixed index. Let `acc` be the probability that `observe` maps the
output of `main` to `some value`. If every such run makes the `n`-th query with input `i`
(`OutputSelectsOccurrence`), then both runs of `observedForkPair main i n observe` map to
`some value` with probability at least `acc ^ 2`. The answer distributions need not be uniform.
The proof applies the stopping-rule inequality at the selected query. -/
theorem prEvent_sq_le_observedForkPair [DecidableEq ι]
    [AnswerMeasure spec]
    (main : OracleComp spec α) (i : ι) (n : Nat) (observe : α → Option β) (value : β)
    (hselect : OutputSelectsOccurrence main i n observe value) :
    Pr{let output ← main}[observe output = some value] ^ 2 ≤
      Pr{let pair ← observedForkPair main i n observe}[pair = some (some value, some value)] := by
  classical
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  let good := fun x => observe x = some value
  let both := fun r : Path.Forked main => good (output main r.fst) ∧ good (output main r.snd)
  have miss : ∀ path, Cursor.locateAt? (P := spec.toPFunctor) i main path n = none →
      ∀ r : Path.Forked main, r.fst = path → ¬r.Diverges → ¬both r := by
    rintro path h r hr _ ⟨h₁, _⟩
    rw [hr] at h₁
    simpa [h] using hselect path h₁
  conv_rhs =>
    rw [observedForkPair, prEvent_map, prEvent_congr _ _
      (fun v => v.elim False fun w => both w.toForked) (by rintro (_ | v) <;> simp [both, good]),
      prEvent_locateAndForkAt main i n both miss]
  rw [prEvent_eq_wpFold_lintegral, prEvent_eq_wpFold_lintegral]
  refine (sq_wpFold_lintegral_le_forkUntil (P := spec.toPFunctor)
    (fun a => AnswerMeasure.toMeasure (spec := spec) a) main
    (PFunctor.FreeM.Cursor.atCall i n) (fun x => if good x then 1 else 0)).trans_eq ?_
  refine congrArg _ (funext fun r => ?_)
  by_cases h : good (output main r.fst) <;> simp [both, h]

end OracleComp
