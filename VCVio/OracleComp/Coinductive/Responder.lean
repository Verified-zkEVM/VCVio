/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Coinductive.DynSystem
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.EvalDist.Kernel
public import PolyFun.PFunctor.Dynamical.Game

/-!
# Stateful probabilistic responders and wired runs

A responder `R : ProbResponder spec` is the challenger side of an interactive game: an oracle
for `spec` that keeps a state. It has a state type `R.State`. One step answers one query: from
the state `r`, the responder draws an answer to the query `t` and its next state together, from
the subprobability kernel `R.answerKernel t r` on `spec.Range t × R.State`. The total mass may
be less than one. A responder does not run on its own; it answers the queries of an adversary.

The answer and the next state are drawn together because the next state may depend on the
answer. A lazy random oracle (`randomOracleResponder`) stores in its cache exactly the answer it
returned, which a draw of the answer followed by a separate draw of the state cannot express.
An executable responder (`ProbResponder.IsExecutable`) also has a `ProbComp` program
`answerComp s t` whose output distribution is the kernel. `ProbResponder.toQueryImpl` turns it
into a stateful handler in `StateT R.State ProbComp`, and `ProbResponder.ofQueryImpl` builds a
responder from such a handler.

A wired round of an adversary strategy `A : OracleStrategy S spec` against a responder
(`OracleStrategy.stepAgainst`) takes the pair `(r, s)` of the responder state and the strategy
state. The strategy asks its query `A.expose s`, the responder draws the answer `u` and its next
state `r'`, and the strategy moves to `A.update s u`. A strategy never returns, and a wired run
is therefore a fixed number `n` of rounds (`OracleStrategy.iterateAgainst`).
`OracleStrategy.transcriptAgainst` also records the `n` queries and answers. Wired runs of
oracle machines, which can return early and are bounded by fuel, are
`OracleComp.OracleMachine.runAgainst` in `VCVio.OracleComp.Coinductive.WiredRun`.

A memoryless oracle is a responder whose state never changes: `ProbResponder.ofHandler` with
state `PUnit`, or `ProbResponder.ofHandlerFamily` with a setup value as state. This is the oracle
of a one-shot security game that samples a setup and then answers without memory. Against such a
responder the wired run is the memoryless run `OracleStrategy.kleisliIterate` against the
selected handler.

## Main definitions

* `ProbResponder spec`: a state type with a kernel for each query that draws the answer and
  the next state together.
* `ProbResponder.IsExecutable`, `ProbResponder.toQueryImpl`, `ProbResponder.ofQueryImpl`:
  executable responders and the conversions to and from stateful handlers in
  `StateT σ ProbComp`.
* `ProbResponder.ofHandlerFamily`, `ProbResponder.ofHandler`: memoryless randomized oracles as
  responders whose state never changes.
* `ProbResponder.ofDet`: a deterministic PolyFun `PFunctor.Responder` as a responder that gives
  its answer and next state with probability one.
* `ProbResponder.pullback w R`: the responder for `spec` that translates each query along the
  lens `w`, asks `R`, and translates the answer back.
* `randomOracleResponder`: the lazy random oracle, whose state is the query cache.
* `OracleStrategy.stepAgainst`, `OracleStrategy.iterateAgainst`: one wired round and `n` wired
  rounds, as `ProbComp` programs on the pair of states.
* `OracleStrategy.stepAgainstKernel`, `OracleStrategy.iterateAgainstKernel`: the same rounds as
  subprobability kernels, which need no executable responder.
* `OracleStrategy.transcriptAgainst`: `n` wired rounds together with their queries and answers.

## Main statements

* `OracleStrategy.stepAgainst_ofDet`: against `ProbResponder.ofDet C`, one wired round is `pure`
  of one step of PolyFun's closed game `PFunctor.DynSystem.closedGame C A`.
* `OracleStrategy.iterateAgainst_ofHandlerFamily`: against a memoryless responder, the wired run
  is `OracleStrategy.kleisliIterate` against the selected handler, with the setup unchanged.
* `OracleStrategy.iterateAgainstKernel_eq_evalDist`: on countable discrete state spaces, the
  distribution of `iterateAgainst` is the `n`-th power of the one-round kernel.
* `ProbResponder.liftM_mapLens_pullback`: running a program translated along `w` with the
  handler of `R` is running the original program with the handler of `R.pullback w`.

## Implementation notes

`OracleStrategy.stepAgainst` and `OracleStrategy.iterateAgainst` are PolyFun's
`PFunctor.DynSystem.stepWith` and `PFunctor.DynSystem.iterateWith` at `m := ProbComp`, with the
handler `R.toQueryImpl`. The responder state comes first in the pair, as the handler state does
in PolyFun and the challenger state does in `PFunctor.DynSystem.closedGame`.
`OracleStrategy.transcriptAgainst` is defined here and not in PolyFun because `QueryLog` is a
VCVio type. The memoryless collapse generalizes PolyFun's `PFunctor.DynSystem.stepWith_lift` and
`PFunctor.DynSystem.iterateWith_lift` to a handler family indexed by the setup.

In the terms of Niu–Spivak §4.5, a deterministic responder is a dynamical system over the
internal hom `[p, y]` for the interface `p = spec.toPFunctor`; this is PolyFun's
`PFunctor.Responder`, which embeds here as `ProbResponder.ofDet`. Closing an adversary against
a responder is wiring along the evaluation map `eval : [p, y] ⊗ p → y`. `stepAgainst` keeps this
wiring deterministic and lets the states advance in `ProbComp`: one synchronized step of the
tensor system with the evaluation wiring applied, which is PolyFun's `stepWith`. A
`ProbResponder` is more general than a `[p, y]`-system whose steps are lifted to `ProbComp`,
because it draws the answer and the next state together instead of letting the state determine
a handler first.

`Interaction.UC.processSemanticsOracle` is a larger construction of the same kind, with many
parties and a scheduler. This file is the two-party core. Neither is derived from the other.

## References

* Nelson Niu and David I. Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*,
  §4.5.
-/

@[expose] public section

universe u v

open OracleSpec

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {S : Type u}

/-! ## Probabilistic stateful responders -/

/-- A probabilistic stateful responder: the challenger side of an interactive game, an oracle
that keeps a state. From a state, each query yields a subprobability measure on pairs of an
answer and a next state. It is a Mealy machine in the Kleisli category of subprobability
kernels. The answer and the next state are drawn together: a lazy random oracle's cache entry
must be the answer it returned, which a draw of the answer followed by a draw of the state
cannot express. -/
structure ProbResponder {ι : Type u} (spec : OracleSpec.{u, u} ι) where
  /-- The responder's internal state (the challenger's memory). -/
  State : Type u
  /-- The measurable structure on the responder's private state. -/
  instMeasurableSpaceState : MeasurableSpace State
  /-- The measurable structure on the answer to each query. -/
  instMeasurableSpaceRange : (t : spec.Domain) → MeasurableSpace (spec.Range t)
  /-- Answer a query from a state, jointly drawing the successor state. -/
  answerKernel : (t : spec.Domain) →
    letI := instMeasurableSpaceState
    letI := instMeasurableSpaceRange t
    ProbabilityTheory.Kernel State (spec.Range t × State)
  /-- Each query kernel is subprobabilistic. -/
  answerKernel_isSubprobability : ∀ t,
    letI := instMeasurableSpaceState
    letI := instMeasurableSpaceRange t
    ProbabilityTheory.IsSubprobabilityKernel (answerKernel t)

attribute [instance] ProbResponder.instMeasurableSpaceState

namespace ProbResponder

open MeasureTheory ProbabilityTheory

/-- The subprobability invariant stored by a responder, exposed as an instance. -/
instance answerKernel.instIsSubprobabilityKernel (R : ProbResponder spec)
    (t : spec.Domain) :
    letI := R.instMeasurableSpaceRange t
    IsSubprobabilityKernel (R.answerKernel t) :=
  R.answerKernel_isSubprobability t

section Executable

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- An executable form of a responder: a `ProbComp` program for each state and query whose output
distribution is the stored kernel. It is a separate class so that a responder given only by
kernels needs no program, while a responder built from `ProbComp` programs keeps them, without a
countability condition on the state or answer types. -/
class IsExecutable (R : ProbResponder spec) where
  /-- The executable answer-and-successor-state program. -/
  answerComp : R.State → (t : spec.Domain) → ProbComp (spec.Range t × R.State)
  /-- The executable realization denotes exactly the stored answer kernel. -/
  answerKernel_eq_evalDist : ∀ s t,
    letI := R.instMeasurableSpaceRange t
    R.answerKernel t s = 𝒟[answerComp s t]

/-- The kernel determines the output distribution of every executable form: two executable forms
of the same responder give equal distributions. -/
theorem IsExecutable.evalDist_answerComp_eq (R : ProbResponder spec)
    (E₁ E₂ : R.IsExecutable) (s : R.State) (t : spec.Domain) :
    letI := R.instMeasurableSpaceRange t
    𝒟[E₁.answerComp s t] = 𝒟[E₂.answerComp s t] := by
  let _ := R.instMeasurableSpaceRange t
  rw [← E₁.answerKernel_eq_evalDist s t, ← E₂.answerKernel_eq_evalDist s t]

/-- Build a kernel responder from an executable `ProbComp`-valued stateful handler, read through
its output measures. The constructor equips the state and answers with local discrete measurable
structures; it does not install blanket measurable-space instances on the underlying types. -/
@[reducible] noncomputable def ofQueryImpl {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) : ProbResponder spec where
  State := σ
  instMeasurableSpaceState := ⊤
  instMeasurableSpaceRange := fun _ => ⊤
  answerKernel t := by
    letI : MeasurableSpace σ := ⊤
    letI : MeasurableSpace (spec.Range t) := ⊤
    exact evalDistKernelOfDiscrete fun s => impl t s
  answerKernel_isSubprobability t := by infer_instance

instance ofQueryImpl.instIsExecutable {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) : (ofQueryImpl impl).IsExecutable where
  answerComp s t := impl t s
  answerKernel_eq_evalDist _ _ := rfl

/-- An executable responder as a stateful handler in `StateT R.State ProbComp`: a query `t` at
state `s` runs `answerComp s t`. `PFunctor.Responder.equivStateful` is the deterministic version,
in `Id`. -/
@[simps]
noncomputable def toQueryImpl (R : ProbResponder spec) [R.IsExecutable] :
    QueryImpl spec (StateT R.State ProbComp) where
  toFun t s := IsExecutable.answerComp (R := R) s t

@[simp] lemma toQueryImpl_ofQueryImpl {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) : (ofQueryImpl impl).toQueryImpl = impl := rfl

@[simp] theorem answerComp_ofQueryImpl {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (s : σ) (t : spec.Domain) :
    IsExecutable.answerComp (R := ofQueryImpl impl) s t = impl t s := rfl

/-- The state type of a responder built from a stateful handler is that handler's state type.
With this `@[simp]` lemma, `simp` rewrites `(ofQueryImpl impl).State` to `σ`. Without it, the
`State` field stays unreduced and blocks rewriting with the `StateT` run, map and bind
lemmas. -/
@[simp] theorem ofQueryImpl_state {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp)) :
    (ofQueryImpl impl).State = σ := rfl

/-- A family of memoryless randomized oracles indexed by a setup value, as a responder whose
state is the setup and never changes. The oracle of a one-shot security game, which samples a
setup once and then answers without memory, has this form. -/
@[reducible] noncomputable def ofHandlerFamily {Γ : Type} (h : Γ → ProbHandler spec) :
    ProbResponder spec :=
  ofQueryImpl ⟨fun t γ => (fun r => (r, γ)) <$> h γ t⟩

/-- A memoryless randomized oracle as a responder with state `PUnit`. -/
@[reducible] noncomputable def ofHandler (H : ProbHandler spec) : ProbResponder spec :=
  ofHandlerFamily fun _ : PUnit => H

/-- A deterministic responder, PolyFun's `PFunctor.Responder` (a dynamical system over the
internal hom `spec.toPFunctor ⊸ y`), as a probabilistic responder that gives its answer and
next state with probability one. Wiring against it gives PolyFun's closed game
(`OracleStrategy.stepAgainst_ofDet`). -/
@[reducible] noncomputable def ofDet {σ : Type} (C : PFunctor.Responder σ spec.toPFunctor) :
    ProbResponder spec :=
  ofQueryImpl ⟨fun t s => pure (C.answer s t, C.next s t)⟩

end Executable

/-- Pull a responder back along an interface lens: translate each query forward through
the lens, ask the target responder, and pull its answer back through the lens, keeping
the target's state. This is the challenger side of moving to another interface. The adversary
side moves forward along a lens (`OracleStrategy.reduce`).

Reducible so that `(pullback w R).State` unfolds to `R.State` during unification:
statements freely mix the two spellings, and keeping them interchangeable at
reducible transparency is what lets `rw`/`simp` traverse such goals. -/
@[reducible] noncomputable def pullback {ι' : Type u} {spec' : OracleSpec.{u, u} ι'}
    (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (R : ProbResponder spec') :
    ProbResponder spec where
  State := R.State
  instMeasurableSpaceState := R.instMeasurableSpaceState
  instMeasurableSpaceRange := fun t =>
    MeasurableSpace.map (w.toFunB t) (R.instMeasurableSpaceRange (w.toFunA t))
  answerKernel t := by
    letI := R.instMeasurableSpaceRange (w.toFunA t)
    letI : MeasurableSpace (spec.Range t) :=
      MeasurableSpace.map (w.toFunB t) (R.instMeasurableSpaceRange (w.toFunA t))
    exact (R.answerKernel (w.toFunA t)).map fun q => (w.toFunB t q.1, q.2)
  answerKernel_isSubprobability t := by infer_instance

/-- The answer/state map used by kernel pullback is measurable for the transported
answer measurable space. -/
theorem measurable_pullback_answerMap {ι' : Type u}
    {spec' : OracleSpec.{u, u} ι'}
    (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (R : ProbResponder spec')
    (t : spec.Domain) :
    letI := R.instMeasurableSpaceRange (w.toFunA t)
    letI := (pullback w R).instMeasurableSpaceRange t
    Measurable fun q : spec'.Range (w.toFunA t) × R.State =>
      (w.toFunB t q.1, q.2) := by
  let _ := R.instMeasurableSpaceRange (w.toFunA t)
  let _ := (pullback w R).instMeasurableSpaceRange t
  have hw : Measurable (w.toFunB t) := by
    rw [measurable_iff_comap_le]
    exact MeasurableSpace.comap_map_le
  exact (hw.comp measurable_fst).prodMk measurable_snd

section Executable

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Executability is preserved by semantic responder pullback. The executable handler
maps the same answer/state pair as the kernel, and `evalDist_map` proves that the two
readings still agree. -/
noncomputable instance pullback.instIsExecutable {ι' : Type}
    {spec' : OracleSpec.{0, 0} ι'}
    (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (R : ProbResponder spec')
    [R.IsExecutable] : (pullback w R).IsExecutable where
  answerComp s t :=
    (fun q => (w.toFunB t q.1, q.2)) <$>
      IsExecutable.answerComp (R := R) s (w.toFunA t)
  answerKernel_eq_evalDist s t := by
    let _ := R.instMeasurableSpaceRange (w.toFunA t)
    let _ := (pullback w R).instMeasurableSpaceRange t
    simp only [pullback]
    rw [Kernel.map_apply _ (measurable_pullback_answerMap w R t) s,
      IsExecutable.answerKernel_eq_evalDist,
      evalDist_map _ (measurable_pullback_answerMap w R t)]

/-- The executable pulled-back responder's handler translates each query forward and
maps the target responder's answer back through the lens. -/
@[simp] theorem toQueryImpl_pullback {ι' : Type}
    {spec' : OracleSpec.{0, 0} ι'}
    (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (R : ProbResponder spec')
    [R.IsExecutable] (t : spec.toPFunctor.A) :
    (pullback w R).toQueryImpl t =
      (fun a => w.toFunB t a) <$> R.toQueryImpl (w.toFunA t) := by
  funext s
  change (fun q => (w.toFunB t q.1, q.2)) <$>
      IsExecutable.answerComp (R := R) s (w.toFunA t) =
    ((fun a => w.toFunB t a) <$> R.toQueryImpl (w.toFunA t)).run s
  rw [StateT.run_map]
  rfl

/-- Running a program translated along the lens `w` with the handler of `R` is running the
original program with the handler of `R.pullback w`. The statement involves no machine. The
run-level laws `OracleComp.OracleMachine.runWith_wrap` and
`OracleComp.OracleMachine.runAgainst_wrap` follow from it by congruence. -/
theorem liftM_mapLens_pullback {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (R : ProbResponder spec')
    [R.IsExecutable] {γ : Type} : ∀ oa : OracleComp spec γ,
    PFunctor.FreeM.liftM R.toQueryImpl (PFunctor.FreeM.mapLens w oa) =
      PFunctor.FreeM.liftM (pullback w R).toQueryImpl oa
  | .pure x => rfl
  | .liftBind t rest => by
    change (R.toQueryImpl (w.toFunA t) >>= fun d =>
        PFunctor.FreeM.liftM R.toQueryImpl (PFunctor.FreeM.mapLens w (rest (w.toFunB t d)))) =
      (pullback w R).toQueryImpl t >>= fun a =>
        PFunctor.FreeM.liftM (pullback w R).toQueryImpl (rest a)
    rw [toQueryImpl_pullback]
    simp only [bind_map_left]
    exact bind_congr fun d => liftM_mapLens_pullback w R (rest (w.toFunB t d))

end Executable

end ProbResponder

/-- The lazy random oracle as a probabilistic responder: the state is the query cache,
and each fresh query jointly draws a uniform answer and the cache extended by it. The
canonical example of a challenger whose answer and successor state must be drawn
jointly. -/
noncomputable def randomOracleResponder {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)] :
    ProbResponder spec₀ :=
  .ofQueryImpl spec₀.randomOracle

namespace OracleStrategy

open MeasureTheory ProbabilityTheory

/-! ## Wired runs

`stepAgainst` and `iterateAgainst` are PolyFun's wired runs `PFunctor.DynSystem.stepWith` and
`iterateWith` at `m := ProbComp`, with the responder's stateful handler
`ProbResponder.toQueryImpl`. The responder state comes first in the pair, as the handler state
does in PolyFun and the challenger state does in `PFunctor.DynSystem.closedGame`. The memoryless
runs of `VCVio.OracleComp.Coinductive.DynSystem` are PolyFun's stateless runs at
`m := ProbComp`. The steps agree by definition. The iterates agree by induction on the number of
steps, because the two recursive definitions do not unify by definition at a variable number.
The examples below check both. -/

/-! ## Kernel-valued wired runs -/

/-- The one-round output measure obtained by wiring a strategy to a responder at a
particular joint state. The measurability of the answer-to-next-state map is explicit;
`stepAgainstKernel` additionally asks that this family of measures be measurable in
the joint input state. -/
noncomputable def stepAgainstMeasure [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (_hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (p : R.State × S) : Measure (R.State × S) := by
  let _ := R.instMeasurableSpaceRange (A.expose p.2)
  exact (R.answerKernel (A.expose p.2) p.1).map
    (fun q => (q.2, A.update p.2 q.1))

/-- One wired round as a subprobability kernel on the responder/strategy product
state. The two hypotheses are precisely the local deterministic-update measurability
and the joint-state measurability needed to promote the pointwise construction to a
kernel. -/
noncomputable def stepAgainstKernel [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate)) :
    Kernel (R.State × S) (R.State × S) :=
  ⟨stepAgainstMeasure A R hUpdate, hFamily⟩

/-- `stepAgainstKernel` at a state is `stepAgainstMeasure` at that state. -/
@[simp] theorem stepAgainstKernel_apply [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate))
    (p : R.State × S) :
    stepAgainstKernel A R hUpdate hFamily p = stepAgainstMeasure A R hUpdate p := rfl

instance stepAgainstKernel.instIsSubprobabilityKernel [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate)) :
    IsSubprobabilityKernel (stepAgainstKernel A R hUpdate hFamily) := ⟨fun p => by
  let _ := R.instMeasurableSpaceRange (A.expose p.2)
  rw [stepAgainstKernel_apply, stepAgainstMeasure, Measure.map_apply (hUpdate p)
    MeasurableSet.univ, Set.preimage_univ]
  exact (R.answerKernel (A.expose p.2)).measure_univ_le p.1⟩

/-- The `n`-round kernel generated by `stepAgainstKernel`. Kernel powers provide the
canonical iteration/composition operation and inherit the subprobability invariant. -/
noncomputable def iterateAgainstKernel [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate)) (n : ℕ) :
    Kernel (R.State × S) (R.State × S) :=
  stepAgainstKernel A R hUpdate hFamily ^ n

instance iterateAgainstKernel.instIsSubprobabilityKernel [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec)
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate)) (n : ℕ) :
    IsSubprobabilityKernel (iterateAgainstKernel A R hUpdate hFamily n) := by
  unfold iterateAgainstKernel
  infer_instance

section Executable

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S : Type}

example (H : ProbHandler spec) (A : OracleStrategy S spec) (s : S) :
    kleisliStep H A s = PFunctor.DynSystem.kleisliStep H.toHandler A s := rfl

example (H : ProbHandler spec) (A : OracleStrategy S spec) (n : ℕ) (s : S) :
    kleisliIterate H A n s = PFunctor.DynSystem.kleisliIterate H.toHandler A n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg (kleisliStep H A s >>= ·) (funext ih)

/-- One wired round of an adversary strategy against a stateful responder, on the pair of the
responder state and the strategy state: the responder answers the exposed query and draws its
next state together with the answer, and the strategy moves on the answer. This is PolyFun's
step against a stateful handler, `PFunctor.DynSystem.stepWith`, at `m := ProbComp`. Only the
states are random; which query goes to the responder and which answer goes back is fixed. -/
noncomputable def stepAgainst (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable] :
    R.State × S → ProbComp (R.State × S) :=
  PFunctor.DynSystem.stepWith R.toQueryImpl.toHandler A

@[simp] theorem stepAgainst_apply (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable]
    (p : R.State × S) :
    stepAgainst A R p =
      (fun q => (q.2, A.update p.2 q.1)) <$>
        ProbResponder.IsExecutable.answerComp (R := R) p.1 (A.expose p.2) := rfl

/-- `n` wired rounds: the Markov chain on the pair of states that `stepAgainst` generates. This
is PolyFun's `PFunctor.DynSystem.iterateWith` at `m := ProbComp`. -/
noncomputable def iterateAgainst (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable] :
    ℕ → R.State × S → ProbComp (R.State × S) :=
  PFunctor.DynSystem.iterateWith R.toQueryImpl.toHandler A

@[simp] theorem iterateAgainst_zero (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable]
    (p : R.State × S) : iterateAgainst A R 0 p = pure p := rfl

theorem iterateAgainst_succ (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable] (n : ℕ)
    (p : R.State × S) :
    iterateAgainst A R (n + 1) p = stepAgainst A R p >>= iterateAgainst A R n := rfl

/-- The executable one-round run denotes exactly the kernel one-round semantics. -/
theorem stepAgainstKernel_eq_evalDist [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec) [R.IsExecutable]
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate))
    (p : R.State × S) :
    stepAgainstKernel A R hUpdate hFamily p = 𝒟[stepAgainst A R p] := by
  let _ := R.instMeasurableSpaceRange (A.expose p.2)
  rw [stepAgainstKernel_apply, stepAgainstMeasure, stepAgainst_apply,
    ProbResponder.IsExecutable.answerKernel_eq_evalDist, evalDist_map _ (hUpdate p)]

/-- On countable discrete state spaces, the executable `n`-round run denotes exactly
the corresponding power of the one-round kernel. -/
theorem iterateAgainstKernel_eq_evalDist [MeasurableSpace S]
    (A : OracleStrategy S spec) (R : ProbResponder spec) [R.IsExecutable]
    [Countable R.State] [DiscreteMeasurableSpace R.State]
    [Countable S] [DiscreteMeasurableSpace S]
    (hUpdate : ∀ p : R.State × S,
      letI := R.instMeasurableSpaceRange (A.expose p.2)
      Measurable fun q : spec.Range (A.expose p.2) × R.State =>
        (q.2, A.update p.2 q.1))
    (hFamily : Measurable (stepAgainstMeasure A R hUpdate))
    (n : ℕ) (p : R.State × S) :
    iterateAgainstKernel A R hUpdate hFamily n p = 𝒟[iterateAgainst A R n p] := by
  induction n generalizing p with
  | zero =>
      rw [iterateAgainstKernel, pow_zero]
      change Measure.dirac p = 𝒟[iterateAgainst A R 0 p]
      rw [iterateAgainst_zero, evalDist_pure]
  | succ n ih =>
      rw [iterateAgainstKernel, Kernel.pow_add _ n 1, pow_one, Kernel.comp_apply,
        stepAgainstKernel_eq_evalDist A R hUpdate hFamily,
        iterateAgainst_succ, evalDist_bind_of_discrete]
      apply Measure.bind_congr_right
      exact Filter.Eventually.of_forall ih

/-- The joint run over the length-`n` wired transcript and the final product state
(responder state first, as in `stepAgainst`). It is defined here and not in PolyFun because
`QueryLog` is a VCVio type. -/
noncomputable def transcriptAgainst (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable] :
    R.State × S → ℕ → ProbComp (QueryLog spec × (R.State × S))
  | p, 0 => pure ([], p)
  | p, n + 1 => do
      let q ← ProbResponder.IsExecutable.answerComp (R := R) p.1 (A.expose p.2)
      let rest ← transcriptAgainst A R (q.2, A.update p.2 q.1) n
      pure (⟨A.expose p.2, q.1⟩ :: rest.1, rest.2)

/-- The length-`n` wired transcripts. -/
noncomputable def transcriptDistAgainst (A : OracleStrategy S spec) (R : ProbResponder spec)
    [R.IsExecutable]
    (p : R.State × S) (n : ℕ) : ProbComp (QueryLog spec) :=
  Prod.fst <$> transcriptAgainst A R p n

/-! ## Deterministic recovery

Against a deterministic responder lifted to probability one, one wired step is `pure` of the
step of PolyFun's closed game. The state pairs agree exactly because both put the responder
state first. -/

/-- One wired round against `ProbResponder.ofDet C` is `pure` of one step of PolyFun's closed
game `PFunctor.DynSystem.closedGame C A`. -/
theorem stepAgainst_ofDet (A : OracleStrategy S spec) {σ : Type}
    (C : PFunctor.Responder σ spec.toPFunctor) (p : σ × S) :
    stepAgainst A (.ofDet C) p = pure ((PFunctor.DynSystem.closedGame C A).step p) := by
  obtain ⟨r, s⟩ := p
  simp [ProbResponder.ofDet, ProbResponder.answerComp_ofQueryImpl]

/-! ## Memoryless recovery

Against a responder whose state never changes, the wired run is the memoryless run against the
handler that the setup selects, with the setup carried along unchanged. This generalizes
PolyFun's `PFunctor.DynSystem.stepWith_lift` and `iterateWith_lift` to a handler family indexed
by the setup. The family handler depends on the state and is not a `StateT.lift`, but the same
induction applies. -/

/-- Against `ProbResponder.ofHandlerFamily h`, the wired round from `p` is the memoryless step
`kleisliStep (h p.1) A p.2`, with the setup `p.1` unchanged. -/
theorem stepAgainst_ofHandlerFamily {Γ : Type} (h : Γ → ProbHandler spec)
    (A : OracleStrategy S spec) (p : Γ × S) :
    stepAgainst A (ProbResponder.ofHandlerFamily h) p =
      (fun s' => (p.1, s')) <$> kleisliStep (h p.1) A p.2 := by
  rw [stepAgainst_apply, ProbResponder.answerComp_ofQueryImpl]
  simp only [ProbResponder.ofHandlerFamily, kleisliStep, Functor.map_map]

/-- Against `ProbResponder.ofHandlerFamily h`, `n` wired rounds from `p` are the memoryless run
`kleisliIterate (h p.1) A n p.2`, with the setup `p.1` unchanged. -/
@[simp] theorem iterateAgainst_ofHandlerFamily {Γ : Type} (h : Γ → ProbHandler spec)
    (A : OracleStrategy S spec) (n : ℕ) (p : Γ × S) :
    iterateAgainst A (ProbResponder.ofHandlerFamily h) n p =
      (fun s' => (p.1, s')) <$> kleisliIterate (h p.1) A n p.2 := by
  induction n generalizing p with
  | zero =>
    simp only [iterateAgainst_zero, kleisliIterate, map_pure]
  | succ n ih =>
    calc iterateAgainst A (ProbResponder.ofHandlerFamily h) (n + 1) p
        = ((fun s' => (p.1, s')) <$> kleisliStep (h p.1) A p.2) >>=
            iterateAgainst A (ProbResponder.ofHandlerFamily h) n := by
          rw [iterateAgainst_succ, stepAgainst_ofHandlerFamily]
      _ = kleisliStep (h p.1) A p.2 >>= fun s' =>
            iterateAgainst A (ProbResponder.ofHandlerFamily h) n (p.1, s') := by
          rw [map_eq_bind_pure_comp, bind_assoc]
          exact congrArg (kleisliStep (h p.1) A p.2 >>= ·)
            (funext fun s' => by rw [Function.comp_apply, pure_bind])
      _ = kleisliStep (h p.1) A p.2 >>= fun s' =>
            (fun s'' => (p.1, s'')) <$> kleisliIterate (h p.1) A n s' :=
          congrArg (kleisliStep (h p.1) A p.2 >>= ·)
            (funext fun s' => ih (p.1, s'))
      _ = (fun s' => (p.1, s')) <$> kleisliIterate (h p.1) A (n + 1) p.2 := by
          rw [kleisliIterate]
          simp only [map_eq_bind_pure_comp, bind_assoc]

/-- Against a memoryless oracle the wired step is the memoryless Kleisli step. -/
theorem stepAgainst_ofHandler (H : ProbHandler spec) (A : OracleStrategy S spec)
    (p : PUnit × S) :
    stepAgainst A (ProbResponder.ofHandler H) p =
      (fun s' => (p.1, s')) <$> kleisliStep H A p.2 :=
  stepAgainst_ofHandlerFamily (fun _ => H) A p

/-- Against a memoryless oracle the wired run is the memoryless Kleisli run. -/
theorem iterateAgainst_ofHandler (H : ProbHandler spec) (A : OracleStrategy S spec)
    (n : ℕ) (p : PUnit × S) :
    iterateAgainst A (ProbResponder.ofHandler H) n p =
      (fun s' => (p.1, s')) <$> kleisliIterate H A n p.2 :=
  iterateAgainst_ofHandlerFamily (fun _ => H) A n p

end Executable

end OracleStrategy
