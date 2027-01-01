/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Lens.State
public import VCVio.OracleComp.MapLens
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Eager and lazy sampling of a state slot

A state lens `L : PFunctor.Lens.State S τ` selects a slot of type `τ` inside the state `S` of a
stateful handler. A sampler can fill the slot before a computation runs (eager sampling), or the
handler can fill it when a query first needs it (lazy sampling). This file gives conditions under
which the two have the same distribution.

The state map `OracleComp.fillView L empty draw` fills the slot with a draw of `draw` when the
predicate `empty` holds of the slot, and keeps the state otherwise. Let every step of the
handler preserve an invariant, and keep a full slot full from the states of the invariant.
Suppose also that, from such a state with an empty slot, filling before the step has the joint
distribution of answer and state of filling after it. Then filling before a whole run has the
distribution of filling after it. The proof applies `OracleComp.simulateQ_intertwine_of_invariant`
with `fillView L empty draw` as the state map. None of these statements needs a lens law.

Two kinds of slot have their own statements:

* An optional value of type `Option V`, empty at `none` and filled with `some v` for `v ← samp`.
  The step `OracleComp.getOrSample L samp` reads the slot and draws a value when it is empty.
  For a lens with the PutGet law, this step satisfies the conditions above.
* A key that is used at most once, of type `OracleComp.LazyOnce V`. It is empty before the key
  is drawn. `OracleComp.LazyOnce.consume L samp` uses the key, drawing it with `samp` at the
  first use. For a lens with the PutGet and PutPut laws, this step satisfies the conditions above.

A computation `ob.mapLens l` reaches the handler only at the queries `l.toFunA t₀`, so for it the
conditions are needed only at those queries. The proof moves the lens into the handler with
`OracleComp.simulateQ_mapLens`.

The joint law of output and final state holds in any monad with the instances of
`OracleComp.simulateQ_intertwine_of_invariant`. The law of the output alone needs a sampler that
loses no mass, because the eager side draws even when the lazy side never does. The statements
of the output law are for `OracleComp spec'` with answer measures, which includes `ProbComp`.

## Main definitions

* `OracleComp.fillView L empty draw`: fill the slot of `L` with a draw of `draw` if it is empty.
* `OracleComp.getOrSample L samp`: read an `Option V` slot, drawing a value when it is empty.
* `OracleComp.LazyOnce V`: a key that is not drawn yet, drawn and not used yet, or used.
* `OracleComp.LazyOnce.consume L samp`: use the key in the slot of `L`.

## Main statements

* `OracleComp.evalDistEq_simulateQ_run_fillView`: filling an empty slot before a run has the
  joint law of output and final state of filling it after the run.
* `OracleComp.evalDistEq_simulateQ_run'_fillView`: the same for the output alone, in
  `OracleComp spec'` with answer measures.
* `OracleComp.evalDistEq_simulateQ_mapLens_run'_fillView`: the same for `ob.mapLens l`, with
  conditions only at the queries that `ob.mapLens l` can make.
* `OracleComp.evalDistEq_simulateQ_run'_put_some`: an `Option V` slot.
* `OracleComp.get_ne_none_of_mem_support_run_getOrSample` and
  `OracleComp.bind_run_getOrSample_put_some`: the step `getOrSample` satisfies the conditions.
* `OracleComp.LazyOnce.evalDistEq_simulateQ_run'_put_ready`: a key used at most once.
* `OracleComp.LazyOnce.get_ne_uninit_of_mem_support_run_consume` and
  `OracleComp.LazyOnce.bind_run_consume_put_ready`: the step `consume` satisfies the conditions.

## Source

This file ports `Computational/Proofs/GameHop/Swap.lean` in Google DeepMind's
code-verification repository at `808b4b7`. It adapts CacheLens, fill,
evalDistEq_eager_eq_lazy_of_lens, getSlot, LazyOnce, consume, fillOnce and
evalDistEq_consume_comm. `OracleComp.LazyOnce` is DeepMind's definition. The proof of
`OracleComp.evalDistEq_simulateQ_run_fillView` follows DeepMind's proof of
evalDistEq_eager_eq_lazy_of_lens.

The changes from the source: the slot is selected by a `PFunctor.Lens.State` and may have any
type, and the eager and lazy statements assume no lens law. One invariant takes the place of
DeepMind's two, and a full slot needs only to stay full. The `mapLens` statement takes the place
of DeepMind's restriction to the queries outside a predicate `dis`. `OracleComp.LazyOnce` lives in
a slot selected by a lens, where DeepMind's is the whole state. DeepMind's SlotM is not ported,
and its SlotComp closure lemmas have no counterpart here.

DeepMind's completion lemmas evalDistEq_simulateQ_run_of_complete and
evalDistEq_simulateQ_run'_of_complete are not ported. With every query allowed (`dis` empty) they
are `OracleComp.simulateQ_intertwine_of_invariant` with one handler as source and target. The
`run'` form follows by dropping the final completion.

## Related statements

Caching each answer of a sampler on first use is compared with a table drawn up front by
`OracleComp.evalDist_simulateQ_withCaching_run'_eq_table` and
`OracleComp.evalDist_simulateQ_withCaching_run'_eq_mPi`. `PRFScheme.firstUseImpl` draws a PRF key
at the first use of a name. DeepMind's association-list caches are not ported.
`QueryImpl.evalDist_withCaching_run_bind_run_swap` covers their commutation for any handler that
answers in `OracleComp spec` under answer measures with countable answer types.
`QueryImpl.ListCache.adaptive_projection` and `QueryImpl.withCaching_run_of_mem_support` cover
their congruence and idempotence.
-/

public section

open OracleSpec

universe u u₀ u' v

namespace OracleComp

variable {S τ : Type}

/-! ## Filling a slot -/

/-- Fill the slot of the state lens `L` with a draw of `draw` when `empty` holds of the slot, and
return the state unchanged otherwise.

This adapts fill and fillOnce in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/Swap.lean`) to a slot of any type. -/
def fillView {m : Type → Type v} [Monad m] (L : PFunctor.Lens.State S τ) (empty : τ → Bool)
    (draw : m τ) (s : S) : m S :=
  if empty (L.get s) then (fun t ↦ L.put t s) <$> draw else pure s

/-- An empty slot is filled with a draw of `draw`. -/
theorem fillView_of_empty {m : Type → Type v} [Monad m] (L : PFunctor.Lens.State S τ)
    (empty : τ → Bool) (draw : m τ) {s : S} (h : empty (L.get s) = true) :
    fillView L empty draw s = (fun t ↦ L.put t s) <$> draw := by
  simp [fillView, h]

/-- A full slot is kept. -/
theorem fillView_of_not_empty {m : Type → Type v} [Monad m] (L : PFunctor.Lens.State S τ)
    (empty : τ → Bool) (draw : m τ) {s : S} (h : empty (L.get s) = false) :
    fillView L empty draw s = pure s := by
  simp [fillView, h]

/-! ## Eager and lazy runs -/

/-- **Eager and lazy sampling of a slot, joint law.** Let `L` select a slot of the state of
`impl`, and let `inv` be an invariant that every step of `impl` preserves. Suppose that, from
states satisfying `inv`, every step keeps a full slot full. Suppose also the following for such
a state `s` with an empty slot. Drawing `x ← draw` and running the step from `L.put x s` has the
joint law of running the step from `s` and then filling the slot with `OracleComp.fillView`.
Then the same holds for the run of every oracle computation from such a state. -/
theorem evalDistEq_simulateQ_run_fillView
    {ι : Type u} {spec : OracleSpec.{u, 0} ι} {α : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (impl : QueryImpl spec (StateT S m)) (L : PFunctor.Lens.State S τ) (empty : τ → Bool)
    (draw : m τ) (inv : S → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hkeep : ∀ t s, inv s → empty (L.get s) = false →
      ∀ z ∈ support ((impl t).run s), empty (L.get z.2) = false)
    (hcomm : ∀ t s, inv s → empty (L.get s) = true →
      (do let x ← draw; (impl t).run (L.put x s)) =ᵈ
        (do let z ← (impl t).run s; let s' ← fillView L empty draw z.2; pure (z.1, s')))
    (oa : OracleComp spec α) (s : S) (hs : inv s) (hempty : empty (L.get s) = true) :
    (do let x ← draw; (simulateQ impl oa).run (L.put x s)) =ᵈ
      (do
        let z ← (simulateQ impl oa).run s
        let s' ← fillView L empty draw z.2
        pure (z.1, s')) := by
  have step : ∀ (q : spec.Domain) (s : S), inv s →
      (impl q).run s >>= (fun z ↦ fillView L empty draw z.2 >>= fun s' ↦ pure (z.1, s')) =ᵈ
        fillView L empty draw s >>= fun s' ↦ (impl q).run s' := by
    intro q s hs
    cases h : empty (L.get s) with
    | true =>
      rw [fillView_of_empty L empty draw h, bind_map_left]
      exact (hcomm q s hs h).symm
    | false =>
      rw [fillView_of_not_empty L empty draw h, pure_bind]
      have hrun : ((impl q).run s >>= fun z ↦
          fillView L empty draw z.2 >>= fun s' ↦ pure (z.1, s')) = (impl q).run s := by
        calc _ = (impl q).run s >>= pure :=
              MonadAttach.bind_congr_of_forall_mem_support _ fun z hz ↦ by
                rw [fillView_of_not_empty L empty draw (hkeep q s hs h z hz), pure_bind]
          _ = _ := bind_pure _
      rw [hrun]
  have h := evalDistEq_iff_evalDist_eq.mpr
    (simulateQ_intertwine_of_invariant impl impl (fillView L empty draw) inv hinv step oa s hs)
  rw [fillView_of_empty L empty draw hempty, bind_map_left] at h
  exact h.symm

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'}
  [OracleSpec.AnswerMeasure spec']

/-- **Eager and lazy sampling of a slot.** Let the conditions of
`OracleComp.evalDistEq_simulateQ_run_fillView` hold, in `OracleComp spec'` with answer measures.
Then drawing `x ← draw` and running from `L.put x s` has the output law of running from `s`.

This adapts evalDistEq_eager_eq_lazy_of_lens in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Swap.lean`) to a slot of any type. -/
theorem evalDistEq_simulateQ_run'_fillView {α : Type}
    (impl : QueryImpl spec (StateT S (OracleComp spec'))) (L : PFunctor.Lens.State S τ)
    (empty : τ → Bool) (draw : OracleComp spec' τ) (inv : S → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hkeep : ∀ t s, inv s → empty (L.get s) = false →
      ∀ z ∈ support ((impl t).run s), empty (L.get z.2) = false)
    (hcomm : ∀ t s, inv s → empty (L.get s) = true →
      (do let x ← draw; (impl t).run (L.put x s)) =ᵈ
        (do let z ← (impl t).run s; let s' ← fillView L empty draw z.2; pure (z.1, s')))
    (oa : OracleComp spec α) (s : S) (hs : inv s) (hempty : empty (L.get s) = true) :
    (do let x ← draw; (simulateQ impl oa).run' (L.put x s)) =ᵈ (simulateQ impl oa).run' s := by
  have h := (evalDistEq_simulateQ_run_fillView impl L empty draw inv hinv hkeep hcomm oa s hs
    hempty).map Prod.fst
  simp only [map_bind, map_pure, ← StateT.run'_eq] at h
  refine h.trans ?_
  have hdrop := EvalDistEq.bind_right ((simulateQ impl oa).run s) fun z ↦
    EvalDistEq.bind_const (fillView L empty draw z.2) (pure z.1 : OracleComp spec' α)
  simpa only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def] using hdrop

/-- **Eager and lazy sampling of a slot, for a transported computation.** Let `l` be a lens from
the queries of `spec₀` to those of `spec`. The computation `ob.mapLens l` makes only queries of the
form `l.toFunA t₀`, so the conditions of `OracleComp.evalDistEq_simulateQ_run'_fillView` are
needed only at those queries. -/
theorem evalDistEq_simulateQ_mapLens_run'_fillView {ι₀ : Type u₀}
    {spec₀ : OracleSpec.{u₀, 0} ι₀} {α : Type}
    (impl : QueryImpl spec (StateT S (OracleComp spec')))
    (l : PFunctor.Lens spec₀.toPFunctor spec.toPFunctor) (L : PFunctor.Lens.State S τ)
    (empty : τ → Bool) (draw : OracleComp spec' τ) (inv : S → Prop)
    (hinv : ∀ t₀ s, inv s → ∀ z ∈ support ((impl (l.toFunA t₀)).run s), inv z.2)
    (hkeep : ∀ t₀ s, inv s → empty (L.get s) = false →
      ∀ z ∈ support ((impl (l.toFunA t₀)).run s), empty (L.get z.2) = false)
    (hcomm : ∀ t₀ s, inv s → empty (L.get s) = true →
      (do let x ← draw; (impl (l.toFunA t₀)).run (L.put x s)) =ᵈ
        (do
          let z ← (impl (l.toFunA t₀)).run s
          let s' ← fillView L empty draw z.2
          pure (z.1, s')))
    (ob : OracleComp spec₀ α) (s : S) (hs : inv s) (hempty : empty (L.get s) = true) :
    (do let x ← draw; (simulateQ impl (ob.mapLens l)).run' (L.put x s)) =ᵈ
      (simulateQ impl (ob.mapLens l)).run' s := by
  have hrun : ∀ t₀ s, (impl.comapLens l t₀).run s =
      (fun z ↦ (l.toFunB t₀ z.1, z.2)) <$> (impl (l.toFunA t₀)).run s := fun t₀ s ↦ by
    rw [QueryImpl.comapLens_apply, StateT.run_map]
  simp only [simulateQ_mapLens]
  refine evalDistEq_simulateQ_run'_fillView (impl.comapLens l) L empty draw inv ?_ ?_ ?_ ob s hs
    hempty
  · intro t₀ s hs z hz
    rw [hrun, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hinv t₀ s hs w hw
  · intro t₀ s hs he z hz
    rw [hrun, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hkeep t₀ s hs he w hw
  · intro t₀ s hs he
    have h := (hcomm t₀ s hs he).map fun z ↦ (l.toFunB t₀ z.1, z.2)
    simp only [map_bind, map_pure] at h
    simpa only [hrun, bind_map_left] using h

/-! ## An optional slot -/

/-- Read the slot of the state lens `L`. A full slot `some v` answers `v` and keeps the state. An
empty slot draws `v ← samp`, stores `some v` and answers `v`.

This adapts getSlot in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/Swap.lean`), which uses a slot that is the whole state. -/
def getOrSample {m : Type → Type v} [Monad m] {V : Type} (L : PFunctor.Lens.State S (Option V))
    (samp : m V) : StateT S m V :=
  StateT.mk fun s ↦ match L.get s with
    | some v => pure (v, s)
    | none => (fun v ↦ (v, L.put (some v) s)) <$> samp

/-- A step of `OracleComp.getOrSample` keeps a full slot full. This is the condition `hkeep` of
`OracleComp.evalDistEq_simulateQ_run'_put_some` for the step `getOrSample L samp`. -/
theorem get_ne_none_of_mem_support_run_getOrSample {m : Type → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m] {V : Type} (L : PFunctor.Lens.State S (Option V))
    (samp : m V) {s : S} (hs : L.get s ≠ none) :
    ∀ z ∈ support ((getOrSample L samp).run s), L.get z.2 ≠ none := by
  intro z hz
  cases h : L.get s with
  | none => exact absurd h hs
  | some v =>
    simp [getOrSample, h] at hz
    simp [hz, h]

/-- **Reading the slot commutes with drawing it.** Let `L` satisfy the PutGet law, and let the
slot of `s` be `none`. Drawing `v ← samp` and then reading from `L.put (some v) s` is the same
computation as reading from `s` and then filling the slot with `OracleComp.fillView`. This gives
the condition `hcomm` of `OracleComp.evalDistEq_simulateQ_run'_put_some` for the step
`getOrSample L samp`. -/
theorem bind_run_getOrSample_put_some {m : Type → Type v} [Monad m] [LawfulMonad m] {V : Type}
    (L : PFunctor.Lens.State S (Option V)) [L.IsPutGet] (samp : m V) {s : S}
    (hs : L.get s = none) :
    (do let v ← samp; (getOrSample L samp).run (L.put (some v) s)) =
      (do
        let z ← (getOrSample L samp).run s
        let s' ← fillView L Option.isNone (some <$> samp) z.2
        pure (z.1, s')) := by
  simp [getOrSample, hs, PFunctor.Lens.State.get_put, fillView]

/-- **Eager and lazy sampling of an optional slot.** Let `L` select a slot of type `Option V`
of the state of `impl`, and let `inv` be an invariant that every step of `impl` preserves.
Suppose that, from states satisfying `inv`, every step keeps a filled slot filled. Suppose also
the following for such a state `s` with slot `none`. Drawing `v ← samp` and running the step
from `L.put (some v) s` has the joint law of running the step from `s` and then filling the
slot. Then drawing `v ← samp` and running a computation from `L.put (some v) s` has the output
law of running it from `s`. For a lens with the PutGet law, the step `getOrSample L samp`
satisfies the conditions by `OracleComp.get_ne_none_of_mem_support_run_getOrSample` and
`OracleComp.bind_run_getOrSample_put_some`.

This adapts evalDistEq_eager_eq_lazy_of_lens in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Swap.lean`). -/
theorem evalDistEq_simulateQ_run'_put_some {V α : Type}
    (impl : QueryImpl spec (StateT S (OracleComp spec'))) (L : PFunctor.Lens.State S (Option V))
    (samp : OracleComp spec' V) (inv : S → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hkeep : ∀ t s, inv s → L.get s ≠ none → ∀ z ∈ support ((impl t).run s), L.get z.2 ≠ none)
    (hcomm : ∀ t s, inv s → L.get s = none →
      (do let v ← samp; (impl t).run (L.put (some v) s)) =ᵈ
        (do
          let z ← (impl t).run s
          let s' ← fillView L Option.isNone (some <$> samp) z.2
          pure (z.1, s')))
    (oa : OracleComp spec α) (s : S) (hs : inv s) (hnone : L.get s = none) :
    (do let v ← samp; (simulateQ impl oa).run' (L.put (some v) s)) =ᵈ
      (simulateQ impl oa).run' s := by
  have h := evalDistEq_simulateQ_run'_fillView impl L Option.isNone (some <$> samp) inv hinv
    (fun t s hs he z hz ↦ by
      have hne : L.get s ≠ none := Option.isSome_iff_ne_none.mp (by simpa using he)
      simpa [Option.isSome_iff_ne_none] using hkeep t s hs hne z hz)
    (fun t s hs he ↦ by
      rw [bind_map_left]
      exact hcomm t s hs (by simpa using he))
    oa s hs (by simp [hnone])
  rwa [bind_map_left] at h

/-! ## A key used at most once -/

/-- The slot of a key that is used at most once: the key is not drawn yet, drawn and not used
yet, or used.

This is LazyOnce in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/Swap.lean`). -/
inductive LazyOnce (V : Type) : Type where
  /-- The key is not drawn yet. -/
  | uninit
  /-- The key `v` is drawn and not used yet. -/
  | ready (v : V)
  /-- The key is used. -/
  | consumed
  deriving DecidableEq

namespace LazyOnce

variable {V : Type}

/-- Whether the key is not drawn yet. -/
def isUninit : LazyOnce V → Bool
  | uninit => true
  | ready _ => false
  | consumed => false

/-- A key is not drawn yet exactly when it is `uninit`. -/
theorem isUninit_eq_true_iff {x : LazyOnce V} : isUninit x = true ↔ x = uninit := by
  cases x <;> simp [isUninit]

/-- A key is drawn or used exactly when it is not `uninit`. -/
theorem isUninit_eq_false_iff {x : LazyOnce V} : isUninit x = false ↔ x ≠ uninit := by
  cases x <;> simp [isUninit]

/-- Use the key in the slot of the state lens `L`. A key that is not drawn yet is drawn with
`samp`. The first use answers `some v` for the key `v` and marks the key used. For a lens with
the PutGet law, every later use answers `none` and keeps the state.

This adapts consume in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/Swap.lean`), which uses a slot that is the whole state. -/
@[expose]
def consume {m : Type → Type v} [Monad m] (L : PFunctor.Lens.State S (LazyOnce V)) (samp : m V) :
    StateT S m (Option V) :=
  StateT.mk fun s ↦ match L.get s with
    | uninit => (fun v ↦ (some v, L.put consumed s)) <$> samp
    | ready v => pure (some v, L.put consumed s)
    | consumed => pure (none, s)

/-- For a lens with the PutGet law, a step of `OracleComp.LazyOnce.consume` never returns a drawn
or used key to `uninit`. This is the condition `hkeep` of
`OracleComp.LazyOnce.evalDistEq_simulateQ_run'_put_ready` for the step `consume L samp`. -/
theorem get_ne_uninit_of_mem_support_run_consume {m : Type → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m] (L : PFunctor.Lens.State S (LazyOnce V)) [L.IsPutGet]
    (samp : m V) {s : S} (hs : L.get s ≠ uninit) :
    ∀ z ∈ support ((consume L samp).run s), L.get z.2 ≠ uninit := by
  intro z hz
  cases h : L.get s with
  | uninit => exact absurd h hs
  | ready v =>
    simp [consume, h] at hz
    simp [hz, PFunctor.Lens.State.get_put]
  | consumed =>
    simp [consume, h] at hz
    simp [hz, h]

/-- **The use of a key commutes with drawing it.** Let `L` satisfy the PutGet and PutPut laws,
and let the key in the slot of `s` be not drawn yet. Drawing the key `v ← samp` and then using it
from `L.put (ready v) s` is the same computation as using it from `s` and then filling the slot
with `OracleComp.fillView`. This gives the condition `hcomm` of
`OracleComp.LazyOnce.evalDistEq_simulateQ_run'_put_ready` for the step `consume L samp`.

This adapts evalDistEq_consume_comm in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Swap.lean`), stated there in distribution and for a slot
that is the whole state. -/
theorem bind_run_consume_put_ready {m : Type → Type v} [Monad m] [LawfulMonad m]
    (L : PFunctor.Lens.State S (LazyOnce V)) [L.IsPutGet] [L.IsPutPut] (samp : m V) {s : S}
    (hs : L.get s = uninit) :
    (do let v ← samp; (consume L samp).run (L.put (ready v) s)) =
      (do
        let z ← (consume L samp).run s
        let s' ← fillView L isUninit (ready <$> samp) z.2
        pure (z.1, s')) := by
  simp [consume, hs, PFunctor.Lens.State.get_put, PFunctor.Lens.State.put_put, fillView,
    isUninit]

/-- **Eager and lazy sampling of a key used at most once.** Let `L` select a slot of type
`LazyOnce V` of the state of `impl`, and let `inv` be an invariant that every step of `impl`
preserves. Suppose that, from states satisfying `inv`, no step returns a drawn or used key to
`uninit`. Suppose also the following for such a state `s` with key `uninit`. Drawing
`v ← samp` and running the step from `L.put (ready v) s` has the joint law of running the step
from `s` and then filling the slot. Then drawing `v ← samp` and running a computation from
`L.put (ready v) s` has the output law of running it from `s`. The step `consume L samp`
satisfies the conditions by `OracleComp.LazyOnce.get_ne_uninit_of_mem_support_run_consume` and
`OracleComp.LazyOnce.bind_run_consume_put_ready`.

The statement completes LazyOnce, fillOnce and evalDistEq_consume_comm in Google DeepMind's
code-verification repository at `808b4b7` (`Computational/Proofs/GameHop/Swap.lean`) to whole
runs. -/
theorem evalDistEq_simulateQ_run'_put_ready {α : Type}
    (impl : QueryImpl spec (StateT S (OracleComp spec'))) (L : PFunctor.Lens.State S (LazyOnce V))
    (samp : OracleComp spec' V) (inv : S → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hkeep : ∀ t s, inv s → L.get s ≠ uninit →
      ∀ z ∈ support ((impl t).run s), L.get z.2 ≠ uninit)
    (hcomm : ∀ t s, inv s → L.get s = uninit →
      (do let v ← samp; (impl t).run (L.put (ready v) s)) =ᵈ
        (do
          let z ← (impl t).run s
          let s' ← fillView L isUninit (ready <$> samp) z.2
          pure (z.1, s')))
    (oa : OracleComp spec α) (s : S) (hs : inv s) (huninit : L.get s = uninit) :
    (do let v ← samp; (simulateQ impl oa).run' (L.put (ready v) s)) =ᵈ
      (simulateQ impl oa).run' s := by
  have h := evalDistEq_simulateQ_run'_fillView impl L isUninit (ready <$> samp) inv hinv
    (fun t s hs he z hz ↦ isUninit_eq_false_iff.mpr
      (hkeep t s hs (isUninit_eq_false_iff.mp he) z hz))
    (fun t s hs he ↦ by
      rw [bind_map_left]
      exact hcomm t s hs (isUninit_eq_true_iff.mp he))
    oa s hs (isUninit_eq_true_iff.mpr huninit)
  rwa [bind_map_left] at h

end LazyOnce

end OracleComp
