/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import ToMathlib.Control.OptionT

/-!
# Simulating `OptionT` computations

A computation in `OptionT (OracleComp spec) α` is an `OracleComp spec (Option α)` that returns
`none` when it fails. For a handler `impl : QueryImpl spec n`, `simulateQ impl` turns it into a
computation in `OptionT n α`: `impl` answers the queries, and a failure stays a failure. This file
proves that `simulateQ` commutes with the `OptionT` operations: `pure`, `failure`, bind,
`OptionT.lift`, `Option.elim`, `Option.elimM`, `mapM` over lists and vectors, and `forIn` over
lists. The general theory of `simulateQ` is in `VCVio/OracleComp/SimSemantics/SimulateQ.lean`.

## Main statements

* `simulateQ_optionT_bind`: the simulation of an `OptionT` bind is the `OptionT` bind of the
  simulations.
* `simulateQ_optionT_list_forIn`: the simulation of an `OptionT` loop over a list is the loop of
  the simulated bodies.
* `simulateQ_optionT_forIn_yield_pure_some`, `simulateQ_optionT_forIn_yield_pure_none`: a loop
  whose simulated bodies all return the accumulator unchanged returns `pure (some init)`, and a
  loop of pure checks of which one fails returns `pure none`.
-/

@[expose] public section

open OracleComp Prod

universe u v w

variable {α β γ : Type u}

variable {ι} {spec : OracleSpec ι} {r n : Type u → Type*} [Monad n] (impl : QueryImpl spec n)

/-- `simulateQ` commutes with `Option.elim` on a fixed `Option` value. -/
@[simp, grind =] lemma simulateQ_option_elim (x : Option α) (my : OracleComp spec β)
    (my' : α → OracleComp spec β) : simulateQ impl (x.elim my my') =
    x.elim (simulateQ impl my) (fun x => simulateQ impl (my' x)) := by
  cases x <;> simp

/-- `simulateQ` preserves a pure `OptionT` computation. -/
@[simp] lemma simulateQ_optionT_pure (x : α) :
    simulateQ impl (pure x : OptionT (OracleComp spec) α) = (pure x : OptionT n α) :=
  simulateQ_pure impl (some x)

/-- `simulateQ` maps an `OptionT` `failure` (whose run is the underlying `pure none`) to
`failure`: the `failure` companion of `simulateQ_pure` for `OptionT`-monadic computations.
Both sides are definitionally `pure none`, but the `failure` spelling is what a failed
`guard` rewrites to in a simulated verifier body. -/
lemma simulateQ_optionT_failure :
    simulateQ impl ((failure : OptionT (OracleComp spec) α) : OracleComp spec (Option α))
      = (failure : OptionT n α) :=
  simulateQ_pure impl none

variable [LawfulMonad n]

/-- `simulateQ` commutes with `Option.elimM`, which runs `mx` and continues with `my` on `none`
and with `my'` on `some`. -/
@[simp, grind =] lemma simulateQ_option_elimM (mx : OracleComp spec (Option α))
    (my : OracleComp spec β) (my' : α → OracleComp spec β) :
    simulateQ impl (Option.elimM mx my my') =
    Option.elimM (simulateQ impl mx) (simulateQ impl my) (fun x => simulateQ impl (my' x)) := by
  simp [Option.elimM]

/-- `simulateQ` distributes through `OptionT.bind`, stated via `OptionT.run`. -/
lemma simulateQ_optionT_bind_run
    (mx : OptionT (OracleComp spec) α) (f : α → OptionT (OracleComp spec) β) :
    simulateQ impl (mx >>= f).run =
    (simulateQ impl mx.run >>= fun a => simulateQ impl (f a).run : OptionT n β) := by
  rw [OptionT.run_bind, Option.elimM, simulateQ_bind]
  exact bind_congr fun x => by cases x <;> simp

/-- `simulateQ` distributes through `OptionT.bind`, stated via `Option.elimM`. -/
lemma simulateQ_optionT_bind_elimM
    (mx : OptionT (OracleComp spec) α) (f : α → OptionT (OracleComp spec) β) :
    simulateQ impl (mx >>= f).run =
    Option.elimM (simulateQ impl mx.run) (pure none) (fun a => simulateQ impl (f a).run) := by
  simp

/-- `simulateQ` distributes through `OptionT.bind`: the simulated OptionT-bind is the
    OptionT-bind of the simulated pieces. -/
lemma simulateQ_optionT_bind
    (mx : OptionT (OracleComp spec) α) (f : α → OptionT (OracleComp spec) β) :
    simulateQ impl (mx >>= f : OptionT (OracleComp spec) β) =
    (simulateQ impl mx >>= fun a => simulateQ impl (f a) : OptionT n β) :=
  simulateQ_optionT_bind_run impl mx f

/-- `simulateQ` commutes with `OptionT.lift`. -/
@[simp] lemma simulateQ_optionT_lift
    (comp : OracleComp spec α) :
    simulateQ impl (OptionT.lift comp : OptionT (OracleComp spec) α) =
      (OptionT.lift (simulateQ impl comp) : OptionT n α) := by
  simp only [OptionT.lift, OptionT.mk, simulateQ_bind, simulateQ_pure]

/-- `simulateQ impl` as a monad morphism between the `OptionT` monads. -/
private theorem simulateQ_optionT_isMonadHom :
    Cslib.IsMonadHom (OptionT (OracleComp spec)) (OptionT n) (fun {_} mx ↦ simulateQ impl mx) :=
  .mk' (simulateQ_optionT_pure impl) (simulateQ_optionT_bind impl)

/-! ## `mapM` over `OptionT`

When every step of a `mapM` resolves to `pure (some _)` under `simulateQ`,
the whole `mapM` resolves to `pure (some _)` of the pointwise mapped collection.
These are the `List` and `Vector` companions to `simulateQ_optionT_bind_run` /
`simulateQ_optionT_lift`. -/

/-- `simulateQ` over `List.mapM` in `OptionT`: when each step is `pure (some (g x))`
under `simulateQ`, the whole `mapM` is `pure (some (l.map g))`. -/
lemma simulateQ_optionT_list_mapM_pure
    (f : α → OptionT (OracleComp spec) β) (g : α → β) (l : List α)
    (hfg : ∀ x, simulateQ impl (f x : OracleComp spec (Option β)) =
      (pure (some (g x)) : n (Option β))) :
    simulateQ impl ((l.mapM f : OptionT (OracleComp spec) (List β)) :
      OracleComp spec (Option (List β))) =
    (pure (some (l.map g)) : n (Option (List β))) := by
  refine ((simulateQ_optionT_isMonadHom impl).map_listMapM f l).trans ?_
  exact (congrArg (l.mapM (m := OptionT n) ·) (funext hfg)).trans List.mapM_pure

/-- `simulateQ` over `Vector.mapM` in `OptionT`: when each step is `pure (some (g x))`
under `simulateQ`, the whole `mapM` is `pure (some (xs.map g))`. -/
lemma simulateQ_optionT_vector_mapM_pure {k : ℕ}
    (f : α → OptionT (OracleComp spec) β) (g : α → β) (xs : Vector α k)
    (hfg : ∀ x, simulateQ impl (f x : OracleComp spec (Option β)) =
      (pure (some (g x)) : n (Option β))) :
    simulateQ impl ((xs.mapM f : OptionT (OracleComp spec) (Vector β k)) :
      OracleComp spec (Option (Vector β k))) =
    (pure (some (xs.map g)) : n (Option (Vector β k))) := by
  have hF := simulateQ_optionT_isMonadHom impl
  refine (map_inj_right (m := OptionT n) fun h ↦ Vector.toArray_inj.mp h).mp ?_
  calc Vector.toArray <$> (simulateQ impl (xs.mapM f) : OptionT n (Vector β k))
      = List.toArray <$> (simulateQ impl (xs.toList.mapM f) : OptionT n (List β)) := by
        rw [← hF.map_map, Vector.toArray_mapM, Array.mapM_eq_mapM_toList, hF.map_map]
        rfl
    _ = List.toArray <$> (pure (xs.toList.map g) : OptionT n (List β)) :=
        congrArg (List.toArray <$> ·) (simulateQ_optionT_list_mapM_pure impl f g xs.toList hfg)
    _ = Vector.toArray <$> (pure (xs.map g) : OptionT n (Vector β k)) := by
        simp only [map_pure]; congr 1; grind

/-! ## `forIn` over `OptionT`

The `List` companions to `simulateQ_optionT_bind`/`_lift` for an `OptionT`-monadic loop. -/

/-- `simulateQ` distributes over an `OptionT`-monadic `forIn` on a list: the `OptionT`-loop
sibling of `simulateQ_list_forIn`. The body lives in `OptionT (OracleComp spec)`, where
`simulateQ impl` is also a monad morphism, so it commutes with the loop. Needed to push `simulateQ`
past a verifier's spot-check `for j in List.finRange t do …` when that loop is `OptionT`-monadic. -/
lemma simulateQ_optionT_list_forIn (xs : List α) (init : β)
    (body : α → β → OptionT (OracleComp spec) (ForInStep β)) :
    simulateQ impl ((forIn xs init body : OptionT (OracleComp spec) β) :
        OracleComp spec (Option β))
      = ((forIn xs init (fun a b => simulateQ impl (body a b)) : OptionT n β) :
        n (Option β)) :=
  (simulateQ_optionT_isMonadHom impl).map_listForIn xs init body

/-- If under `simulateQ` each loop body yields the accumulator unchanged when its condition
`cond a` holds and fails otherwise, the whole `OptionT`-monadic `forIn` yields `init` when every
condition holds and fails otherwise. -/
private lemma simulateQ_optionT_forIn_yield_ite (xs : List α) (init : β)
    (body : α → β → OptionT (OracleComp spec) (ForInStep β))
    (cond : α → Prop) [DecidablePred cond]
    (hbody : ∀ a, simulateQ impl ((body a init : OptionT (OracleComp spec) (ForInStep β)) :
        OracleComp spec (Option (ForInStep β)))
      = (pure (if cond a then some (ForInStep.yield init) else none) :
          n (Option (ForInStep β)))) :
    simulateQ impl ((forIn xs init body : OptionT (OracleComp spec) β) :
        OracleComp spec (Option β))
      = (pure (if ∀ a ∈ xs, cond a then some init else none) : n (Option β)) := by
  rw [simulateQ_optionT_list_forIn]
  induction xs with
  | nil => simp; rfl
  | cons x rest ih =>
      rw [List.forIn_cons]
      refine (congrArg (fun y : OptionT n _ ↦ y >>= _) (hbody x)).trans ?_
      by_cases hx : cond x
      · rw [ite_eq_left hx]
        exact (pure_bind (m := OptionT n) _ _).trans (by simpa [hx] using ih)
      · rw [ite_eq_right hx]
        exact (failure_bind (m := OptionT n) _).trans (by simp [hx]; rfl)

/-- If under `simulateQ` every loop body resolves to `pure (some (ForInStep.yield init))` (yields
the accumulator unchanged at the initial value), the whole `OptionT`-monadic `forIn` resolves to
`pure (some init)`. Discharges a verifier spot-check loop whose body is a sequence of oracle reads
followed by an always-passing `guard` (under the relevant accept hypothesis). The constant-yield
`OptionT` companion to `simulateQ_list_forIn`. -/
lemma simulateQ_optionT_forIn_yield_pure_some (xs : List α) (init : β)
    (body : α → β → OptionT (OracleComp spec) (ForInStep β))
    (hbody : ∀ a, simulateQ impl ((body a init : OptionT (OracleComp spec) (ForInStep β)) :
        OracleComp spec (Option (ForInStep β)))
      = (pure (some (ForInStep.yield init)) : n (Option (ForInStep β)))) :
    simulateQ impl ((forIn xs init body : OptionT (OracleComp spec) β) :
        OracleComp spec (Option β))
      = (pure (some init) : n (Option β)) := by
  simpa using simulateQ_optionT_forIn_yield_ite impl xs init body (fun _ => True)
    (by simpa using hbody)

/-- Failing companion to `simulateQ_optionT_forIn_yield_pure_some`: if each loop body, under
`simulateQ`, resolves to `pure (some (ForInStep.yield init))` when its per-element condition
`cond a` holds and to `pure none` otherwise, and *some* element of the list fails its
condition, then the whole `OptionT`-monadic `forIn` resolves to `pure none` (the failure
propagates through the remaining `OptionT` binds). Together the two lemmas characterize a
guarded spot-check loop: `pure (some init)` iff every condition holds, `pure none`
otherwise. -/
lemma simulateQ_optionT_forIn_yield_pure_none (xs : List α) (init : β)
    (body : α → β → OptionT (OracleComp spec) (ForInStep β))
    (cond : α → Prop) [DecidablePred cond]
    (hbody : ∀ a, simulateQ impl ((body a init : OptionT (OracleComp spec) (ForInStep β)) :
        OracleComp spec (Option (ForInStep β)))
      = (pure (if cond a then some (ForInStep.yield init) else none) :
          n (Option (ForInStep β))))
    (hfail : ¬ ∀ a ∈ xs, cond a) :
    simulateQ impl ((forIn xs init body : OptionT (OracleComp spec) β) :
        OracleComp spec (Option β))
      = (pure none : n (Option β)) := by
  rw [simulateQ_optionT_forIn_yield_ite impl xs init body cond hbody, ite_eq_right hfail]
