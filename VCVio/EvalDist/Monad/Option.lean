/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.Control.Monad.Measure.OptionT
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.EvalDist.ProbabilityBounds
public import PolyFun.Control.Monad.Measure.Failure
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Control.OptionT

/-!
# Events of optional computations

This file proves event bounds for `OptionT.mk (mx >>= f)`, a computation in `OptionT m` that
runs `mx : m α` and then a continuation `f a : m (Option β)` that may return `none`. The
measures of `OptionT m` come from the instance `instEvalDistSemanticsOptionT` in PolyFun's
`PolyFun.Control.Monad.Measure.OptionT`: the measure of an `OptionT` computation is the measure
of its `some` results, and the mass of `none` is lost. An event probability
`Pr{let y ← OptionT.mk (f a)}[p y]` is therefore the probability that `f a` returns `some y`
with `p y`. The possible outputs of `mx` are `support mx`, given by `MonadAttach m` with the laws of
`ExactMonadAttach m`.

The same PolyFun file holds the laws for `OptionT.lift` and for `guard`, such as
`OptionT.prEvent_lift` and `OptionT.prEvent_bind_guard`.

## Main statements

* `OptionT.prEvent_liftM_bind_mk` moves a lifted draw inside `OptionT.mk` so that a bound on
  the underlying bind applies to the whole event.
* `OptionT.prEvent_mk_bind_eq_one_of_support`: if `mx` is lossless and every continuation from a
  possible output of `mx` returns `some y` with `p y` true with probability one, then so does
  `OptionT.mk (mx >>= f)`.
* `OptionT.prEvent_mk_bind_le_of_forall_le`: a bound on the event probability of every
  continuation from a possible output of `mx` bounds the event probability of
  `OptionT.mk (mx >>= f)`. No computation needs to be lossless.
-/

public section

open MeasureTheory

universe v

namespace OptionT

section sequencing

variable {m : Type → Type v} [Monad m] [LawfulMonad m] {α β : Type}

/-- A wrapped bind is a lifted prefix followed by the wrapped continuations. -/
theorem mk_bind_eq_lift_bind (mx : m α) (f : α → m (Option β)) :
    OptionT.mk (mx >>= f) = (OptionT.lift mx >>= fun a ↦ OptionT.mk (f a) : OptionT m β) := by
  simp [OptionT.ext_iff]

/-- An event after a lifted prefix can be observed by wrapping the whole bind once.
This keeps the state sampled by the prefix inside the underlying computation. -/
theorem prEvent_liftM_bind_mk [EvalDistSemantics m] (mx : m α) (f : α → m (Option β))
    (p : β → Prop) :
    Pr{let a ← liftM mx; let b ← OptionT.mk (f a)}[p b] =
      Pr{let b ← OptionT.mk (mx >>= f)}[p b] := by
  rw [mk_bind_eq_lift_bind, map_bind]
  rfl

variable [MonadAttach m] [ExactMonadAttach m]

/-- Reachable outputs of a lifted computation are reachable in the computation. -/
theorem mem_support_of_mem_support_lift {mx : m α} {a : α}
    (ha : a ∈ support (OptionT.lift mx)) : a ∈ support mx := by
  rw [MonadAttach.mem_support, MonadAttach.OptionT.canReturn_iff, OptionT.run_lift,
    MonadAttach.mem_support_bind] at ha
  obtain ⟨a', ha', h⟩ := ha
  rw [MonadAttach.mem_support_pure] at h
  exact Option.some_injective _ h ▸ ha'

variable [EvalDistSemantics m] [LawfulEvalDistSemantics m]

/-- Let `mx` be lossless (`Pr{let _ ← mx}[True] = 1`). If for every possible output `a` of `mx`
the continuation `f a` returns `some y` with `p y` true with probability one, then
`OptionT.mk (mx >>= f)` does too. -/
theorem prEvent_mk_bind_eq_one_of_support (mx : m α) (hmx : Pr{let _ ← mx}[True] = 1)
    (f : α → m (Option β)) (p : β → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← OptionT.mk (f a)}[p y] = 1) :
    Pr{let y ← OptionT.mk (mx >>= f)}[p y] = 1 := by
  rw [mk_bind_eq_lift_bind]
  refine le_antisymm (prEvent_le_one _) ?_
  refine le_prEvent_bind_of_forall_le_of_support (OptionT.lift mx) ?_ _ p ?_
  · rwa [prEvent_lift]
  · exact fun a ha ↦ (h a (mem_support_of_mem_support_lift ha)).ge

/-- If for every possible output `a` of `mx` the continuation `f a` returns `some y` with `q y`
true with probability at most `ε`, then `OptionT.mk (mx >>= f)` does too. Neither `mx` nor
`f a` needs to be lossless. -/
theorem prEvent_mk_bind_le_of_forall_le (mx : m α) (f : α → m (Option β)) (q : β → Prop)
    {ε : ENNReal} (h : ∀ a ∈ support mx, Pr{let y ← OptionT.mk (f a)}[q y] ≤ ε) :
    Pr{let y ← OptionT.mk (mx >>= f)}[q y] ≤ ε := by
  rw [mk_bind_eq_lift_bind]
  exact prEvent_bind_le_of_forall_le_of_support (OptionT.lift mx) _ q fun a ha ↦
    h a (mem_support_of_mem_support_lift ha)

end sequencing

end OptionT
