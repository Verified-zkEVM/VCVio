/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.EvalDist.Monad.Map
public import Mathlib.Control.Lawful

/-!
# Support of `ExceptT` computations

A computation `mx : ExceptT ε m α` either fails with an error of type `ε` or succeeds with a
value of type `α`. It is a computation `mx.run : m (Except ε α)` in the underlying monad. This file
expresses the support and the finite support of `mx` through those of `mx.run`. The output
measures of `ExceptT` computations are in `PolyFun.Control.Monad.Measure.ExceptT`.

The support of `mx` is `support` from `VCVio/EvalDist/Defs/Support.lean`, the set of values `mx`
can return. Core Lean's `MonadAttach (ExceptT ε m)` instance defines it, and PolyFun specializes
that instance to a single universe as `MonadAttach.instMonadAttachExceptT`. Under it, `mx` can
return `x` exactly when `mx.run` can return `Except.ok x`. The support of `mx` is therefore the
preimage of the support of `mx.run` under `Except.ok` (`ExceptT.support_def`). A run that returns
`Except.error e` adds nothing to the support: errors are not outputs.

The finite support comes from the instance `ExceptT.instHasEvalFinsetOfDecidableEq` defined here.
It is the preimage under `Except.ok` of the finite support of `mx.run`, and it drops errors in the
same way (`ExceptT.finSupport_def`). The instance assumes `[DecidableEq ε]`, which the finite
support of `mx.run`, a `Finset (Except ε α)`, needs.

## Main statements

* `ExceptT.support_def`, `ExceptT.finSupport_def`: the support and finite support of `mx` are the
  preimages under `Except.ok` of those of `mx.run`.
* `ExceptT.support_liftM`, `ExceptT.finSupport_liftM`: lifting a computation of `m` into
  `ExceptT ε m` keeps its support and finite support.
-/

@[expose] public section

universe u v

variable {ε : Type u} {m : Type u → Type v} [Monad m] {α β γ : Type u}

namespace ExceptT

section EvalSet

@[simp]
lemma run_liftM_eq_map_ok (mx : m α) :
    (liftM mx : ExceptT ε m α).run = Except.ok <$> mx := rfl

variable [MonadAttach m]

@[aesop unsafe norm, grind =]
lemma support_def (mx : ExceptT ε m α) :
    support mx = Except.ok ⁻¹' (support mx.run) := by
  ext x
  exact MonadAttach.ExceptT.canReturn_iff

lemma mem_support_iff (mx : ExceptT ε m α) (x : α) :
    x ∈ support mx ↔ Except.ok x ∈ support mx.run := Iff.rfl

variable [LawfulMonad m] [ExactMonadAttach m]

@[simp]
lemma support_liftM (mx : m α) :
    support (liftM mx : ExceptT ε m α) = support mx := by
  ext x
  simp

end EvalSet

section EvalFinset

/-- The finite support of `mx : ExceptT ε m α` is the preimage under `Except.ok` of the finite
support of `mx.run`. Errors in the run are not outputs. -/
noncomputable instance (ε : Type u) (m : Type u → Type v) [Monad m]
    [DecidableEq ε] [MonadAttach m] [HasEvalFinset m] :
    HasEvalFinset (ExceptT ε m) where
  finSupport mx := (finSupport mx.run).preimage Except.ok
    (by intro a b; simp [Except.ok.injEq])
  coe_finSupport mx := by ext x; simp

variable [DecidableEq ε] [MonadAttach m] [HasEvalFinset m]

@[aesop unsafe norm, grind =]
lemma finSupport_def [DecidableEq α] (mx : ExceptT ε m α) :
    finSupport mx = (finSupport mx.run).preimage Except.ok
      (fun a _ => by simp [Except.ok.injEq]) := rfl

@[simp low]
lemma mem_finSupport_iff' [DecidableEq α] (mx : ExceptT ε m α) (x : α) :
    x ∈ finSupport mx ↔ Except.ok x ∈ finSupport mx.run := by
  rw [finSupport_def]
  exact Finset.mem_preimage

@[simp]
lemma finSupport_liftM [LawfulMonad m] [ExactMonadAttach m] [DecidableEq α] (mx : m α) :
    finSupport (liftM mx : ExceptT ε m α) = finSupport mx := by
  ext x
  rw [mem_finSupport_iff', mem_finSupport_iff_mem_support, mem_finSupport_iff_mem_support]
  simp

end EvalFinset

end ExceptT
