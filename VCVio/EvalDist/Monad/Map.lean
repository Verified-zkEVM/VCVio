/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.Monad.Basic

/-!
# Support of computations with `map`

The support of a constant map: `(fun _ => y) <$> mx` has support `{y}` when `mx` has a possible
output. Its finite support is `{y}` when `mx` has a possible output, and empty otherwise.

Support and finite support are `support` and `finSupport` from
`VCVio/EvalDist/Defs/Support.lean`: the set of values a computation can return, given by
`MonadAttach m`, and the same set as a `Finset`, given by `HasEvalFinset m`. The lemmas assume
`[LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]`.
-/

@[expose] public section

universe u v w

variable {α β γ : Type u} {m : Type u → Type v} [Monad m]

open ENNReal

/-! ## Support of a constant map -/

section const_support

variable [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m] (mx : m α) (y : β)

@[aesop safe norm, grind .]
lemma support_map_const
    (hx : (support mx).Nonempty) :
    support ((fun _ => y) <$> mx) = {y} := by
  aesop

@[grind .]
lemma finSupport_map_const
    [DecidableEq α] [DecidableEq β] [HasEvalFinset m] :
    finSupport ((fun _ => y) <$> mx) =
      if (finSupport mx).Nonempty then {y} else ∅ := by
  grind

end const_support
