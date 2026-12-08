/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.EvalDist.Monad.Support
public import VCVio.EvalDist.Defs.Measure
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Data.ENNReal.Gauss

/-!
# Support of computations with `bind`

This file registers the monad laws `bind_pure`, `bind_assoc`, `map_pure` and `Functor.map_map`
as `grind` rewrites. It also gives the support of a bind `mx >>= fun _ => my` whose continuation
ignores its input: the support of `my` when `mx` has a possible output, and empty otherwise.

Support and finite support are `support` and `finSupport` from
`VCVio/EvalDist/Defs/Support.lean`: the set of values a computation can return, given by
`MonadAttach m`, and the same set as a `Finset`, given by `HasEvalFinset m`. The lemmas assume
`[LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]`.
-/

@[expose] public section

universe u v w

variable {α β γ : Type u} {m : Type u → Type v}

/- The monad/functor laws are confluent (terminating) rewrites. Tagging them for `grind` lets it
normalize a computation's structure (`mx >>= pure = mx`, reassociation, `f <$> pure a = pure (f a)`)
*before* it expands events and measures. This turns what would otherwise be a `grind` explosion on
a structured-computation equality into a quick solve. `pure_bind` is not listed: core already ships
it in the default set (`attribute [grind <=] pure_bind` in `Init.Control.Lawful`), and re-tagging
it would add a redundant E-match entry. (The analogous `bind_pure_comp`/`map_eq_bind` laws are
deliberately omitted: their function argument sits under a binder that `grind`'s pattern compiler
cannot index; so do `pure_seq`/`seq_pure`, whose `Seq.seq` thunk argument makes even their LHS an
invalid pattern. `Functor.map_map` is binder-free and joins the set.) -/
attribute [grind =] bind_pure bind_assoc map_pure Functor.map_map

section support

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

lemma support_bind_const (mx : m α) (my : m β) :
    support (mx >>= fun _ => my) = {y ∈ support my | (support mx).Nonempty} := by
  grind [= Set.Nonempty]

lemma finSupport_bind_const [HasEvalFinset m]
    [DecidableEq β] [DecidableEq α] (mx : m α) (my : m β) :
    finSupport (mx >>= fun _ => my) = if (finSupport mx).Nonempty then finSupport my else ∅ := by
  ext x
  simp only [finSupport_bind, Finset.mem_biUnion]
  split_ifs <;> simp_all [Finset.nonempty_def]

end support
