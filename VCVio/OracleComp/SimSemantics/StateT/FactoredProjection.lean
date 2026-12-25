/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Two handlers with a common projection

Let `impl₁` and `impl₂` be handlers in `StateT σ₁ m` and `StateT σ₂ m` for a lawful monad `m`. Let
`proj₁ : σ₁ → σ₂` map the states of the first to those of the second, and let `proj₂ : σ₂ → σ₂`
forget part of the second state. Suppose that the query of `impl₂` followed by `proj₂` on the final
state is the same computation from `s` and from `proj₂ s`. Suppose also that the query of `impl₁`
from `s`, followed by `proj₁`, is the query of `impl₂` from `proj₁ s`, followed by `proj₂`. Then the
runs of an oracle computation under `impl₁` and under `impl₂`, from any two initial states with the
same projection, are the same computation once the final states are projected. Two handlers on one
state type and one map `proj` are the case `proj₁ = proj₂ = proj`. Both conditions may be restricted
to states satisfying invariants that the handlers preserve.

The proofs compare both runs with the run of the handler that runs `impl₂` and applies `proj₂` to
its final state.

## Main statements

* `OracleComp.map_run_simulateQ_eq_of_query_map_factor`: the runs agree after projection, when both
  conditions hold on every state.
* `OracleComp.map_run_simulateQ_eq_of_query_map_factor_inv`: the same in a monad with supports, when
  the conditions hold on the states satisfying an invariant of each handler.
* `OracleComp.run'_simulateQ_eq_of_query_map_factor`: the outputs of the two runs are equal.

The statements adapt map_run_simulateQ_eq_of_idem_proj_inv, map_run_simulateQ_eq_of_idem_proj and
run'_simulateQ_eq_of_idem_proj in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/CompDedup.lean`).
-/

public section

universe u v

open OracleSpec

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  {σ₁ σ₂ α : Type u}

/-- **Two handlers with a common projection.** Suppose that the query of `impl₂` followed by `proj₂`
on the final state is the same computation from every state `s` and from `proj₂ s` (`hstep₂`).
Suppose also that the query of `impl₁` from `s` followed by `proj₁` is the query of `impl₂` from
`proj₁ s` followed by `proj₂` (`hstep₁`). Let `s₁` and `s₂` be states with `proj₁ s₁ = proj₂ s₂`.
Then the run of every oracle computation under `impl₁` from `s₁` and its run under `impl₂` from `s₂`
are the same computation once the final states are projected. -/
theorem map_run_simulateQ_eq_of_query_map_factor
    (impl₁ : QueryImpl spec (StateT σ₁ m)) (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj₁ : σ₁ → σ₂) (proj₂ : σ₂ → σ₂)
    (hstep₁ : ∀ t s,
      Prod.map id proj₁ <$> (impl₁ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₁ s))
    (hstep₂ : ∀ t s,
      Prod.map id proj₂ <$> (impl₂ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₂ s))
    (oa : OracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hproj : proj₁ s₁ = proj₂ s₂) :
    Prod.map id proj₁ <$> (simulateQ impl₁ oa).run s₁ =
      Prod.map id proj₂ <$> (simulateQ impl₂ oa).run s₂ := by
  let projected : QueryImpl spec (StateT σ₂ m) :=
    ⟨fun t => StateT.mk fun s => Prod.map id proj₂ <$> (impl₂ t).run s⟩
  rw [map_run_simulateQ_eq_of_query_map_eq impl₁ projected proj₁ hstep₁, hproj,
    map_run_simulateQ_eq_of_query_map_eq impl₂ projected proj₂ hstep₂]

/-- **Two handlers with a common projection, under invariants.** The conditions of
`OracleComp.map_run_simulateQ_eq_of_query_map_factor` are needed only on the states satisfying
`inv₁`, for the queries of `impl₁`, and `inv₂`, for the queries of `impl₂`. Every query of `impl₁`
preserves `inv₁` and every query of `impl₂` preserves `inv₂`, and the initial states satisfy
them. -/
theorem map_run_simulateQ_eq_of_query_map_factor_inv [MonadAttach m] [WeaklyLawfulMonadAttach m]
    (impl₁ : QueryImpl spec (StateT σ₁ m)) (impl₂ : QueryImpl spec (StateT σ₂ m))
    (inv₁ : σ₁ → Prop) (inv₂ : σ₂ → Prop) (proj₁ : σ₁ → σ₂) (proj₂ : σ₂ → σ₂)
    (hinv₁ : ∀ t s, inv₁ s → ∀ z ∈ support ((impl₁ t).run s), inv₁ z.2)
    (hinv₂ : ∀ t s, inv₂ s → ∀ z ∈ support ((impl₂ t).run s), inv₂ z.2)
    (hstep₁ : ∀ t s, inv₁ s →
      Prod.map id proj₁ <$> (impl₁ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₁ s))
    (hstep₂ : ∀ t s, inv₂ s →
      Prod.map id proj₂ <$> (impl₂ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₂ s))
    (oa : OracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hs₁ : inv₁ s₁) (hs₂ : inv₂ s₂)
    (hproj : proj₁ s₁ = proj₂ s₂) :
    Prod.map id proj₁ <$> (simulateQ impl₁ oa).run s₁ =
      Prod.map id proj₂ <$> (simulateQ impl₂ oa).run s₂ := by
  let projected : QueryImpl spec (StateT σ₂ m) :=
    ⟨fun t => StateT.mk fun s => Prod.map id proj₂ <$> (impl₂ t).run s⟩
  rw [map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ projected inv₁ proj₁ hinv₁ hstep₁ oa s₁ hs₁,
    hproj,
    map_run_simulateQ_eq_of_query_map_eq_inv' impl₂ projected inv₂ proj₂ hinv₂ hstep₂ oa s₂ hs₂]

/-- Under the conditions of `OracleComp.map_run_simulateQ_eq_of_query_map_factor`, the run of
every oracle computation under `impl₁` from `s₁` and its run under `impl₂` from `s₂` have the same
output computation. -/
theorem run'_simulateQ_eq_of_query_map_factor
    (impl₁ : QueryImpl spec (StateT σ₁ m)) (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj₁ : σ₁ → σ₂) (proj₂ : σ₂ → σ₂)
    (hstep₁ : ∀ t s,
      Prod.map id proj₁ <$> (impl₁ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₁ s))
    (hstep₂ : ∀ t s,
      Prod.map id proj₂ <$> (impl₂ t).run s = Prod.map id proj₂ <$> (impl₂ t).run (proj₂ s))
    (oa : OracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hproj : proj₁ s₁ = proj₂ s₂) :
    (simulateQ impl₁ oa).run' s₁ = (simulateQ impl₂ oa).run' s₂ := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_eq_of_query_map_factor impl₁ impl₂ proj₁ proj₂ hstep₁ hstep₂ oa hproj)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end OracleComp
