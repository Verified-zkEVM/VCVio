/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Two handlers on one state with a common projection

Let `impl₁` and `impl₂` be handlers in `StateT σ m` on the same state type, for a lawful monad
`m`, and let `proj : σ → σ` forget part of the state. Suppose that the query of `impl₂` followed
by `proj` on the final state is the same computation from `s` and from `proj s`. Suppose also
that the query of `impl₁` from `s`, followed by `proj`, is the query of `impl₂` from `proj s`,
followed by `proj`. Then the runs of an oracle computation under `impl₁` and under `impl₂` are
the same computation once `proj` is applied to their final states. This holds for any two
initial states with the same projection. For handlers in `StateT σ (OracleComp spec')`, both
conditions may be restricted to states satisfying an invariant that both handlers preserve.

The proofs compare both runs with the run of the handler that runs `impl₂` and applies `proj` to
its final state. On every state they apply `OracleComp.map_run_simulateQ_eq_of_query_map_eq`.
Under an invariant they apply `OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'`.

## Main statements

* `OracleComp.map_run_simulateQ_eq_of_query_map_factor_inv`: the runs agree after projection,
  when both conditions hold on the states satisfying an invariant.
* `OracleComp.map_run_simulateQ_eq_of_query_map_factor`: the same in any lawful monad, when both
  conditions hold on every state.
* `OracleComp.run'_simulateQ_eq_of_query_map_factor`: the outputs of the two runs are equal.

The statements adapt map_run_simulateQ_eq_of_idem_proj_inv, map_run_simulateQ_eq_of_idem_proj and
run'_simulateQ_eq_of_idem_proj in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/GameHop/CompDedup.lean`).
-/

public section

universe u v

open OracleSpec

namespace OracleComp

section Invariant

variable {ι ι' : Type} {spec : OracleSpec.{0, u} ι} {spec' : OracleSpec.{0, u} ι'} {σ α : Type u}

/-- **Two handlers with a common projection.** Let `inv` be an invariant that every query of
`impl₁` and of `impl₂` preserves. Suppose that, on states `s` satisfying `inv`, the query of
`impl₂` followed by `proj` on the final state is the same computation from `s` and from `proj s`
(`hstep₂`). Suppose also that, on such states, the query of `impl₁` from `s` followed by `proj`
is the query of `impl₂` from `proj s` followed by `proj` (`hstep₁`). Let `s₁` and `s₂` be states
satisfying `inv` with `proj s₁ = proj s₂`. Then the run of every oracle computation under
`impl₁` from `s₁` and its run under `impl₂` from `s₂` are the same computation once `proj` is
applied to the final states. -/
theorem map_run_simulateQ_eq_of_query_map_factor_inv
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    (inv : σ → Prop) (proj : σ → σ)
    (hinv₁ : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hinv₂ : ∀ t s, inv s → ∀ z ∈ support ((impl₂ t).run s), inv z.2)
    (hstep₁ : ∀ t s, inv s →
      Prod.map id proj <$> (impl₁ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (hstep₂ : ∀ t s, inv s →
      Prod.map id proj <$> (impl₂ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (oa : OracleComp spec α) {s₁ s₂ : σ} (hs₁ : inv s₁) (hs₂ : inv s₂)
    (hproj : proj s₁ = proj s₂) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s₁ =
      Prod.map id proj <$> (simulateQ impl₂ oa).run s₂ := by
  let projected : QueryImpl spec (StateT σ (OracleComp spec')) :=
    ⟨fun t => StateT.mk fun s => Prod.map id proj <$> (impl₂ t).run s⟩
  calc Prod.map id proj <$> (simulateQ impl₁ oa).run s₁
      = (simulateQ projected oa).run (proj s₁) :=
        map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ projected inv proj hinv₁ hstep₁ oa s₁ hs₁
    _ = (simulateQ projected oa).run (proj s₂) := by rw [hproj]
    _ = Prod.map id proj <$> (simulateQ impl₂ oa).run s₂ :=
        (map_run_simulateQ_eq_of_query_map_eq_inv' impl₂ projected inv proj hinv₂ hstep₂ oa s₂
          hs₂).symm

end Invariant

section EveryState

variable {ι : Type*} {spec : OracleSpec ι} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  {σ α : Type u}

/-- **Two handlers with a common projection, on every state.** The handlers take values in any
lawful monad `m`. Suppose that the query of `impl₂` followed by `proj` on the final state is the
same computation from every state `s` and from `proj s` (`hstep₂`). Suppose also that the query
of `impl₁` from `s` followed by `proj` is the query of `impl₂` from `proj s` followed by `proj`
(`hstep₁`). Let `s₁` and `s₂` be states with `proj s₁ = proj s₂`. Then the run of every oracle
computation under `impl₁` from `s₁` and its run under `impl₂` from `s₂` are the same computation
once `proj` is applied to the final states. -/
theorem map_run_simulateQ_eq_of_query_map_factor
    (impl₁ impl₂ : QueryImpl spec (StateT σ m)) (proj : σ → σ)
    (hstep₁ : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (hstep₂ : ∀ t s,
      Prod.map id proj <$> (impl₂ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (oa : OracleComp spec α) {s₁ s₂ : σ} (hproj : proj s₁ = proj s₂) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s₁ =
      Prod.map id proj <$> (simulateQ impl₂ oa).run s₂ := by
  let projected : QueryImpl spec (StateT σ m) :=
    ⟨fun t => StateT.mk fun s => Prod.map id proj <$> (impl₂ t).run s⟩
  calc Prod.map id proj <$> (simulateQ impl₁ oa).run s₁
      = (simulateQ projected oa).run (proj s₁) :=
        map_run_simulateQ_eq_of_query_map_eq impl₁ projected proj hstep₁ oa s₁
    _ = (simulateQ projected oa).run (proj s₂) := by rw [hproj]
    _ = Prod.map id proj <$> (simulateQ impl₂ oa).run s₂ :=
        (map_run_simulateQ_eq_of_query_map_eq impl₂ projected proj hstep₂ oa s₂).symm

/-- Under the conditions of `OracleComp.map_run_simulateQ_eq_of_query_map_factor`, the run of
every oracle computation under `impl₁` from `s₁` and its run under `impl₂` from `s₂` have the same
output computation. -/
theorem run'_simulateQ_eq_of_query_map_factor
    (impl₁ impl₂ : QueryImpl spec (StateT σ m)) (proj : σ → σ)
    (hstep₁ : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (hstep₂ : ∀ t s,
      Prod.map id proj <$> (impl₂ t).run s = Prod.map id proj <$> (impl₂ t).run (proj s))
    (oa : OracleComp spec α) {s₁ s₂ : σ} (hproj : proj s₁ = proj s₂) :
    (simulateQ impl₁ oa).run' s₁ = (simulateQ impl₂ oa).run' s₂ := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_eq_of_query_map_factor impl₁ impl₂ proj hstep₁ hstep₂ oa hproj)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end EveryState

end OracleComp
