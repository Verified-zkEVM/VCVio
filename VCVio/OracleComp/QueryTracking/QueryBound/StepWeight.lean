/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# A cost that grows by a fixed weight per counted query

Let a handler change a cost `f` on its state by at most `w` at each query satisfying `p`, and not
at all at other queries. If a computation makes at most `n` queries satisfying `p`, then `f` grows
by at most `w * n` over a run (`OracleComp.IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ`).
With `w = 1` this is `OracleComp.IsQueryBoundP.cost_le_of_mem_support_run_simulateQ`, proved in
`QueryBound/Simulation.lean`. The bound holds on every possible run and involves no distribution.

The step bounds need only hold from states satisfying an invariant `I` that every step from an
`I`-state preserves, when the run starts in `I`
(`OracleComp.IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv`).

## Main statements

* `OracleComp.IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ`: a cost that grows by at
  most `w` per counted query grows by at most `w * n` over a run with at most `n` counted queries.
* `OracleComp.IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv`: the same bound when
  the step bounds hold only from states satisfying a preserved invariant.
-/

public section

open OracleSpec

universe u

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- Let `impl : QueryImpl spec (StateT σ (OracleComp spec'))`, `I : σ → Prop`, `p : ι → Prop`,
`f : σ → ℕ` and `w : ℕ` satisfy, for every query `t`, every state `s` with `I s` and every
outcome `(_, s')` of `(impl t).run s`:

* `I s'`;
* `f s' ≤ f s + w` if `p t`;
* `f s' ≤ f s` if `¬ p t`.

If `oa` makes at most `n` queries satisfying `p` and `I s`, then `f s' ≤ f s + w * n` for every
outcome `(_, s')` of `(simulateQ impl oa).run s`. -/
theorem IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (I : σ → Prop) (f : σ → ℕ) (w : ℕ)
    (preserves : ∀ t s, I s → ∀ z ∈ support ((impl t).run s), I z.2)
    (hstep_p : ∀ t, p t → ∀ s, I s → ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + w)
    (hstep_np : ∀ t, ¬ p t → ∀ s, I s → ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) (hs : I s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + w * n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have tail := ih y.1 (h.2 y.1) y.2 (preserves t s hs y hy) z hz
    by_cases hpt : p t
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (h.1.resolve_left (not_not_intro hpt)).ne'
      have first := hstep_p t hpt s hs y hy
      simp only [hpt, ↓reduceIte, Nat.add_sub_cancel] at tail
      rw [Nat.mul_succ]
      omega
    · have first := hstep_np t hpt s hs y hy
      simp only [hpt, ↓reduceIte] at tail
      omega

/-- Let `impl : QueryImpl spec (StateT σ (OracleComp spec'))`, `p : ι → Prop`, `f : σ → ℕ` and
`w : ℕ` satisfy, for every query `t`, every state `s` and every outcome `(_, s')` of
`(impl t).run s`:

* `f s' ≤ f s + w` if `p t`;
* `f s' ≤ f s` if `¬ p t`.

If `oa` makes at most `n` queries satisfying `p`, then `f s' ≤ f s + w * n` for every outcome
`(_, s')` of `(simulateQ impl oa).run s`. -/
theorem IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (f : σ → ℕ) (w : ℕ)
    (hstep_p : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + w)
    (hstep_np : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + w * n :=
  h.cost_le_mul_of_mem_support_run_simulateQ_of_inv (fun _ => True) f w
    (fun _ _ _ _ _ => trivial) (fun t ht s _ => hstep_p t ht s)
    (fun t ht s _ => hstep_np t ht s) s trivial

end OracleComp
