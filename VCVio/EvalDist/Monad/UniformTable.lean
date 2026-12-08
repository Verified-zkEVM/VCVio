/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.Monad.Measure
public import ToMathlib.MeasureTheory.Measure.UniformTable

/-!
# Uniform table laws for measure-valued computations

This file proves laws for a computation `table : m (D → R)` whose measure is uniform on all
functions `D → R`, with `D` and `R` finite. The main law says that overwriting one cell of the
table with an independent uniform value `value : m R` does not change the measure of anything
computed from the table. The laws hold in any monad `m` with `EvalDistSemantics m` and
`LawfulEvalDistSemantics m`. The hypotheses are equations `𝒟[value] = uniformOn Set.univ` and
`𝒟[table] = uniformOn Set.univ`: any computations with these measures qualify, whatever sampler
produces them. The continuation may return a result in any measurable space and may lose mass.

## Main statements

* `evalDist_bind_bind_update`: drawing a uniform value and writing it into cell `t` of a uniform
  table leaves the measure of every continuation unchanged.
* `evalDist_bind_cell_extract`: reading cell `t` of a uniform table is the same in measure as
  drawing a uniform value, writing it into cell `t`, and reading it back.
* `evalDist_bind_uniform_equiv`: composing a finite uniform draw with a permutation before the
  continuation does not change the measure.
* `evalDist_map_table_comp_injective`: restricting a uniform table along an injection gives a
  uniform table.
-/

public section

open MeasureTheory ProbabilityTheory

variable {m : Type → Type*} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m]
  {D R α : Type} [Finite D] [DecidableEq D] [Finite R] [Nonempty R]
  [MeasurableSpace R] [MeasurableSingletonClass R] [MeasurableSpace α]

/-- Drawing `u` from a uniform `value`, then a uniform `table`, and continuing with
`Function.update g t u` gives the same measure as continuing with the table itself. The
continuation `f` may lose mass. -/
theorem evalDist_bind_bind_update (value : m R) (table : m (D → R))
    (hvalue : 𝒟[value] = uniformOn Set.univ) (htable : 𝒟[table] = uniformOn Set.univ)
    (t : D) (f : (D → R) → m α) :
    𝒟[value >>= fun u => table >>= fun g => f (Function.update g t u)] = 𝒟[table >>= f] := by
  have hupdate : 𝒟[value >>= fun u => (fun g => Function.update g t u) <$> table] =
      𝒟[table] := by
    simp_rw [evalDist_bind_of_discrete, evalDist_map_of_discrete, hvalue, htable]
    exact uniformOn_univ_bind_map_update t
  have hbind : (value >>= fun u => table >>= fun g => f (Function.update g t u)) =
      (value >>= fun u => (fun g => Function.update g t u) <$> table) >>= f := by
    simp only [bind_assoc, bind_map_left]
  rw [hbind, evalDist_bind_of_discrete _ f, hupdate, ← evalDist_bind_of_discrete]

/-- Independent uniform cell resampling preserves a pure observation of the table. -/
theorem evalDist_bind_bind_update_map (value : m R) (table : m (D → R))
    (hvalue : 𝒟[value] = uniformOn Set.univ) (htable : 𝒟[table] = uniformOn Set.univ)
    (t : D) (f : (D → R) → α) :
    𝒟[value >>= fun u => table >>= fun g => pure (f (Function.update g t u))] =
      𝒟[table >>= fun g => pure (f g)] :=
  evalDist_bind_bind_update value table hvalue htable t (fun g => pure (f g))

/-- Running `f g (g t)` on a uniform table `g` has the same measure as drawing a uniform `u` and
the table, writing `u` into cell `t`, and passing `u` as the cell value. This lets a proof treat
the cell as a separate uniform draw. -/
theorem evalDist_bind_cell_extract (value : m R) (table : m (D → R))
    (hvalue : 𝒟[value] = uniformOn Set.univ) (htable : 𝒟[table] = uniformOn Set.univ)
    (t : D) (f : (D → R) → R → m α) :
    𝒟[table >>= fun g => f g (g t)] =
      𝒟[value >>= fun u => table >>= fun g => f (Function.update g t u) u] := by
  simpa only [Function.update_self] using
    (evalDist_bind_bind_update value table hvalue htable t (fun g => f g (g t))).symm

/-- Reindexing a finite uniform draw by a permutation preserves its denotation. -/
theorem evalDist_map_equiv_of_uniform [Finite α] [MeasurableSingletonClass α]
    (draw : m α) (hdraw : 𝒟[draw] = uniformOn Set.univ) (e : α ≃ α) :
    𝒟[e <$> draw] = 𝒟[draw] := by
  rw [evalDist_map_of_discrete, hdraw, uniformOn_univ_map_equiv]

/-- If `𝒟[draw]` is uniform on a finite type, applying a permutation `e` to the drawn value
before the continuation `f` does not change the measure. `evalDist_bind_bijective_of_uniform` in
`VCVio/EvalDist/Monad/Measure.lean` states the same law for a bijective function. -/
theorem evalDist_bind_uniform_equiv [Finite α] [MeasurableSingletonClass α]
    {β : Type} [MeasurableSpace β] (draw : m α)
    (hdraw : 𝒟[draw] = uniformOn Set.univ) (e : α ≃ α) (f : α → m β) :
    𝒟[draw >>= f] = 𝒟[draw >>= fun x => f (e x)] := by
  calc
    _ = 𝒟[(e <$> draw) >>= f] := by
      rw [evalDist_bind_of_discrete _ f, evalDist_bind_of_discrete _ f,
        evalDist_map_equiv_of_uniform draw hdraw e]
    _ = _ := by rw [bind_map_left]

/-- Independently resample two distinct table cells before observing the table. -/
theorem evalDist_bind_bind_bind_update_two_map (value : m R) (table : m (D → R))
    (hvalue : 𝒟[value] = uniformOn Set.univ) (htable : 𝒟[table] = uniformOn Set.univ)
    {t₁ t₂ : D} (hne : t₁ ≠ t₂) (f : (D → R) → α) :
    𝒟[value >>= fun u₁ => value >>= fun u₂ => table >>= fun g =>
      pure (f (Function.update (Function.update g t₁ u₁) t₂ u₂))] =
        𝒟[table >>= fun g => pure (f g)] := by
  simp_rw [Function.update_comm hne]
  trans 𝒟[value >>= fun u₁ => table >>= fun g => pure (f (Function.update g t₁ u₁))]
  · rw [evalDist_bind_of_discrete value, evalDist_bind_of_discrete value]
    exact Measure.bind_congr_right (Filter.Eventually.of_forall fun u₁ =>
      evalDist_bind_bind_update_map value table hvalue htable t₂
        (fun g => f (Function.update g t₁ u₁)))
  · exact evalDist_bind_bind_update_map value table hvalue htable t₁ f

/-- If `large` is uniform on `B → R` and `small` is uniform on `A → R`, then restricting the
table of `large` along an injection `e : A → B` gives the measure of `small`. -/
theorem evalDist_map_table_comp_injective {A B : Type} [Finite A] [Finite B]
    (small : m (A → R)) (large : m (B → R))
    (hsmall : 𝒟[small] = uniformOn Set.univ) (hlarge : 𝒟[large] = uniformOn Set.univ)
    {e : A → B} (he : Function.Injective e) :
    𝒟[(fun g => g ∘ e) <$> large] = 𝒟[small] := by
  rw [evalDist_map_of_discrete, hsmall, hlarge]
  exact uniformOn_univ_map_comp_injective he
