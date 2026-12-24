/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Monotone operations and limits of measures

This file supplies two small order-theoretic facts for Mathlib measures. Giry bind is monotone in
a measurable measure-valued continuation, and the lattice supremum of an increasing sequence of
measures is its pointwise supremum on measurable sets.

The second fact is the measure-theoretic basis for interpreting progressively deeper observations
of a potentially nonterminating computation: returned mass grows with fuel, and its limit remains
a measure rather than merely a pointwise set function.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Giry bind is monotone in an almost-everywhere measurable continuation. -/
theorem bind_mono_right {μ : Measure α} {f g : α → Measure β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, f x ≤ g x) :
    μ.bind f ≤ μ.bind g := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.bind_apply hs hf, Measure.bind_apply hs hg]
  exact lintegral_mono_ae <| hfg.mono fun _ hx => hx s

/-- Giry bind preserves pointwise order of almost-everywhere measurable continuations.
The pointwise hypothesis lets generalized congruence descend into the continuations. -/
@[gcongr]
theorem bind_mono_right_of_forall {μ : Measure α} {f g : α → Measure β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hfg : ∀ x, f x ≤ g x) :
    μ.bind f ≤ μ.bind g :=
  bind_mono_right hf hg (Filter.Eventually.of_forall hfg)

/-- The lattice supremum of an increasing sequence of measures is pointwise on measurable sets. -/
theorem iSup_apply_of_monotone (μ : ℕ → Measure α) (hμ : Monotone μ)
    (s : Set α) (hs : MeasurableSet s) :
    (⨆ n, μ n) s = ⨆ n, μ n s := by
  -- The pointwise supremum is itself a measure, so it bounds the lattice supremum.
  let m : Measure α := Measure.ofMeasurable (fun t _ => ⨆ n, μ n t) (by simp) fun t ht hd => by
    simp_rw [measure_iUnion hd ht, tsum_eq_iSup_sum,
      ENNReal.finsetSum_iSup_of_monotone fun i _ _ h => hμ h (t i)]
    exact iSup_comm
  have hm (t : Set α) (ht : MeasurableSet t) : m t = ⨆ n, μ n t := Measure.ofMeasurable_apply t ht
  refine le_antisymm ?_ (iSup_le fun n => le_iSup μ n s)
  rw [← hm s hs]
  refine (iSup_le fun n => Measure.le_iff.2 fun t ht => ?_ : ⨆ n, μ n ≤ m) s
  rw [hm t ht]
  exact le_iSup (fun k => μ k t) n

end MeasureTheory.Measure
