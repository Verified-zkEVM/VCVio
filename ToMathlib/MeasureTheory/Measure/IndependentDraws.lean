/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rotating three independent measure-valued draws

Joint measurability of a continuation lets independent s-finite draws commute under
Giry bind: Mathlib's `MeasureTheory.Measure.bind_comm` exchanges two draws, and
`MeasureTheory.Measure.bind_bind_bind_rotate` moves the third of three to the front. No
normalization of the measures is required, so the laws also apply to subprobability measures and
continuations with missing mass.
-/

public section

open MeasureTheory Function

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Move the third independent draw before the first two, preserving continuation order. -/
theorem bind_bind_bind_rotate (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : α → β → γ → Measure δ}
    (hf : Measurable fun p : α × β × γ => f p.1 p.2.1 p.2.2) :
    μ.bind (fun a => ν.bind (fun b => ρ.bind (f a b))) =
      ρ.bind (fun c => μ.bind (fun a => ν.bind (fun b => f a b c))) := by
  calc
    _ = μ.bind (fun a => ρ.bind (fun c => ν.bind (fun b => f a b c))) := by
      apply bind_congr_right
      exact Filter.Eventually.of_forall fun a =>
        bind_comm (hf.comp (measurable_const.prodMk measurable_id))
    _ = _ :=
      bind_comm (Measurable.measurable_bind_left
        (hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))))

end MeasureTheory.Measure
