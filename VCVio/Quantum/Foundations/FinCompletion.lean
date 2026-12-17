/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Foundations.Completion
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lossless completion with numbered outcomes

A local operation on a fixed register reports loss at index zero. Each original
index moves up by one and carries exactly its original unnormalized post-state.
This also covers the empty register and instruments with no outcomes.
-/

public section

namespace Quantum.SubInstrument

open scoped ComplexOrder

variable {A : Type} [Fintype A] {n : ℕ}

/-- A basis state for a nonempty register and the zero substate for an empty one. -/
@[expose] noncomputable def resetState (A : Type) [Fintype A] : SubState A := by
  classical
  exact if h : Nonempty A then SubState.basis h.some else
    ⟨0, Matrix.PosSemidef.zero, by simp⟩

/-- Record any missing trace at outcome zero. -/
@[expose] noncomputable def completeFin (op : SubInstrument A A (Fin n)) :
    SubInstrument A A (Fin (n + 1)) :=
  (op.complete (resetState A)).comap (finSuccEquiv n) (finSuccEquiv n).injective

/-- The extra outcome accounts for all discarded mass on every input. -/
theorem completeFin_lossless (op : SubInstrument A A (Fin n)) : op.completeFin.Lossless := by
  classical
  by_cases h : Nonempty A
  · apply DSubInstrument.Lossless.comap _ (finSuccEquiv n).bijective
    exact op.complete_lossless _ (by simp [resetState, h])
  · let : IsEmpty A := not_nonempty_iff.mp h
    intro ρ
    rw [show ρ = 0 from Subsingleton.elim _ _, map_zero, Matrix.trace_zero]

/-- Existing outcomes retain their exact states and probabilities. -/
@[simp]
theorem completeFin_post_succ (op : SubInstrument A A (Fin n)) (ρ : SubState A) (i : Fin n) :
    op.completeFin.post ρ i.succ = op.post ρ i := by
  change (op.complete (resetState A)).post ρ (finSuccEquiv n i.succ) = _
  rw [finSuccEquiv_succ, complete_post_some]

end Quantum.SubInstrument
