/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.StopBeforeQuery

/-!
# Leaf weights of a stopped run

A leaf weight `w` of the original run extends to the stopped run by charging nothing at the
stopped leaves (`QuantumComp.unstoppedWeight`). If `w` vanishes at zero and is additive on the
outcome families of the local and query steps, the stopped run carries at most the weight of the
original run (`QuantumComp.branchWeight_unstoppedWeight_le`): every ordinary leaf of the stopped
run is a leaf of the original run with the same state, and the remaining paths of the original run
only add nonnegative weight. This is the effect form of
`QuantumComp.historyEventMass_acceptUnstopped_le`.
-/

public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (stop : spec.Port → H → Bool) (D : QReg)
  (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

/-- The weight of an ordinary leaf of a stopped run is its original weight; a stopped leaf has no
weight. -/
@[expose]
def unstoppedWeight (wt : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ → ℝ≥0∞) :
    ∀ b : H × (Σ B, Z B ⊕ Unit), Matrix (b.2.1 × D) (b.2.1 × D) ℂ → ℝ≥0∞
  | (h, ⟨B, .inl z⟩) => wt (h, ⟨B, z⟩)
  | (_, ⟨_, .inr _⟩) => fun _ => 0

/-- An ordinary leaf keeps its original weight. -/
@[simp]
theorem unstoppedWeight_inl (wt : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ → ℝ≥0∞)
    (h : H) (B : QReg) (z : Z B) :
    unstoppedWeight D wt (h, ⟨B, .inl z⟩) = wt (h, ⟨B, z⟩) := rfl

/-- A stopped leaf has weight zero. -/
@[simp]
theorem unstoppedWeight_inr (wt : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ → ℝ≥0∞)
    (h : H) (B : QReg) (ρ : Matrix (B × D) (B × D) ℂ) :
    unstoppedWeight D wt (h, ⟨B, .inr ()⟩) ρ = 0 := rfl

/-- **Stopping does not increase a leaf weight.** Let `wt` vanish at zero and be additive on the
outcome families of the local and query steps. Charging `wt` at the ordinary leaves of the
stopped run, and nothing at the stopped leaves, gives at most the weight of the original run. -/
theorem branchWeight_unstoppedWeight_le
    (wt : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ → ℝ≥0∞)
    (zero : ∀ b, wt b 0 = 0)
    (additiveLocal : ∀ b {B : QReg} (o : L.Op B) (g : L.Outcome o → Matrix (b.2.1 × D)
      (b.2.1 × D) ℂ), Summable g → (∀ r, (g r).PosSemidef) → wt b (∑' r, g r) = ∑' r, wt b (g r))
    (additiveQuery : ∀ b (i : spec.Port) (g : spec.Result i → Matrix (b.2.1 × D)
      (b.2.1 × D) ℂ), Summable g → (∀ r, (g r).PosSemidef) → wt b (∑' r, g r) = ∑' r, wt b (g r))
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    (runWithHistory D localHistory queryHistory localStep queryStep
        (x.stopBeforeQuery localHistory queryHistory stop h) h).branchWeight
        (unstoppedWeight D wt) ρ ≤
      (runWithHistory D localHistory queryHistory localStep queryStep x h).branchWeight wt ρ := by
  have zero' : ∀ b, unstoppedWeight D wt b 0 = 0 := by
    rintro ⟨h, B, z | ⟨⟩⟩
    · exact zero _
    · rfl
  have localU : ∀ b {B : QReg} (o : L.Op B) (g : L.Outcome o → Matrix (b.2.1 × D)
      (b.2.1 × D) ℂ), Summable g → (∀ r, (g r).PosSemidef) →
      unstoppedWeight D wt b (∑' r, g r) = ∑' r, unstoppedWeight D wt b (g r) := by
    rintro ⟨h, B, z | ⟨⟩⟩ _ o g hg hpos
    · exact additiveLocal (h, ⟨B, z⟩) o g hg hpos
    · exact tsum_zero.symm
  have queryU : ∀ b (i : spec.Port) (g : spec.Result i → Matrix (b.2.1 × D)
      (b.2.1 × D) ℂ), Summable g → (∀ r, (g r).PosSemidef) →
      unstoppedWeight D wt b (∑' r, g r) = ∑' r, unstoppedWeight D wt b (g r) := by
    rintro ⟨h, B, z | ⟨⟩⟩ i g hg hpos
    · exact additiveQuery (h, ⟨B, z⟩) i g hg hpos
    · exact tsum_zero.symm
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [stopBeforeQuery_pure, runWithHistory_pure_eq, runWithHistory_pure_eq,
      DSubInstrument.branchWeight_ret _ _ zero', DSubInstrument.branchWeight_ret _ _ zero]
    exact le_rfl
  | primBind A o k ih =>
    rw [stopBeforeQuery_primBind, runWithHistory_primBind, runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => localU b o) hρ,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => additiveLocal b o) hρ]
    exact tsum_le_tsum fun b => ih b _ ((localStep o h).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [runWithHistory_stopBeforeQuery_queryBind]
    split
    · rw [DSubInstrument.branchWeight_ret _ _ zero']
      exact zero_le
    · rw [runWithHistory_queryBind,
        DSubInstrument.branchWeight_bind _ _ _ (fun b => queryU b i) hρ,
        DSubInstrument.branchWeight_bind _ _ _ (fun b => additiveQuery b i) hρ]
      exact tsum_le_tsum fun r => ih r _ ((queryStep i E e h).posSemidef_branch_apply r hρ)

end Quantum.QuantumComp
