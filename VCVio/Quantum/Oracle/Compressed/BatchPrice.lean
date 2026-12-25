/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TaggedBatch

/-!
# Local prices for history-dependent coherent batches

A price bounds squared disagreement per lane on every positive source input.
The history is a parameter. A runtime proof can use the same price
each time it establishes the encoding at an arrival.
-/

public section

namespace Quantum.AllowedTable.Parallel
open Matrix
open scoped ComplexOrder
noncomputable section

universe z

variable {P X W C Y G : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [AddCommGroup W]
  [Fintype G] [DecidableEq G] [Nonempty G] {H : Type z}
  (A : C → Finset Y) (width : P → ℕ)

variable (read : H → ∀ i, (C → Y) → X → Fin (width i) → W)
  (actual : H → ∀ i, G → (C → Y) → X → Fin (width i) → W)

/-- For every history, port and positive semidefinite input, the error trace with a uniform hidden
register is at most the input trace times the batch width times `rate`. -/
@[expose] def BatchPrice (rate : ℝ) : Prop :=
  ∀ h i (ρ : Matrix ((X × (Fin (width i) → W)) × (C → Y))
      ((X × (Fin (width i) → W)) × (C → Y)) ℂ), ρ.PosSemidef →
    (MatrixMap.conj (blockDiagonal (difference A (read h i) (actual h i)) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ρ.trace.re * (width i * rate)

variable {U T : Type} (route : H → ∀ i, X → Fin (width i) → C ⊕ Y)

omit [Nonempty G] in
/-- With forbidden fractions and colliding tags, charge the maximum number of matching users per
lane. A common hidden state can correlate all the hit tests. -/
theorem batchPrice_of_multiplicity_forbidden [Finite U] (ha : ∀ c, (A c).Nonempty)
    (locality : ∀ h i, LocalRead (footprint (route h i)) (read h i))
    (owners : H → ∀ i, X → Fin (width i) → Finset U)
    (hit : H → ∀ i, U → G → X → Fin (width i) → Bool)
    (ok : ∀ h i g x j, (∀ u ∈ owners h i x j, hit h i u g x j = false) →
      ∀ f, actual h i g f x j = read h i f x j)
    {n : ℕ} (hn : ∀ h i x j, (owners h i x j).card ≤ n)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ h i x j u, u ∈ owners h i x j →
      ((Finset.univ.filter fun g => hit h i u g x j = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ h i x j, laneForbidden A (route h i) x j ≤ p) :
    BatchPrice A width read actual (4 * n * δ + 4 * p) := by
  intro h i ρ hp
  exact owners_trace_le_of_multiplicity_forbidden A (route h i) ha (read h i) (locality h i)
    (actual h i) (owners h i) (hit h i) (ok h i) (hn h i) hδ (rate h i) (loss h i) hp

omit [Nonempty G] in
/-- With colliding tags, charge the maximum number of matching users per
lane. A common hidden state can correlate all the hit tests. -/
theorem batchPrice_of_multiplicity [Finite U] (ha : ∀ c, (A c).Nonempty)
    (locality : ∀ h i, LocalRead (footprint (route h i)) (read h i))
    (owners : H → ∀ i, X → Fin (width i) → Finset U)
    (hit : H → ∀ i, U → G → X → Fin (width i) → Bool)
    (ok : ∀ h i g x j, (∀ u ∈ owners h i x j, hit h i u g x j = false) →
      ∀ f, actual h i g f x j = read h i f x j)
    {n : ℕ} (hn : ∀ h i x j, (owners h i x j).card ≤ n)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ h i x j u, u ∈ owners h i x j →
      ((Finset.univ.filter fun g => hit h i u g x j = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ h i x j, laneLoss A (route h i) x j ≤ p) :
    BatchPrice A width read actual (4 * n * δ + 8 * p) := by
  intro h i ρ hp
  exact owners_trace_le_of_multiplicity A (route h i) ha (read h i) (locality h i)
    (actual h i) (owners h i) (hit h i) (ok h i) (hn h i) hδ (rate h i) (loss h i) hp

variable [Fintype U] [DecidableEq U]
  (answers : H → ∀ i, (U → G) → (C → Y) → X → Fin (width i) → W)
  (tag : U → T) (addr : H → ∀ i, X → Fin (width i) → T)
  (hit : H → ∀ i, U → G → X → Fin (width i) → Bool)

/-- Combine hidden hits and forbidden table answers without charging both on hits. -/
theorem batchPrice_of_tags_joint (ha : ∀ c, (A c).Nonempty)
    (locality : ∀ h i, LocalRead (footprint (route h i)) (read h i))
    (ht : Function.Injective tag)
    (ok : ∀ h i g x j, (∀ u, tag u = addr h i x j → hit h i u (g u) x j = false) →
      ∀ f, answers h i g f x j = read h i f x j)
    {δ p : ℝ} (hδ : 0 ≤ δ) (cap : δ ≤ 1) (rate : ∀ h i x j u, tag u = addr h i x j →
      ((Finset.univ.filter fun g => hit h i u g x j = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ h i x j, laneForbidden A (route h i) x j ≤ p) :
    BatchPrice A width read answers (4 * (δ + (1 - δ) * p)) := by
  intro h i ρ hp
  exact tagged_trace_le_joint A (route h i) ha (read h i) (locality h i) (answers h i)
    ht (addr h i) (hit h i) (ok h i) hδ cap (rate h i) (loss h i) hp

/-- Distinct tags with a uniform bound on the forbidden fraction per lane. -/
theorem batchPrice_of_tags_forbidden (ha : ∀ c, (A c).Nonempty)
    (locality : ∀ h i, LocalRead (footprint (route h i)) (read h i))
    (ht : Function.Injective tag)
    (ok : ∀ h i g x j, (∀ u, tag u = addr h i x j → hit h i u (g u) x j = false) →
      ∀ f, answers h i g f x j = read h i f x j)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ h i x j u, tag u = addr h i x j →
      ((Finset.univ.filter fun g => hit h i u g x j = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ h i x j, laneForbidden A (route h i) x j ≤ p) :
    BatchPrice A width read answers (4 * δ + 4 * p) := by
  intro h i ρ hp
  exact tagged_trace_le_forbidden A (route h i) ha (read h i) (locality h i) (answers h i)
    ht (addr h i) (hit h i) (ok h i) hδ (rate h i) (loss h i) hp

/-- A history-dependent batch has the single-user rate when tags are distinct. -/
theorem batchPrice_of_tags (ha : ∀ c, (A c).Nonempty)
    (locality : ∀ h i, LocalRead (footprint (route h i)) (read h i))
    (ht : Function.Injective tag)
    (ok : ∀ h i g x j, (∀ u, tag u = addr h i x j → hit h i u (g u) x j = false) →
      ∀ f, answers h i g f x j = read h i f x j)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ h i x j u, tag u = addr h i x j →
      ((Finset.univ.filter fun g => hit h i u g x j = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ h i x j, laneLoss A (route h i) x j ≤ p) :
    BatchPrice A width read answers (4 * δ + 8 * p) := by
  intro h i ρ hp
  exact tagged_trace_le A (route h i) ha (read h i) (locality h i) (answers h i)
    ht (addr h i) (hit h i) (ok h i) hδ (rate h i) (loss h i) hp

end
end Quantum.AllowedTable.Parallel
