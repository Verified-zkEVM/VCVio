/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.HistoryEffectHybrid

/-!
# Weighted history-event hybrids

A terminal predicate selects branch traces of a history run. Its indicator is a contraction
on each reported branch, so the event mass is the effect mass `QuantumComp.historyEffectMass`
of the identity on accepted leaves and zero elsewhere, and the event hybrids specialise the
effect hybrids. The hybrid sums weighted disagreement across challenges before taking the
square root at each query rank.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (D : QReg)
  (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

private def acceptedTrace {T : Type*} [Fintype T] (accept : Bool)
    (ρ : Matrix T T ℂ) : ℝ≥0∞ :=
  if accept then ENNReal.ofReal ρ.trace.re else 0

private theorem acceptedTrace_zero {T : Type*} [Fintype T] (accept : Bool) :
    acceptedTrace accept (0 : Matrix T T ℂ) = 0 := by
  cases accept <;> simp [acceptedTrace]

private theorem acceptedTrace_tsum {T ι : Type*} [Fintype T] (accept : Bool)
    (g : ι → Matrix T T ℂ) (hg : Summable g) (hpos : ∀ r, (g r).PosSemidef) :
    acceptedTrace accept (∑' r, g r) = ∑' r, acceptedTrace accept (g r) := by
  cases accept
  · simp [acceptedTrace]
  · exact Matrix.ofReal_trace_re_tsum hg hpos

/-- The terminal mass on leaves accepted by a classical predicate on the history and output. -/
noncomputable def historyEventMass (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) : ℝ≥0∞ :=
  (runWithHistory D localHistory queryHistory localStep queryStep x h).branchWeight
    (fun b => acceptedTrace (accept b)) ρ

/-- An accepted leaf contributes its trace, and every other leaf contributes zero. -/
theorem historyEventMass_eq_branchWeight (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ =
      (runWithHistory D localHistory queryHistory localStep queryStep x h).branchWeight
        (fun b ρ' => if accept b then ENNReal.ofReal ρ'.trace.re else 0) ρ := by
  rw [historyEventMass]
  congr 1

open Classical in
/-- For a measurable terminal event, the trace sum agrees with its outcome measure. -/
theorem historyEventMass_eq_outcomeMeasure [MeasurableSpace (H × (Σ B, Z B))]
    (event : Set (H × (Σ B, Z B))) (measurable : MeasurableSet event)
    (x : QuantumComp L spec Z A) (h : H) (ρ : SubState (A × D)) :
    historyEventMass localHistory queryHistory D localStep queryStep
        (fun b => decide (b ∈ event)) x h ρ.matrix =
      (runWithHistory D localHistory queryHistory localStep queryStep x h).outcomeMeasure ρ
        event := by
  rw [DSubInstrument.outcomeMeasure_apply _ _ measurable]
  rw [historyEventMass, DSubInstrument.branchWeight_eq_tsum]
  refine tsum_congr fun b => ?_
  by_cases hmem : b ∈ event <;> simp [acceptedTrace, Set.indicator, hmem]

/-- A larger terminal event bounds the mass of a smaller one on the same run. -/
theorem historyEventMass_mono {accept accept' : H × (Σ B, Z B) → Bool}
    (le_accept : ∀ b, accept b = true → accept' b = true)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ ≤
      historyEventMass localHistory queryHistory D localStep queryStep accept' x h ρ := by
  rw [historyEventMass, historyEventMass, DSubInstrument.branchWeight_eq_tsum,
    DSubInstrument.branchWeight_eq_tsum]
  refine tsum_le_tsum fun b => ?_
  change acceptedTrace (accept b) _ ≤ acceptedTrace (accept' b) _
  cases h : accept b with
  | false => simp [acceptedTrace]
  | true => rw [le_accept b h]

/-- A classical terminal event is the effect that is the identity on accepted leaves and
zero elsewhere. -/
theorem historyEventMass_eq_historyEffectMass (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ =
      historyEffectMass localHistory queryHistory D localStep queryStep
        (fun b => if accept b then (1 : Matrix (b.2.1 × D) (b.2.1 × D) ℂ) else 0) x h ρ := by
  rw [historyEventMass_eq_branchWeight, historyEffectMass_eq_tsum,
    DSubInstrument.branchWeight_eq_tsum]
  refine tsum_congr fun b => ?_
  cases accept b <;> simp [MatrixMap.conj_one, MatrixMap.conj_zero]

/-- The indicator of a classical terminal event is a contraction on every leaf. -/
theorem one_sub_conjTranspose_mul_indicator_posSemidef (accept : H × (Σ B, Z B) → Bool)
    (b : H × (Σ B, Z B)) :
    (1 - (if accept b then (1 : Matrix (b.2.1 × D) (b.2.1 × D) ℂ) else 0)ᴴ *
      (if accept b then 1 else 0)).PosSemidef := by
  cases accept b <;> simp [Matrix.PosSemidef.zero, Matrix.PosSemidef.one]

end Quantum.QuantumComp

namespace Quantum.QuantumRuntime

open QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)

/-- Compare the root weights of a common terminal event under two history runtimes. -/
theorem rpow_inv_two_historyEventMass_le
    {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
    (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (accept : H × (Σ B, Z B) → Bool) (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass
        (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :=
      historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) accept x h ρ
    (mass s₁) ^ (2⁻¹ : ℝ) ≤ (mass s₀) ^ (2⁻¹ : ℝ) +
      ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  intro mass
  simp only [mass, historyEventMass_eq_historyEffectMass]
  exact rpow_inv_two_historyEffectMass_le I select localHistory queryHistory σ hU hW common _
    (one_sub_conjTranspose_mul_indicator_posSemidef D accept) x h hρ

/-- If the weighted disagreement summed over the first `q` selected ranks is bounded by
`Δ`, the root of the modified weighted event mass is at most the reference root plus
`√(qΔ)`. The program, event and both runtimes may depend on the challenge. -/
theorem rpow_inv_two_meanHistoryEventMass_le_of_sum_le {K : Type*}
    (keyWeight : K → ℝ≥0∞)
    {s₀ s₁ : K → ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : K → ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ key h i r, (s₀ key h i).branch r = MatrixMap.conj (U key h i r))
    (hW : ∀ key h i r, (s₁ key h i).branch r = MatrixMap.conj (W key h i r))
    (common : ∀ key h i r, select i = false → U key h i r = W key h i r)
    (accept : K → H × (Σ B, Z B) → Bool) (x : K → QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (port : spec.Port) (selects : ∀ i, select i = true ↔ i = port)
    (q : ℕ) (bound : ∀ key, (x key).IsQueryBoundAt port q) (Δ : ℝ≥0∞)
    (hsum : ∑ n ∈ Finset.range q, (∑' key, keyWeight key *
      rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀ key)
        (fun h i r => U key h i r - W key h i r) (x key) h ρ n) ≤ Δ) :
    let mass
        (s : K → ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
        (key : K) :=
      historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s key h)).queryStep i E e)
        (accept key) (x key) h ρ
    (∑' key, keyWeight key * mass s₁ key) ^ (2⁻¹ : ℝ) ≤
      (∑' key, keyWeight key * mass s₀ key) ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * Δ) ^ (2⁻¹ : ℝ) := by
  intro mass
  simp only [mass, historyEventMass_eq_historyEffectMass]
  exact rpow_inv_two_meanHistoryEffectMass_le_of_sum_le I select localHistory queryHistory σ
    keyWeight hU hW common _
    (fun key => one_sub_conjTranspose_mul_indicator_posSemidef D (accept key))
    x h hρ port selects q bound Δ hsum

/-- If the weighted disagreement at each selected rank is bounded by `δ`, the root
of the modified weighted event mass is at most the reference root plus `q√δ`. The
program, event and both runtimes may depend on the challenge. -/
theorem rpow_inv_two_meanHistoryEventMass_le {K : Type*}
    (keyWeight : K → ℝ≥0∞)
    {s₀ s₁ : K → ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : K → ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ key h i r, (s₀ key h i).branch r = MatrixMap.conj (U key h i r))
    (hW : ∀ key h i r, (s₁ key h i).branch r = MatrixMap.conj (W key h i r))
    (common : ∀ key h i r, select i = false → U key h i r = W key h i r)
    (accept : K → H × (Σ B, Z B) → Bool) (x : K → QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (port : spec.Port) (selects : ∀ i, select i = true ↔ i = port)
    (q : ℕ) (bound : ∀ key, (x key).IsQueryBoundAt port q) (δ : ℝ≥0∞)
    (hrank : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀ key)
        (fun h i r => U key h i r - W key h i r) (x key) h ρ n) ≤ δ) :
    let mass
        (s : K → ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
        (key : K) :=
      historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s key h)).queryStep i E e)
        (accept key) (x key) h ρ
    (∑' key, keyWeight key * mass s₁ key) ^ (2⁻¹ : ℝ) ≤
      (∑' key, keyWeight key * mass s₀ key) ^ (2⁻¹ : ℝ) +
      (q : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) := by
  intro mass
  simp only [mass, historyEventMass_eq_historyEffectMass]
  exact rpow_inv_two_meanHistoryEffectMass_le I select localHistory queryHistory σ
    keyWeight hU hW common _
    (fun key => one_sub_conjTranspose_mul_indicator_posSemidef D (accept key))
    x h hρ port selects q bound δ hrank

end Quantum.QuantumRuntime
