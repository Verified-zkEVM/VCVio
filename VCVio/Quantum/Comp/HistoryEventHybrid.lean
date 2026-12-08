/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.HistoryHybrid
import VCVio.Quantum.Foundations.Hybrid

/-!
# Weighted history-event hybrids

A terminal predicate selects branch traces of a history run. Its indicator is a contraction
on each reported branch. The hybrid sums weighted disagreement across challenges before
taking the square root at each query rank.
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
  let O (b : H × (Σ B, Z B)) : Matrix (b.2.1 × D) (b.2.1 × D) ℂ :=
    if accept b then 1 else 0
  have hO b : (1 - (O b)ᴴ * O b).PosSemidef := by
    cases hab : accept b <;> simp [O, hab, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  have weight (b : H × (Σ B, Z B)) (M : Matrix (b.2.1 × D) (b.2.1 × D) ℂ) :
      ENNReal.ofReal (MatrixMap.conj (O b) M).trace.re = acceptedTrace (accept b) M := by
    cases hab : accept b <;> simp [O, hab, acceptedTrace, MatrixMap.conj_one, MatrixMap.conj_zero]
  simpa only [historyEventMass, runWithRuntimeHistory_eq, DSubInstrument.branchWeight_eq_tsum,
    weight] using
    rpow_inv_two_trace_historyRun_le I select localHistory queryHistory σ hU hW common x h O hO hρ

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
  let m (n : ℕ) (key : K) := keyWeight key *
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀ key)
      (fun h i r => U key h i r - W key h i r) (x key) h ρ n
  have cutoff (n : ℕ) (past : q ≤ n) (key : K) : m n key = 0 := by
    dsimp only [m]
    rw [rankKrausWeight_eq_zero_of_queryBoundAt _ _ _ _ _ port selects _ _ _ _ (bound key) past,
      mul_zero]
  have compare (key : K) :
      (keyWeight key * mass s₁ key) ^ (2⁻¹ : ℝ) ≤
        (keyWeight key * mass s₀ key) ^ (2⁻¹ : ℝ) +
        ∑' n, m n key ^ (2⁻¹ : ℝ) := by
    simp only [m, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [ENNReal.tsum_mul_left, ← mul_add]
    exact mul_le_mul le_rfl
      (rpow_inv_two_historyEventMass_le I select localHistory queryHistory σ
        (hU key) (hW key) (common key) (accept key) (x key) h hρ) bot_le bot_le
  refine (rpow_inv_two_tsum_le_of_le_add_tsum_of_cutoff _ _ m q cutoff compare).trans
    (add_le_add le_rfl ?_)
  have hsum : (∑' n, ∑' key, m n key) ≤ (q : ℝ≥0∞) * δ := by
    rw [tsum_eq_sum (s := Finset.range q)
      (fun n hn => by simp [cutoff n (by simpa using hn)])]
    exact (Finset.sum_le_sum fun n _ => hrank n).trans_eq (by simp [nsmul_eq_mul])
  calc
    _ ≤ ((q : ℝ≥0∞) * ((q : ℝ≥0∞) * δ)) ^ (2⁻¹ : ℝ) := by gcongr
    _ = (q : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) := by
      rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

end Quantum.QuantumRuntime
