/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryHybrid
import VCVio.Quantum.Foundations.Hybrid

/-!
# Weighted history-effect hybrids

A terminal measurement operator `O b` is a contraction attached to each classical leaf `b` of
a history run, with effect `(O b)ᴴ * O b`. The leaf contributes
`tr(O ρ_b Oᴴ) = tr(OᴴO ρ_b)`, where `ρ_b` is its output state. A classical acceptance predicate,
as in `QuantumComp.historyEventMass`, is the case where each `O b` is the identity or zero.

The hybrid bound compares the weighted effect mass of two history runtimes that differ only
at one selected port. Disagreement is summed across challenges before taking the square root
at each query rank, as in `QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le_of_sum_le`.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z y

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (D : QReg)
  (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

/-! ## Effect mass -/

/-- The terminal mass of a history run under leaf-dependent measurement operators `O b`,
whose effects are `(O b)ᴴ * O b`: each classical leaf `b` with output state `ρ_b` contributes
`tr(O ρ_b Oᴴ) = tr(OᴴO ρ_b)`. -/
noncomputable def historyEffectMass {Y : H × (Σ B, Z B) → Type y} [∀ b, Fintype (Y b)]
    (O : ∀ b : H × (Σ B, Z B), Matrix (Y b) (b.2.1 × D) ℂ)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) : ℝ≥0∞ :=
  (runWithHistory D localHistory queryHistory localStep queryStep x h).branchWeight
    (fun b ρ' => ENNReal.ofReal (MatrixMap.conj (O b) ρ').trace.re) ρ

/-- The effect mass is the sum over leaves of the traces `tr(O ρ_b Oᴴ)`. -/
theorem historyEffectMass_eq_tsum {Y : H × (Σ B, Z B) → Type y} [∀ b, Fintype (Y b)]
    (O : ∀ b : H × (Σ B, Z B), Matrix (Y b) (b.2.1 × D) ℂ)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEffectMass localHistory queryHistory D localStep queryStep O x h ρ =
      ∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
        ((runWithHistory D localHistory queryHistory localStep queryStep x h).branch b
          ρ)).trace.re := by
  rw [historyEffectMass, DSubInstrument.branchWeight_eq_tsum]

end Quantum.QuantumComp

namespace Quantum.QuantumRuntime

open QuantumComp

universe u v u₁ v₁ w z y

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)

/-! ## Effect hybrids -/

/-- The effect mass of a runtime family is the leaf sum of the traces `tr(O ρ_b Oᴴ)` over the
corresponding history run. -/
theorem historyEffectMass_runtime_eq_tsum
    {Y : H × (Σ B, Z B) → Type y} [∀ b, Fintype (Y b)]
    (O : ∀ b : H × (Σ B, Z B), Matrix (Y b) (b.2.1 × D) ℂ)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEffectMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) O x h ρ =
      ∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
        ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ)).trace.re := by
  rw [historyEffectMass_eq_tsum, runWithRuntimeHistory_eq]

/-- Compare the root effect masses of common terminal measurement operators under two history
runtimes. Each `O b` must be a contraction, so its effect `OᴴO` is at most the identity. The
excess is the sum of the roots of the reference Kraus weights at selected arrivals. -/
theorem rpow_inv_two_historyEffectMass_le
    {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
    (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    {Y : H × (Σ B, Z B) → Type y} [∀ b, Fintype (Y b)]
    (O : ∀ b : H × (Σ B, Z B), Matrix (Y b) (b.2.1 × D) ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass
        (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :=
      historyEffectMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) O x h ρ
    (mass s₁) ^ (2⁻¹ : ℝ) ≤ (mass s₀) ^ (2⁻¹ : ℝ) +
      ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  intro mass
  simp only [mass, historyEffectMass_runtime_eq_tsum]
  exact rpow_inv_two_trace_historyRun_le I select localHistory queryHistory σ hU hW common x h O
    contract hρ

/-- If the weighted disagreement summed over the first `q` selected ranks is bounded by
`Δ`, the root of the modified weighted effect mass is at most the reference root plus
`√(qΔ)`. The program, the contractive terminal measurement operators and both runtimes may
depend on the challenge. -/
theorem rpow_inv_two_meanHistoryEffectMass_le_of_sum_le {K : Type*}
    (keyWeight : K → ℝ≥0∞)
    {s₀ s₁ : K → ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : K → ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ key h i r, (s₀ key h i).branch r = MatrixMap.conj (U key h i r))
    (hW : ∀ key h i r, (s₁ key h i).branch r = MatrixMap.conj (W key h i r))
    (common : ∀ key h i r, select i = false → U key h i r = W key h i r)
    {Y : K → H × (Σ B, Z B) → Type y} [∀ key b, Fintype (Y key b)]
    (O : ∀ key (b : H × (Σ B, Z B)), Matrix (Y key b) (b.2.1 × D) ℂ)
    (contract : ∀ key b, (1 - (O key b)ᴴ * O key b).PosSemidef)
    (x : K → QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (port : spec.Port) (selects : ∀ i, select i = true ↔ i = port)
    (q : ℕ) (bound : ∀ key, (x key).IsQueryBoundAt port q) (Δ : ℝ≥0∞)
    (hsum : ∑ n ∈ Finset.range q, (∑' key, keyWeight key *
      rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀ key)
        (fun h i r => U key h i r - W key h i r) (x key) h ρ n) ≤ Δ) :
    let mass
        (s : K → ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
        (key : K) :=
      historyEffectMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s key h)).queryStep i E e) (O key) (x key) h ρ
    (∑' key, keyWeight key * mass s₁ key) ^ (2⁻¹ : ℝ) ≤
      (∑' key, keyWeight key * mass s₀ key) ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * Δ) ^ (2⁻¹ : ℝ) := by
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
      (rpow_inv_two_historyEffectMass_le I select localHistory queryHistory σ
        (hU key) (hW key) (common key) (O key) (contract key) (x key) h hρ) bot_le bot_le
  refine (rpow_inv_two_tsum_le_of_le_add_tsum_of_cutoff _ _ m q cutoff compare).trans
    (add_le_add le_rfl ?_)
  have htotal : (∑' n, ∑' key, m n key) ≤ Δ := by
    rw [tsum_eq_sum (s := Finset.range q)
      (fun n hn => by simp [cutoff n (by simpa using hn)])]
    exact hsum
  exact ENNReal.rpow_le_rpow (by gcongr) (by norm_num)

/-- If the weighted disagreement at each selected rank is bounded by `δ`, the root of the
modified weighted effect mass is at most the reference root plus `q√δ`. The program, the
contractive terminal measurement operators and both runtimes may depend on the challenge. -/
theorem rpow_inv_two_meanHistoryEffectMass_le {K : Type*}
    (keyWeight : K → ℝ≥0∞)
    {s₀ s₁ : K → ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U W : K → ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hU : ∀ key h i r, (s₀ key h i).branch r = MatrixMap.conj (U key h i r))
    (hW : ∀ key h i r, (s₁ key h i).branch r = MatrixMap.conj (W key h i r))
    (common : ∀ key h i r, select i = false → U key h i r = W key h i r)
    {Y : K → H × (Σ B, Z B) → Type y} [∀ key b, Fintype (Y key b)]
    (O : ∀ key (b : H × (Σ B, Z B)), Matrix (Y key b) (b.2.1 × D) ℂ)
    (contract : ∀ key b, (1 - (O key b)ᴴ * O key b).PosSemidef)
    (x : K → QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (port : spec.Port) (selects : ∀ i, select i = true ↔ i = port)
    (q : ℕ) (bound : ∀ key, (x key).IsQueryBoundAt port q) (δ : ℝ≥0∞)
    (hrank : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀ key)
        (fun h i r => U key h i r - W key h i r) (x key) h ρ n) ≤ δ) :
    let mass
        (s : K → ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
        (key : K) :=
      historyEffectMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s key h)).queryStep i E e) (O key) (x key) h ρ
    (∑' key, keyWeight key * mass s₁ key) ^ (2⁻¹ : ℝ) ≤
      (∑' key, keyWeight key * mass s₀ key) ^ (2⁻¹ : ℝ) +
      (q : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_meanHistoryEffectMass_le_of_sum_le I select localHistory queryHistory σ
    keyWeight hU hW common O contract x h hρ port selects q bound (Δ := (q : ℝ≥0∞) * δ)
    ((Finset.sum_le_sum fun n _ => hrank n).trans_eq (by simp [nsmul_eq_mul]))).trans
    (add_le_add le_rfl (le_of_eq ?_))
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end Quantum.QuantumRuntime
