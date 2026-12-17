/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.RankPrefixSimulation
public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Comp.HistoryPotential
public import VCVio.Quantum.Comp.TotalQueryBound
import VCVio.Quantum.Comp.StopBeforeQuery
import VCVio.Quantum.Foundations.Hybrid

/-!
# Point and round budgets for history-dependent quantum comparisons

Count each selected port once for depth and charge its width for work.
If the squared local disagreement costs at most the rate times the width and
input trace, the square of the sum of root costs is at most the rate times
depth, work and initial trace. The local estimate need only hold on encoded
inputs. No input independence or uniform schedule of widths is required.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumRuntime

open QuantumComp Hybrid

universe u v u₁ v₁ w z y

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D D' : QReg} (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

/-- A pathwise budget bounds weighted arrivals even when the runtime and charges on states
depend on the classical history. -/
theorem historyArrivalWeight_le_of_isQueryChargeBound (width : spec.Port → ℕ)
    (wt : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (hw : ∀ h i ρ, ρ.PosSemidef → wt h i ρ ≤ width i * ENNReal.ofReal ρ.trace.re)
    {x : QuantumComp L spec Z A} {Q : ℕ} (hx : x.IsQueryChargeBound width Q)
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ s wt x h ρ ≤
      Q * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp.inductionOn generalizing h Q with
  | pure => simp
  | primBind _ o k ih =>
    rw [isQueryChargeBound_primBind_iff] at hx
    rw [historyArrivalWeight_primBind]
    refine (tsum_le_tsum fun b => ih b (hx b) _
        (((I o).frame D).posSemidef_branch_apply b hp)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul le_rfl (((I o).frame D).isCPTNIFamily.tsum_ofReal_trace_re_le hp) bot_le bot_le
  | queryBind _ i E e k ih =>
    rw [isQueryChargeBound_queryBind_iff] at hx
    rw [historyArrivalWeight_queryBind]
    let S := (QuantumRuntime.mk D σ (s h)).queryStep i E e
    refine (add_le_add (hw h i _ (posSemidef_callInput e hp))
      (tsum_le_tsum fun r => ih r (hx.2 r) _ (S.posSemidef_branch_apply r hp))).trans ?_
    rw [trace_callInput, ENNReal.tsum_mul_left]
    calc
      _ ≤ (width i : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re +
          (Q - width i : ℕ) * ENNReal.ofReal ρ.trace.re :=
        add_le_add le_rfl
          (mul_le_mul le_rfl (S.isCPTNIFamily.tsum_ofReal_trace_re_le hp) bot_le bot_le)
      _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hx.1]

variable (select : spec.Port → Bool) (σ' : SubState D')
  (s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i))
  (V : MatrixMap D D')
  (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
    V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
  (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ)
  (rate : ℝ≥0∞) (width : spec.Port → ℕ)
  (localCost : ∀ h i (ρ : Matrix (spec.In i × D) (spec.In i × D) ℂ), ρ.PosSemidef →
    krausWeight (F h) i (V.amplifyLeft (spec.In i) ρ) ≤
        rate * (width i * ENNReal.ofReal ρ.trace.re))

include σ hs localCost in
/-- The sum of square roots of the selected Kraus costs is bounded by the square root of
rounds times points times the price and input trace. The single-call inequality is needed
only on states encoded by the simulation. -/
theorem rankKrausWeight_root_sum_le_of_rounds_points
    {x : QuantumComp L spec Z A} {d Q : ℕ} (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hp : ρ.PosSemidef) :
    ∑' n, (rankKrausWeight I select localHistory queryHistory σ' (s₀ := s') F
        x h (V.amplifyLeft A ρ) n) ^ (2⁻¹ : ℝ) ≤
      ((d : ℝ≥0∞) * (rate * (Q * ENNReal.ofReal ρ.trace.re))) ^ (2⁻¹ : ℝ) := by
  apply (tsum_rpow_inv_two_le_of_cutoff _ d ?_).trans
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply mul_le_mul le_rfl _ bot_le bot_le
    let wt := fun (_ : H) (i : spec.Port) (m : Matrix (spec.In i × D) (spec.In i × D) ℂ) =>
      (width i : ℝ≥0∞) * ENNReal.ofReal m.trace.re
    let P := fun n => QuantumComp.rankPrefix D select localHistory queryHistory
      (fun o _ => (I o).frame D)
      (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n
    have rank (n : ℕ) :
        rankKrausWeight I select localHistory queryHistory σ'
          (s₀ := s') F x h (V.amplifyLeft A ρ) n ≤
          rate * (P n).branchWeight
            (fun a m => wt a.history a.port (callInput a.expose D m)) ρ := by
      rw [rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum,
        DSubInstrument.branchWeight_eq_tsum, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro a
      have hc := LinearMap.congr_fun (callInput_comp_amplifyLeft a.expose V) ((P n).branch a ρ)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
      have sim := LinearMap.congr_fun
        (rankPrefix_simulation I select localHistory queryHistory σ σ' V hs x h n a) ρ
      simp only [LinearMap.comp_apply] at sim
      dsimp only
      rw [sim, arrivalKrausWeight_eq, hc]
      exact localCost _ _ _ (posSemidef_callInput _ ((P n).posSemidef_branch_apply a hp))
    refine (tsum_le_tsum rank).trans ?_
    rw [ENNReal.tsum_mul_left]
    apply mul_le_mul le_rfl _ bot_le bot_le
    unfold P
    rw [tsum_rankPrefix_branchWeight_eq I localHistory queryHistory σ s wt select
      (fun _ _ _ _ hs' hp' => by
          simp only [wt, Matrix.ofReal_trace_re_tsum hs' hp', ENNReal.tsum_mul_left]) x h hp]
    exact historyArrivalWeight_le_of_isQueryChargeBound I localHistory queryHistory σ s width _
      (fun _ i _ _ => by cases select i <;> simp [wt]) hq h hp
  · intro n hn
    rw [rankKrausWeight_eq, QuantumComp.rankPrefix_eq_fail_of_queryChargeBound
      localHistory queryHistory D' _ _ select x h hd hn]
    simp [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branch_fail, arrivalKrausWeight_eq,
      krausWeight, callInput]

include σ hs in
/-- For a contractive terminal measurement, a price per queried point contributes at most
the square root of the round budget times the priced point budget to the root success mass. -/
theorem rpow_inv_two_historyEffectMass_le_of_rounds_points
    {t : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ}
    (hU : ∀ h i r, (s' h i).branch r = MatrixMap.conj (U h i r))
    (hW : ∀ h i r, (t h i).branch r = MatrixMap.conj (W h i r))
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (price : ∀ h i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      krausWeight (fun i r => U h i r - W h i r) i (V.amplifyLeft (spec.In i) m) ≤
        rate * (width i * ENNReal.ofReal m.trace.re))
    {Y : H × (Σ B, Z B) → Type y} [∀ b, Fintype (Y b)]
    (O : ∀ b : H × (Σ B, Z B), Matrix (Y b) (b.2.1 × D') ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    {x : QuantumComp L spec Z A} {d Q : ℕ}
    (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hp : ρ.PosSemidef) (hp' : (V.amplifyLeft A ρ).PosSemidef) :
    let mass (run : ∀ (_ : H) i,
        SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)) :=
      historyEffectMass localHistory queryHistory D' (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (run h)).queryStep i E e)
        O x h (V.amplifyLeft A ρ)
    (mass t) ^ (2⁻¹ : ℝ) ≤ (mass s') ^ (2⁻¹ : ℝ) +
      ((d : ℝ≥0∞) * (rate * (Q * ENNReal.ofReal ρ.trace.re))) ^ (2⁻¹ : ℝ) := by
  exact (rpow_inv_two_historyEffectMass_le I select localHistory queryHistory σ'
    hU hW common O contract x h hp').trans (add_le_add le_rfl
      (rankKrausWeight_root_sum_le_of_rounds_points I localHistory queryHistory σ s select
        σ' s' V hs _ rate width price hd hq h hp))

include σ hs in
/-- A classical event on the output and history inherits the same work and depth bound.
The program and the two runtimes may lose trace. -/
theorem rpow_inv_two_historyEventMass_le_of_rounds_points
    {t : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ}
    (hU : ∀ h i r, (s' h i).branch r = MatrixMap.conj (U h i r))
    (hW : ∀ h i r, (t h i).branch r = MatrixMap.conj (W h i r))
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (price : ∀ h i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      krausWeight (fun i r => U h i r - W h i r) i (V.amplifyLeft (spec.In i) m) ≤
        rate * (width i * ENNReal.ofReal m.trace.re))
    (accept : H × (Σ B, Z B) → Bool)
    {x : QuantumComp L spec Z A} {d Q : ℕ}
    (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hp : ρ.PosSemidef) (hp' : (V.amplifyLeft A ρ).PosSemidef) :
    let mass (run : ∀ (_ : H) i,
        SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)) :=
      historyEventMass localHistory queryHistory D' (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (run h)).queryStep i E e)
        accept x h (V.amplifyLeft A ρ)
    (mass t) ^ (2⁻¹ : ℝ) ≤ (mass s') ^ (2⁻¹ : ℝ) +
      ((d : ℝ≥0∞) * (rate * (Q * ENNReal.ofReal ρ.trace.re))) ^ (2⁻¹ : ℝ) := by
  exact (rpow_inv_two_historyEventMass_le I select localHistory queryHistory σ'
    hU hW common accept x h hp').trans (add_le_add le_rfl
      (rankKrausWeight_root_sum_le_of_rounds_points I localHistory queryHistory σ s select
        σ' s' V hs _ rate width price hd hq h hp))

end Quantum.QuantumRuntime
