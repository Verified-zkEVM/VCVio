/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistorySchedule
import VCVio.Quantum.Comp.StopBeforeQuery
import VCVio.Quantum.Foundations.Hybrid

/-!
# Averaged adaptive hybrids with parallel work budgets

The reference run is independent of the index `k`. Both the other runtime
and the terminal test may depend on that index. The estimate averages
squared costs at each arrival before summing their square roots.
-/

public section
open Matrix
open scoped ComplexOrder ENNReal
namespace Quantum.QuantumRuntime
open QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}

/-- Either a work bound or a schedule can certify the amplitude multiplier. -/
inductive WorkBound (select : spec.Port → Bool) (width : spec.Port → ℕ)
    (x : QuantumComp L spec Z A) : ℝ≥0∞ → Prop where
  | points {d Q : ℕ} (depth : x.IsQueryChargeBound (fun i => (select i).toNat) d)
      (work : x.IsQueryChargeBound width Q) :
      WorkBound select width x (((d : ℝ≥0∞) * Q) ^ (2⁻¹ : ℝ))
  | schedule {d : ℕ} {k : ℕ → ℕ} (depth : x.IsQueryChargeBound (fun i => (select i).toNat) d)
      (caps : ∀ n, n < d → RankBound select width x n (k n)) :
      WorkBound select width x (scheduleRoot k d)

variable (I : L.Interp) (select : spec.Port → Bool) (width : spec.Port → ℕ)
  (lh : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (qh : ∀ i, spec.Result i → H → H) (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

/-- The reference pays for the work at a rank only on paths reaching it. -/
noncomputable def rankWork (x : QuantumComp L spec Z A) (h : H) (ρ : SubState (A × D))
    (n : ℕ) : ℝ≥0∞ :=
  (rankPrefix D select lh qh (fun o _ => (I o).frame D)
    (fun i E e a => (QuantumRuntime.mk D σ (s a)).queryStep i E e) x h n).branchWeight
    (fun a m => width a.port * ENNReal.ofReal m.trace.re) ρ.matrix

theorem rankWork_root_le {x : QuantumComp L spec Z A} {B : ℝ≥0∞}
    (bound : WorkBound select width x B) (h : H) (ρ : SubState (A × D)) :
    ∑' n, (rankWork I select width lh qh σ s x h ρ n) ^ (2⁻¹ : ℝ) ≤ B := by
  have tr : ENNReal.ofReal ρ.matrix.trace.re ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ρ.trace_re_le_one
  have cut {d : ℕ} (depth : x.IsQueryChargeBound (fun i => (select i).toNat) d)
      (n : ℕ) (hn : d ≤ n) : rankWork I select width lh qh σ s x h ρ n = 0 := by
    rw [rankWork, rankPrefix_eq_fail_of_queryChargeBound lh qh D _ _ select x h depth hn]
    simp [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branch_fail]
  cases bound with
  | @points d Q depth work =>
    refine (tsum_rpow_inv_two_le_of_cutoff _ d (cut depth)).trans ?_
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply mul_le_mul le_rfl _ bot_le bot_le
    let wt := fun (_ : H) (i : spec.Port) (m : Matrix (spec.In i × D) (spec.In i × D) ℂ) =>
      (width i : ℝ≥0∞) * ENNReal.ofReal m.trace.re
    have sum := tsum_rankPrefix_branchWeight_eq I lh qh σ s wt select
      (fun _ _ _ _ hs hp => by
        simp only [wt, Matrix.ofReal_trace_re_tsum hs hp, ENNReal.tsum_mul_left]) x h ρ.posSemidef
    simp only [wt, trace_callInput] at sum
    unfold rankWork
    rw [sum]
    exact (historyArrivalWeight_le_of_isQueryChargeBound I lh qh σ s width _
      (fun _ i _ _ => by cases select i <;> simp) work h ρ.posSemidef).trans
        (mul_le_of_le_one_right' tr)
  | @schedule d k depth caps =>
    rw [tsum_eq_sum (s := Finset.range d) ?_]
    · refine Finset.sum_le_sum fun n hn => ENNReal.rpow_le_rpow ?_ (by norm_num)
      let P := rankPrefix D select lh qh (fun o _ => (I o).frame D)
        (fun i E e a => (QuantumRuntime.mk D σ (s a)).queryStep i E e) x h n
      rw [rankWork, DSubInstrument.branchWeight_eq_tsum]
      refine le_trans ?_ (mul_le_of_le_one_right' ((P.isCPTNIFamily.tsum_ofReal_trace_re_le
        ρ.posSemidef).trans tr))
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      by_cases hw : width a.port ≤ k n
      · exact mul_le_mul (by exact_mod_cast hw) le_rfl bot_le bot_le
      · have hz : P.branch a = 0 := rankPrefix_zero_of_rankBound select width D lh qh _ _
          x h n _ a (caps n (Finset.mem_range.mp hn)) hw
        change width a.port * ENNReal.ofReal (P.branch a ρ.matrix).trace.re ≤ _
        simp [hz]
    · intro n hn
      rw [cut depth n (by simpa using hn), ENNReal.zero_rpow_of_pos (by norm_num)]

/-- A pointwise mean squared cost on the common run suffices for an adaptive
comparison with tests that depend on the index and arbitrary spectator memory. -/
theorem mean_event_root_le {K : Type*} (weight : K → ℝ≥0∞)
    {t : K → ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {U : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    {W : K → ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
    (hu : ∀ a i r, (s a i).branch r = MatrixMap.conj (U a i r))
    (hw : ∀ k a i r, (t k a i).branch r = MatrixMap.conj (W k a i r))
    (same : ∀ k a i r, select i = false → U a i r = W k a i r)
    (rate : ℝ≥0∞)
    (cost : ∀ a i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      (∑' k, weight k * krausWeight (fun j r => U a j r - W k a j r) i m) ≤
        rate * (width i * ENNReal.ofReal m.trace.re))
    (accept : K → H × (Σ B, Z B) → Bool)
    {x : QuantumComp L spec Z A} {B : ℝ≥0∞} (bound : WorkBound select width x B)
    (h : H) (ρ : SubState (A × D)) :
    let mass (run : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
        (k : K) := historyEventMass lh qh D (fun o _ => (I o).frame D)
          (fun i E e a => (QuantumRuntime.mk D σ (run a)).queryStep i E e) (accept k) x h ρ.matrix
    (∑' k, weight k * mass (t k) k) ^ (2⁻¹ : ℝ) ≤
      (∑' k, weight k * mass s k) ^ (2⁻¹ : ℝ) + B * rate ^ (2⁻¹ : ℝ) := by
  intro mass
  let m (n : ℕ) (k : K) := weight k * rankKrausWeight I select lh qh σ (s₀ := s)
    (fun a i r => U a i r - W k a i r) x h ρ.matrix n
  have compare (k : K) : (weight k * mass (t k) k) ^ (2⁻¹ : ℝ) ≤
      (weight k * mass s k) ^ (2⁻¹ : ℝ) + ∑' n, m n k ^ (2⁻¹ : ℝ) := by
    simp only [m, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [ENNReal.tsum_mul_left, ← mul_add]
    exact mul_le_mul le_rfl (rpow_inv_two_historyEventMass_le I select lh qh σ
      hu (hw k) (same k) (accept k) x h ρ.posSemidef) bot_le bot_le
  refine (rpow_inv_two_tsum_le_of_le_add_tsum compare).trans (add_le_add le_rfl ?_)
  rw [mul_comm B]
  refine le_trans ?_ (mul_le_mul le_rfl (rankWork_root_le I select width lh qh σ s bound h ρ)
    bot_le bot_le)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [m, rankKrausWeight_eq, rankWork, DSubInstrument.branchWeight_eq_tsum,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun a => ?_
  have hp := (rankPrefix D select lh qh (fun o _ => (I o).frame D)
    (fun i E e b => (QuantumRuntime.mk D σ (s b)).queryStep i E e)
    x h n).posSemidef_branch_apply a ρ.posSemidef
  have hc := cost a.history a.port _ (posSemidef_callInput a.expose hp)
  rw [trace_callInput] at hc
  simp only [arrivalKrausWeight_eq]
  exact hc

end Quantum.QuantumRuntime
