/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryPotential
public import VCVio.Quantum.Comp.HistoryChord

/-!
# Trace balance along an adaptive history

Charge each query the trace it discards on its actual input. If local operations
preserve trace, the sum of these charges and the surviving terminal mass is the
initial trace. The arrival weights already include the probability of reaching
each call. No failure branch needs to be added to the program.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumRuntime

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {X : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

/-- Query losses telescope exactly, including on subnormalized inputs. -/
theorem historyArrivalWeight_add_trace_eq
    (wt : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      wt h i m + ∑' r, ENNReal.ofReal (((s h i).branch r m).trace.re) =
        ENNReal.ofReal m.trace.re)
    {x : QuantumComp L spec X A} (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ s wt x h ρ +
      ∑' b, ENNReal.ofReal ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b
        ρ).trace.re = ENNReal.ofReal ρ.trace.re := by
  classical
  simp_rw [← potential_one]
  induction x using QuantumComp.inductionOn generalizing h with
  | pure B y =>
    rw [historyArrivalWeight_pure, zero_add, runWithRuntimeHistory_eq]
    rw [QuantumComp.runWithHistory_pure_eq]
    change ∑' b, potential _ ((DSubInstrument.ret (fun b : H × (Σ u, X u) => b.2.1 × D)
      (h, ⟨B, y⟩)).branch b ρ) = _
    rw [tsum_eq_single (h, ⟨B, y⟩) fun b hb => by
      rw [DSubInstrument.branch_ret_of_ne _ hb, LinearMap.zero_apply, potential_zero],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
  | primBind B o k ih =>
    rw [QuantumComp.lossless_primBind_iff] at hx
    let T := (I o).frame D
    simp only [historyArrivalWeight_primBind, runWithRuntimeHistory_eq,
      QuantumComp.runWithHistory_primBind] at ih ⊢
    rw [tsum_potential_branch_bind (fun _ : H × (Σ u, X u) => (1 : Matrix D D ℂ)) _ _ hp,
      ← tsum_add]
    refine (tsum_congr fun b => ih b (hx.2 b) _ (T.posSemidef_branch_apply b hp)).trans ?_
    simp only [potential_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => T.trace_re_branch_apply_nonneg b hp)
      (T.isCPTNIFamily.summable_trace_re_apply hp), ← T.isCPTNIFamily.re_tsum_trace_apply,
      (hx.1.frame D).tsum_trace_eq]
  | queryBind B i E e k ih =>
    rw [QuantumComp.lossless_queryBind_iff] at hx
    let R := QuantumRuntime.mk D σ (s h)
    simp only [historyArrivalWeight_queryBind, runWithRuntimeHistory_eq,
      QuantumComp.runWithHistory_queryBind] at ih ⊢
    rw [tsum_potential_branch_bind (fun _ : H × (Σ u, X u) => (1 : Matrix D D ℂ)) _ _ hp,
      add_assoc, ← tsum_add]
    refine (congrArg (wt h i (callInput e D ρ) + ·) (tsum_congr fun r =>
      (ih r (hx r) _ ((R.queryStep i E e).posSemidef_branch_apply r hp)).trans
        (potential_queryStep R _ i E e r ρ))).trans ?_
    simp only [potential_one, R]
    rw [step h i _ (posSemidef_callInput e hp), trace_callInput]

/-- A cap on accumulated query losses gives the survival premise for
`historyEventMass_le_of_reject_of_loss` on a normalized input. -/
theorem one_sub_le_trace_of_historyArrivalWeight_le
    (wt : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      wt h i m + ∑' r, ENNReal.ofReal (((s h i).branch r m).trace.re) =
        ENNReal.ofReal m.trace.re)
    {x : QuantumComp L spec X A} (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) (hn : ρ.trace = 1)
    {loss : ℝ} (hl : 0 ≤ loss)
    (budget : historyArrivalWeight I localHistory queryHistory σ s wt x h ρ ≤
      ENNReal.ofReal loss) :
    1 - loss ≤ (∑' b, ENNReal.ofReal
    ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re).toReal := by
  have eq := historyArrivalWeight_add_trace_eq I localHistory queryHistory σ s wt step hx h hp
  rw [hn, Complex.one_re, ENNReal.ofReal_one] at eq
  have fin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top eq.le)
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top budget
  rw [ENNReal.toReal_ofReal hl] at bound
  have realEq := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_one] at realEq
  linarith

end Quantum.QuantumRuntime
