/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.ChargeWeight
public import VCVio.Quantum.Comp.HistoryRun
import all VCVio.Quantum.Comp.HistoryRun
import QuantumFoundations.MatrixMap.Norm

/-!
# Two continuation budgets for an adaptive quantum run

A continuation uses a primary potential and an auxiliary potential on each unnormalized
branch. Free steps contract the sums of both potentials. A charged call may grow the root
of the primary potential by a fixed multiple of the auxiliary root, while the auxiliary
potential still contracts. A terminal instrument can charge another auxiliary root.
The continuation estimate sums actual outcome weights, including for trace-decreasing steps.
The history-dependent form admits whole macro instruments controlled by earlier outcomes;
the fixed-runtime form uses the same continuation argument.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Quantum

/-- The primary and auxiliary potential on a subnormalized branch. -/
structure ContinuationBudget where
  /-- Potential whose square root can grow at a charged step. -/
  primary : ℝ≥0∞
  /-- Potential paying for primary growth and the terminal test. -/
  auxiliary : ℝ≥0∞

namespace ContinuationBudget

/-- The root bound with `n` units of charge still available. -/
@[expose]
noncomputable def bound (b : ContinuationBudget) (rate : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  b.primary ^ (2⁻¹ : ℝ) + (n * rate + 1) * b.auxiliary ^ (2⁻¹ : ℝ)

/-- The aggregate budget after a step. The auxiliary potential contracts, and each unit
spent permits growth in the root of the primary potential. -/
@[expose]
def Step {β : Type*} (b : ContinuationBudget) (next : β → ContinuationBudget)
    (rate : ℝ≥0∞) (spent : ℕ) : Prop :=
  (∑' i, (next i).auxiliary) ≤ b.auxiliary ∧
    (∑' i, (next i).primary) ^ (2⁻¹ : ℝ) ≤
      b.primary ^ (2⁻¹ : ℝ) + (spent * rate) * b.auxiliary ^ (2⁻¹ : ℝ)

/-- Contraction of both potentials suffices for a step with zero charge. -/
theorem step_zero {β : Type*} {b : ContinuationBudget} {next : β → ContinuationBudget}
    (rate : ℝ≥0∞) (hp : (∑' i, (next i).primary) ≤ b.primary)
    (ha : (∑' i, (next i).auxiliary) ≤ b.auxiliary) : b.Step next rate 0 := by
  refine ⟨ha, ?_⟩
  simpa using ENNReal.rpow_le_rpow hp (by norm_num : (0 : ℝ) ≤ 2⁻¹)

/-- Cauchy–Schwarz combines the child continuation bounds after spending `spent` calls. -/
theorem Step.tsum_rpow_le {β : Type*} {b : ContinuationBudget}
    {next : β → ContinuationBudget} {rate : ℝ≥0∞} {spent : ℕ}
    (step : b.Step next rate spent) {n : ℕ} (hspent : spent ≤ n) (value : β → ℝ≥0∞)
    (h : ∀ i, value i ^ (2⁻¹ : ℝ) ≤ (next i).bound rate (n - spent)) :
    (∑' i, value i) ^ (2⁻¹ : ℝ) ≤ b.bound rate n := by
  let c : ℝ≥0∞ := (n - spent : ℕ) * rate + 1
  have hscale (x : ℝ≥0∞) :
      (c ^ (2 : ℝ) * x) ^ (2⁻¹ : ℝ) = c * x ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
  have hchild i : value i ^ (2⁻¹ : ℝ) ≤ (next i).primary ^ (2⁻¹ : ℝ) +
      (c ^ (2 : ℝ) * (next i).auxiliary) ^ (2⁻¹ : ℝ) := by
    simpa only [bound, c, hscale] using h i
  calc
    _ ≤ (∑' i, (next i).primary) ^ (2⁻¹ : ℝ) +
        (∑' i, c ^ (2 : ℝ) * (next i).auxiliary) ^ (2⁻¹ : ℝ) :=
      rpow_inv_two_tsum_le_of_le_add hchild
    _ ≤ b.primary ^ (2⁻¹ : ℝ) + (spent * rate) * b.auxiliary ^ (2⁻¹ : ℝ) +
          c * b.auxiliary ^ (2⁻¹ : ℝ) := by
      rw [ENNReal.tsum_mul_left, hscale]
      exact add_le_add step.2 (by gcongr; exact step.1)
    _ = b.primary ^ (2⁻¹ : ℝ) +
          ((↑(spent + (n - spent)) : ℝ≥0∞) * rate + 1) * b.auxiliary ^ (2⁻¹ : ℝ) := by
      simp only [c, Nat.cast_add, add_mul]
      ac_rfl
    _ = _ := by rw [Nat.add_sub_of_le hspent]; rfl

end ContinuationBudget

namespace QuantumComp
universe u v u₁ v₁ w z
variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}}
  {X : QReg → Type w} {H : Type z} {A B : QReg} {γ : Type*} [MeasurableSpace γ]

/-- Bound a terminal event along history-dependent instruments with two continuation budgets.
Charges apply to source calls. A source instrument may implement several internal actions.
The terminal observer retains both the final history and the full joint substate. -/
theorem rpow_runWithHistory_terminal_le_of_continuationBudget
    (D : QReg)
    (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
    (queryHistory : ∀ i, spec.Result i → H → H)
    (localStep : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (x : QuantumComp L spec X A)
    (test : H → (p : Σ A, X A) → SubInstrument (p.1 × D) B γ)
    {s : Set γ} (hs : MeasurableSet s)
    (charge : spec.Port → ℕ) (rate : ℝ≥0∞)
    (budget : ℕ → H → (A : QReg) → SubState (A × D) → ContinuationBudget)
    (valid : ℕ → H → {A : QReg} → QuantumComp L spec X A → SubState (A × D) → Prop)
    (hlocal : ∀ {A : QReg} (o : L.Op A)
      (k : (b : L.Outcome o) → QuantumComp L spec X (L.next o b))
      (n h) (ρ : SubState (A × D)),
      valid n h (QuantumComp.primBind o k) ρ →
      let next b := (localStep o h).post ρ b
      (∀ b, valid n (localHistory o b h) (k b) (next b)) ∧
        (budget n h A ρ).Step
          (fun b => budget n (localHistory o b h) (L.next o b) (next b)) rate 0)
    (hquery : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
      (k : spec.Result i → QuantumComp L spec X (QReg.of (spec.Out i × E)))
      (n h) (ρ : SubState (A × D)),
      valid n h (QuantumComp.queryBind i E e k) ρ → charge i ≤ n →
      let next b := (queryStep i E e h).post ρ b
      (∀ b, valid (n - charge i) (queryHistory i b h) (k b) (next b)) ∧
        (budget n h A ρ).Step (fun b =>
          budget (n - charge i) (queryHistory i b h) (QReg.of (spec.Out i × E)) (next b))
          rate (charge i))
    (hterminal : ∀ {A : QReg} (a : X A) (n h) (ρ : SubState (A × D)),
      valid n h (QuantumComp.pure a) ρ →
      ((test h ⟨A, a⟩).outcomeMeasure ρ s) ^ (2⁻¹ : ℝ) ≤ (budget n h A ρ).bound rate 0)
    (n : ℕ) (h : H) (ρ : SubState (A × D)) (hv : valid n h x ρ)
    (hq : x.IsQueryChargeBound charge n) :
    (((runWithHistory D localHistory queryHistory localStep queryStep x h).bind
      (fun b => test b.1 b.2)).outcomeMeasure ρ s) ^ (2⁻¹ : ℝ) ≤
      (budget n h A ρ).bound rate n := by
  induction x using QuantumComp.inductionOn generalizing n h with
  | pure A a =>
    change (((DSubInstrument.ret (fun b : H × (Σ U, X U) => b.2.1 × D)
      (h, ⟨A, a⟩)).bind (fun b => test b.1 b.2)).outcomeMeasure ρ s) ^ _ ≤ _
    rw [DSubInstrument.ret_bind]
    refine (hterminal a n h ρ hv).trans ?_
    simp only [ContinuationBudget.bound, Nat.cast_zero, zero_mul, zero_add]
    gcongr
    exact le_add_self
  | primBind A o k ih =>
    obtain ⟨hvalid, hstep⟩ := hlocal o k n h ρ hv
    rw [runWithHistory_primBind, DSubInstrument.bind_assoc,
      DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hs]
    rw [QuantumComp.isQueryChargeBound_primBind_iff] at hq
    exact hstep.tsum_rpow_le (Nat.zero_le n) _ fun b =>
      ih b n (localHistory o b h) ((localStep o h).post ρ b) (hvalid b) (hq b)
  | queryBind A i E e k ih =>
    rw [QuantumComp.isQueryChargeBound_queryBind_iff] at hq
    obtain ⟨hvalid, hstep⟩ := hquery i E e k n h ρ hv hq.1
    rw [runWithHistory_queryBind, DSubInstrument.bind_assoc,
      DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hs]
    exact hstep.tsum_rpow_le hq.1 _ fun b =>
      ih b (n - charge i) (queryHistory i b h) ((queryStep i E e h).post ρ b)
        (hvalid b) (hq.2 b)
end QuantumComp

namespace QuantumRuntime

universe u v u₁ v₁ w

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)
  {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A B : QReg}
  {γ H : Type*} [MeasurableSpace γ]

/-- A terminal test applied to each reached leaf of a quantum program. -/
noncomputable def terminalMeasure (x : QuantumComp L spec X A)
    (test : (p : Σ A, X A) → SubInstrument (p.1 × R.D) B γ) (ρ : SubState (A × R.D)) :
    Measure γ :=
  ((R.run I x).bind test).outcomeMeasure ρ

/-- Evaluate the terminal test after the actual run instrument. -/
theorem terminalMeasure_eq (x : QuantumComp L spec X A)
    (test : (p : Σ A, X A) → SubInstrument (p.1 × R.D) B γ) (ρ : SubState (A × R.D)) :
    R.terminalMeasure I x test ρ = ((R.run I x).bind test).outcomeMeasure ρ := by
  rw [terminalMeasure]

/-- Bound a terminal event from the local two-budget laws along an adaptive run.
The history is updated on actual outcomes. The invariant may relate the remaining program
to the joint substate, for example when the continuation records signing decisions.
Each port spends its prescribed charge. -/
theorem rpow_terminalMeasure_le_of_continuationBudget (x : QuantumComp L spec X A)
    (test : (p : Σ A, X A) → SubInstrument (p.1 × R.D) B γ) {s : Set γ} (hs : MeasurableSet s)
    (charge : spec.Port → ℕ) (rate : ℝ≥0∞)
    (budget : ℕ → H → (A : QReg) → SubState (A × R.D) → ContinuationBudget)
    (valid : ℕ → H → {A : QReg} → QuantumComp L spec X A → SubState (A × R.D) → Prop)
    (localHistory : {A : QReg} → (o : L.Op A) → L.Outcome o → H → H)
    (queryHistory : (i : spec.Port) → spec.Result i → H → H)
    (hlocal : ∀ {A : QReg} (o : L.Op A)
      (k : (b : L.Outcome o) → QuantumComp L spec X (L.next o b))
      (n h) (ρ : SubState (A × R.D)),
      valid n h (QuantumComp.primBind o k) ρ →
      let next b := ((I o).frame R.D).post ρ b
      (∀ b, valid n (localHistory o b h) (k b) (next b)) ∧
        (budget n h A ρ).Step
          (fun b => budget n (localHistory o b h) (L.next o b) (next b)) rate 0)
    (hquery : ∀ {A : QReg} (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E)
      (k : spec.Result i → QuantumComp L spec X (QReg.of (spec.Out i × E)))
      (n h) (ρ : SubState (A × R.D)),
      valid n h (QuantumComp.queryBind i E ℓ k) ρ →
      charge i ≤ n →
      let next b := (R.queryStep i E ℓ).post ρ b
      (∀ b, valid (n - charge i) (queryHistory i b h) (k b) (next b)) ∧
        (budget n h A ρ).Step (fun b =>
          budget (n - charge i) (queryHistory i b h) (QReg.of (spec.Out i × E)) (next b))
          rate (charge i))
    (hterminal : ∀ {A : QReg} (a : X A) (n h) (ρ : SubState (A × R.D)),
      valid n h (QuantumComp.pure a) ρ →
      ((test ⟨A, a⟩).outcomeMeasure ρ s) ^ (2⁻¹ : ℝ) ≤ (budget n h A ρ).bound rate 0)
    (n : ℕ) (h : H) (ρ : SubState (A × R.D)) (hv : valid n h x ρ)
    (hq : x.IsQueryChargeBound charge n) :
    (R.terminalMeasure I x test ρ s) ^ (2⁻¹ : ℝ) ≤ (budget n h A ρ).bound rate n := by
  rw [terminalMeasure,
    ← QuantumComp.bind_runWithHistory_ret_eq_run localHistory queryHistory R I x h,
    DSubInstrument.bind_assoc]
  simp_rw [DSubInstrument.ret_bind]
  exact QuantumComp.rpow_runWithHistory_terminal_le_of_continuationBudget R.D
    localHistory queryHistory (fun o _ => (I o).frame R.D)
    (fun i E e _ => R.queryStep i E e) x (fun _ p => test p) hs charge rate budget valid
    hlocal hquery hterminal n h ρ hv hq

end QuantumRuntime
end Quantum
