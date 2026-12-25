/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Foundations.BranchWeight
public import VCVio.Quantum.Comp.HistoryRun
public import VCVio.Quantum.Comp.RankPrefix
public import VCVio.Quantum.Comp.Hybrid

/-!
# Square-root hybrid with classical history and selected ports

Each query result has one Kraus operator, which may depend on the classical history.
The two runtimes use the same operator on unselected ports, which preserve the selected
rank. The hybrid charges the incoming rank-prefix states of the reference runtime,
including their branch weights. Local instruments are common to both runs.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum

namespace QuantumRuntime

open Hybrid

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
  (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))

private noncomputable def zeroState (B : QReg) : SubState B :=
  ⟨0, Matrix.PosSemidef.zero, by simp⟩

private noncomputable abbrev ctrlAt (h : H) :=
  ctrlRuntime (zeroState (QReg.of (D × Bool))) (hU h) (hW h)

private noncomputable abbrev runtimeAt
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (h : H) := QuantumRuntime.mk D σ (s h)

private noncomputable abbrev ctrlRun (x : QuantumComp L spec Z A) (h : H) :=
  QuantumComp.runWithHistory (QReg.of (D × Bool)) localHistory queryHistory
    (fun o _ => (I o).frame (D × Bool))
    (fun i E e h => (ctrlAt hU hW h).queryStep i E e) x h

/-- Run a family of runtimes while threading the classical history through the program. -/
noncomputable def runWithRuntimeHistory
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) :=
  QuantumComp.runWithHistory D localHistory queryHistory
    (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h

/-- The runtime uses the step selected by the current history at each query. -/
theorem runWithRuntimeHistory_eq
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) :
    runWithRuntimeHistory I localHistory queryHistory σ s x h =
      QuantumComp.runWithHistory D localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h := by
  rw [runWithRuntimeHistory]

/-- Kraus difference weight on the complete incoming matrix of one arrival. -/
noncomputable def arrivalKrausWeight
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (a : QueryArrival spec H) (ρ : Matrix (a.input × D) (a.input × D) ℂ) : ℝ≥0∞ :=
  krausWeight (F a.history) a.port (callInput a.expose D ρ)

/-- The arrival weight evaluates the Kraus operators at the arrival's history and port. -/
theorem arrivalKrausWeight_eq
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (a : QueryArrival spec H) (ρ : Matrix (a.input × D) (a.input × D) ℂ) :
    arrivalKrausWeight F a ρ = krausWeight (F a.history) a.port (callInput a.expose D ρ) := by
  rw [arrivalKrausWeight]

private theorem arrivalKrausWeight_additive
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (a : QueryArrival spec H) {ι : Type*}
    {g : ι → Matrix (a.input × D) (a.input × D) ℂ}
    (hg : Summable g) (hgpos : ∀ b, (g b).PosSemidef) :
    arrivalKrausWeight F a (∑' b, g b) = ∑' b, arrivalKrausWeight F a (g b) := by
  simp only [arrivalKrausWeight, krausWeight]
  rw [tsum_comm, MatrixMap.map_tsum _ hg]
  exact tsum_congr fun r => (MatrixMap.isCP_conj _).ofReal_trace_re_tsum
    (MatrixMap.summable_comp _ hg) (fun b => posSemidef_callInput a.expose (hgpos b))

/-- Total Kraus difference weight at the selected rank of the reference history run. -/
noncomputable def rankKrausWeight
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) : ℝ≥0∞ :=
  (QuantumComp.rankPrefix D select localHistory queryHistory
    (fun o _ => (I o).frame D) (fun i E e h => (runtimeAt σ s₀ h).queryStep i E e) x h n
    ).branchWeight (arrivalKrausWeight F) ρ

/-- The weight at a rank sums the Kraus weights over the arrivals at that rank. -/
theorem rankKrausWeight_eq
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F x h ρ n =
      (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s₀ h)).queryStep i E e) x h n
      ).branchWeight (arrivalKrausWeight F) ρ := by
  rw [rankKrausWeight]

/-- A syntactic budget on the sole selected port cuts off every later rank. -/
theorem rankKrausWeight_eq_zero_of_queryBoundAt
    (port : spec.Port) (selects : ∀ i, select i = true ↔ i = port)
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ)
    {q n : ℕ} (bound : x.IsQueryBoundAt port q) (past : q ≤ n) :
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F x h ρ n = 0 := by
  unfold rankKrausWeight
  rw [QuantumComp.rankPrefix_eq_fail_of_queryBoundAt _ _ _ _ _ _ port selects x h bound past]
  simp [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branch_fail, arrivalKrausWeight,
    krausWeight]

private theorem rankKrausWeight_primBind
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (o : L.Op A) (k : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b))
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F
      (QuantumComp.primBind o k) h ρ n =
      ∑' b, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F
        (k b) (localHistory o b h) (((I o).frame D).branch b ρ) n := by
  unfold rankKrausWeight
  rw [QuantumComp.rankPrefix_primBind]
  exact DSubInstrument.branchWeight_bind _ _ _
    (fun _ _ hg hpos => arrivalKrausWeight_additive _ _ hg hpos) hρ

private theorem rankKrausWeight_queryBind
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E)))
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F
      (QuantumComp.queryBind i E e k) h ρ n =
      if select i && n == 0 then krausWeight (F h) i (callInput e D ρ)
      else ∑' r, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F
        (k r) (queryHistory i r h) (((runtimeAt σ s₀ h).queryStep i E e).branch r ρ)
        (n - (select i).toNat) := by
  classical
  unfold rankKrausWeight
  rw [QuantumComp.rankPrefix_queryBind]
  split
  · rw [DSubInstrument.branchWeight_eq_tsum, tsum_eq_single (⟨h, A, i, E, e⟩ : QueryArrival spec H)]
    · rw [DSubInstrument.branch_ret_self, LinearMap.id_apply]
      rfl
    · intro a ha
      rw [DSubInstrument.branch_ret_of_ne _ ha, LinearMap.zero_apply]
      simp [arrivalKrausWeight, krausWeight]
  · exact DSubInstrument.branchWeight_bind _ _ _
      (fun _ _ hg hpos => arrivalKrausWeight_additive _ _ hg hpos) hρ

private theorem project_ctrl_step (h : H) (i : spec.Port) (E : QReg)
    (e : A ≃ spec.In i × E) (r : spec.Result i) (flag : Bool)
    (Γ : Matrix (A × (D × Bool)) (A × (D × Bool)) ℂ) :
    MatrixMap.conj (sel (QReg.of (spec.Out i × E)) flag)
      (((ctrlAt hU hW h).queryStep i E e).branch r Γ) =
      (((runtimeAt σ (match flag with | false => s₀ | true => s₁) h).queryStep i E e).branch r)
        (MatrixMap.conj (sel A flag) Γ) := by
  cases flag with
  | false =>
    have eq := LinearMap.congr_fun
      (intertwines_queryStep (R₁ := ctrlAt hU hW h) (R₂ := runtimeAt σ s₀ h)
        (V := MatrixMap.conj (inj D false)ᴴ)
        (ctrlRuntime_simulation_false (zeroState _) σ (hU h) (hW h) i) E e r) Γ
    simpa only [LinearMap.comp_apply, ← conj_sel, Bool.false_eq_true, ite_false, ite_true]
      using eq.symm
  | true =>
    have eq := LinearMap.congr_fun
      (intertwines_queryStep (R₁ := ctrlAt hU hW h) (R₂ := runtimeAt σ s₁ h)
        (V := MatrixMap.conj (inj D true)ᴴ)
        (ctrlRuntime_simulation_true (zeroState _) σ (hU h) (hW h) i) E e r) Γ
    simpa only [LinearMap.comp_apply, ← conj_sel, Bool.false_eq_true, ite_false, ite_true]
      using eq.symm

private theorem project_ctrl_run (x : QuantumComp L spec Z A) (h : H)
    (b : H × (Σ u, Z u)) (flag : Bool)
    (Γ : Matrix (A × (D × Bool)) (A × (D × Bool)) ℂ) :
    MatrixMap.conj (sel b.2.1 flag) ((ctrlRun I localHistory queryHistory hU hW x h).branch b Γ) =
      (runWithRuntimeHistory I localHistory queryHistory σ
        (match flag with | false => s₀ | true => s₁) x h).branch b
        (MatrixMap.conj (sel A flag) Γ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [ctrlRun, runWithRuntimeHistory, QuantumComp.runWithHistory_pure_eq,
      QuantumComp.runWithHistory_pure_eq]
    by_cases eq : b = (h, ⟨A, y⟩)
    · subst b
      simp only [DSubInstrument.branch_ret_self, LinearMap.id_apply]
    · simp only [DSubInstrument.branch_ret_of_ne _ eq, LinearMap.zero_apply, map_zero]
  | primBind B o k ih =>
    simp only [ctrlRun, runWithRuntimeHistory, QuantumComp.runWithHistory_primBind,
      DSubInstrument.branch_bind_apply]
    have summable := ((((I o).frame (D × Bool)).isCPTNIFamily.comp_eval
      (fun r => (ctrlRun I localHistory queryHistory hU hW (k r)
        (localHistory o r h)).isCPTNIFamily) b).summable_apply Γ)
    simp only [LinearMap.comp_apply] at summable
    rw [MatrixMap.map_tsum _ summable]
    exact tsum_congr fun r => (ih r _ _).trans
      (congrArg _ (conj_sel_amplify ((I o).branch r) flag Γ))
  | queryBind B i E e k ih =>
    simp only [ctrlRun, runWithRuntimeHistory, QuantumComp.runWithHistory_queryBind,
      DSubInstrument.branch_bind_apply]
    have summable := ((((ctrlAt hU hW h).queryStep i E e).isCPTNIFamily.comp_eval
      (fun r => (ctrlRun I localHistory queryHistory hU hW (k r)
        (queryHistory i r h)).isCPTNIFamily) b).summable_apply Γ)
    simp only [LinearMap.comp_apply] at summable
    rw [MatrixMap.map_tsum _ summable]
    exact tsum_congr fun r => (ih r _ _).trans
      (congrArg _ (project_ctrl_step σ hU hW h i E e r flag Γ))

private noncomputable def historyDist (x : QuantumComp L spec Z A) (h : H)
    (Γ : Matrix (A × (D × Bool)) (A × (D × Bool)) ℂ) :=
  (ctrlRun I localHistory queryHistory hU hW x h).branchWeight
    (fun _ => branchDist) Γ

private theorem rpow_inv_two_historyDist_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {Γ : Matrix (A × (D × Bool)) (A × (D × Bool)) ℂ} (hΓ : Γ.PosSemidef) :
    historyDist I localHistory queryHistory hU hW x h Γ ^ (2⁻¹ : ℝ) ≤
      branchDist Γ ^ (2⁻¹ : ℝ) +
        ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) x h
          (MatrixMap.conj (sel A false) Γ) n ^ (2⁻¹ : ℝ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    have run : ctrlRun I localHistory queryHistory hU hW (QuantumComp.pure y) h =
        DSubInstrument.ret (fun b : H × (Σ u, Z u) => b.2.1 × (D × Bool)) (h, ⟨A, y⟩) :=
      QuantumComp.runWithHistory_pure_eq ..
    rw [historyDist, run, DSubInstrument.branchWeight_ret _ _ (fun _ => branchDist_zero)]
    exact le_self_add
  | primBind B o k ih =>
    have hinit := hΓ.mul_mul_conjTranspose_same (sel B false)
    unfold historyDist ctrlRun
    rw [QuantumComp.runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun _ _ => branchDist_tsum) hΓ]
    have hp b := ((I o).frame (D × Bool)).posSemidef_branch_apply b hΓ
    refine (rpow_inv_two_tsum_le_of_le_add_tsum (fun b => ih b _ (hp b))).trans ?_
    refine add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) (le_of_eq ?_)
    · calc
        _ = ∑' b, ENNReal.ofReal
            (((I o).frame D).branch b (MatrixMap.conj (seld B) Γ)).trace.re :=
          tsum_congr fun b => branchDist_amplify ((I o).branch b) Γ
        _ ≤ _ := ((I o).frame D).isCPTNIFamily.tsum_ofReal_trace_re_le
          (hΓ.mul_mul_conjTranspose_same _)
    · refine tsum_congr fun n => congrArg (· ^ (2⁻¹ : ℝ)) ?_
      rw [rankKrausWeight_primBind I select localHistory queryHistory σ
        (fun h i r => U h i r - W h i r) o k h
        (ρ := MatrixMap.conj (sel B false) Γ) hinit n]
      refine tsum_congr fun b => ?_
      exact congrArg (fun ρ => rankKrausWeight I select localHistory queryHistory σ
        (s₀ := s₀) _ (k b) (localHistory o b h) ρ n)
        (conj_sel_amplify ((I o).branch b) false Γ)
  | queryBind B i E e k ih =>
    have hinit := hΓ.mul_mul_conjTranspose_same (sel B false)
    have hstep r := ((ctrlAt hU hW h).queryStep i E e).posSemidef_branch_apply r hΓ
    have hlocal := tsum_dist_queryStep_le (zeroState _) (hU h) (hW h) i E e hΓ
    unfold historyDist ctrlRun
    rw [QuantumComp.runWithHistory_queryBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun _ _ => branchDist_tsum) hΓ]
    refine (rpow_inv_two_tsum_le_of_le_add_tsum (fun r => ih r _ (hstep r))).trans ?_
    have cost (n : ℕ) :
        rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) (QuantumComp.queryBind i E e k) h
          (MatrixMap.conj (sel B false) Γ) n =
        if select i && n == 0 then krausWeight (fun j r => U h j r - W h j r)
          i (callInput e D (MatrixMap.conj (sel B false) Γ))
        else ∑' r, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) (k r) (queryHistory i r h)
          (MatrixMap.conj (sel (QReg.of (spec.Out i × E)) false)
            (((ctrlAt hU hW h).queryStep i E e).branch r Γ)) (n - (select i).toNat) := by
      rw [rankKrausWeight_queryBind I select localHistory queryHistory σ
        (fun h i r => U h i r - W h i r) i E e k h
        (ρ := MatrixMap.conj (sel B false) Γ) hinit n]
      split
      · rfl
      · exact tsum_congr fun r => congrArg (fun ρ => rankKrausWeight I select localHistory
          queryHistory σ (s₀ := s₀) _ (k r) (queryHistory i r h) ρ (n - (select i).toNat))
          (project_ctrl_step σ hU hW h i E e r false Γ).symm
    simp only [cost]
    cases hs : select i with
    | false =>
      simp only [Bool.false_and, Bool.toNat_false, Nat.sub_zero]
      have hz : krausWeight (fun j r => U h j r - W h j r) i
          (callInput e D (MatrixMap.conj (sel B false) Γ)) = 0 := by
        simp [krausWeight, fun r => common h i r hs]
      rw [hz, ENNReal.zero_rpow_of_pos (by norm_num), add_zero] at hlocal
      exact add_le_add hlocal le_rfl
    | true =>
      simp only [Bool.true_and, Bool.toNat_true]
      conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable, ← add_assoc]
      simp only [beq_self_eq_true, ite_true, Nat.succ_ne_zero, beq_iff_eq, ite_false,
        Nat.add_sub_cancel]
      exact add_le_add hlocal le_rfl

/-- Squared disagreement on a terminal history and output. The controlled run starts
with the same input in both branches. This family is independent of the terminal
measurement and the choice of selected query ports. -/
noncomputable def historyLeafError (x : QuantumComp L spec Z A) (h : H)
    (ρ : Matrix (A × D) (A × D) ℂ) (b : H × (Σ B, Z B)) : ℝ≥0∞ :=
  let Γ := MatrixMap.conj ((sel (D := D) A false)ᴴ + (sel A true)ᴴ) ρ
  branchDist ((ctrlRun I localHistory queryHistory hU hW x h).branch b Γ)

include hU hW in
/-- Both directions of the root-mass comparison for any terminal contraction
use the same leaf error. This step makes no assumptions about which ports differ. -/
theorem historyLeafError_contraction
    (x : QuantumComp L spec Z A) (h : H)
    {Y : (H × (Σ u, Z u)) → Type*} [∀ b, Fintype (Y b)]
    (O : ∀ b, Matrix (Y b) (b.2.1 × D) ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
      ENNReal.ofReal (MatrixMap.conj (O b)
        ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ)).trace.re
    let d := historyLeafError I localHistory queryHistory hU hW x h ρ
    (∀ b, (mass s₀ b) ^ (2⁻¹ : ℝ) ≤ (mass s₁ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
    (∀ b, (mass s₁ b) ^ (2⁻¹ : ℝ) ≤ (mass s₀ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) := by
  intro mass d
  let Γ := MatrixMap.conj ((sel (D := D) A false)ᴴ + (sel A true)ᴴ) ρ
  have hΓ : Γ.PosSemidef := hρ.mul_mul_conjTranspose_same _
  have project (b : H × (Σ u, Z u)) (flag : Bool) :
      MatrixMap.conj (sel b.2.1 flag)
        ((ctrlRun I localHistory queryHistory hU hW x h).branch b Γ) =
        (runWithRuntimeHistory I localHistory queryHistory σ
        (match flag with | false => s₀ | true => s₁) x h).branch b ρ := by
    rw [project_ctrl_run I localHistory queryHistory σ hU hW x h b flag]
    simp only [Γ, conj_sel_conj_add]
  constructor
  · intro b
    dsimp only [mass]
    rw [← project b true, ← project b false]
    exact ofReal_trace_conj_sel_false_rpow_le (O b) (contract b)
      ((ctrlRun I localHistory queryHistory hU hW x h).posSemidef_branch_apply b hΓ)
  · intro b
    dsimp only [mass]
    rw [← project b true, ← project b false]
    exact ofReal_trace_conj_sel_true_rpow_le (O b) (contract b)
      ((ctrlRun I localHistory queryHistory hU hW x h).posSemidef_branch_apply b hΓ)

include hU hW in
/-- The sum of the explicit leaf errors is controlled by the selected reference ranks. -/
theorem rpow_inv_two_tsum_historyLeafError_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    (∑' b, historyLeafError I localHistory queryHistory hU hW x h ρ b) ^ (2⁻¹ : ℝ) ≤
      ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  let Γ := MatrixMap.conj ((sel (D := D) A false)ᴴ + (sel A true)ᴴ) ρ
  have hΓ : Γ.PosSemidef := hρ.mul_mul_conjTranspose_same _
  have dist := rpow_inv_two_historyDist_le I select localHistory queryHistory σ hU hW
    common x h hΓ
  rw [historyDist, DSubInstrument.branchWeight_eq_tsum] at dist
  refine dist.trans_eq ?_
  dsimp only [Γ]
  rw [branchDist, conj_seld_conj_add, conj_sel_conj_add]
  simp

include hU hW in
/-- For any terminal contraction on each leaf, a single family of squared errors
controls both directions of the square-root comparison. The total error uses
only the selected ranks of the reference run. -/
theorem historyLeafChord_contraction
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {Y : (H × (Σ u, Z u)) → Type*} [∀ b, Fintype (Y b)]
    (O : ∀ b, Matrix (Y b) (b.2.1 × D) ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
      ENNReal.ofReal (MatrixMap.conj (O b)
        ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ)).trace.re
    ∃ d : H × (Σ B, Z B) → ℝ≥0∞,
      (∀ b, (mass s₀ b) ^ (2⁻¹ : ℝ) ≤ (mass s₁ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∀ b, (mass s₁ b) ^ (2⁻¹ : ℝ) ≤ (mass s₀ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∑' b, d b) ^ (2⁻¹ : ℝ) ≤
        ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  intro mass
  have dir := historyLeafError_contraction I localHistory queryHistory σ hU hW x h O contract hρ
  exact ⟨historyLeafError I localHistory queryHistory hU hW x h ρ, dir.1, dir.2,
    rpow_inv_two_tsum_historyLeafError_le I select localHistory queryHistory σ hU hW
      common x h hρ⟩

include hU hW in
/-- One family of leaf errors bounds both root masses and pays the rank cost once. -/
theorem historyLeafChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
      ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
    ∃ d : H × (Σ B, Z B) → ℝ≥0∞,
      (∀ b, (mass s₀ b) ^ (2⁻¹ : ℝ) ≤ (mass s₁ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∀ b, (mass s₁ b) ^ (2⁻¹ : ℝ) ≤ (mass s₀ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∑' b, d b) ^ (2⁻¹ : ℝ) ≤
        ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  simpa only [MatrixMap.conj_one, LinearMap.id_apply] using
    historyLeafChord_contraction I select localHistory queryHistory σ hU hW common x h
      (Y := fun b => b.2.1 × D) (fun _ => 1) (by intro b; simp [Matrix.PosSemidef.zero]) hρ

include hU hW in
/-- Assume the Kraus operators U and W agree on unselected calls. Fix a common terminal
contraction and a positive semidefinite input. The modified root weight exceeds the reference
root weight by at most the sum of √wₙ. Each wₙ is the Kraus weight of U − W at selected rank n
in the reference run. -/
theorem rpow_inv_two_trace_historyRun_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {Y : (H × (Σ u, Z u)) → Type*} [∀ b, Fintype (Y b)]
    (O : ∀ b, Matrix (Y b) (b.2.1 × D) ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    (∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
      ((runWithRuntimeHistory I localHistory queryHistory σ s₁ x h).branch b ρ)).trace.re
      ) ^ (2⁻¹ : ℝ) ≤
      (∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
        ((runWithRuntimeHistory I localHistory queryHistory σ s₀ x h).branch b ρ)).trace.re
        ) ^ (2⁻¹ : ℝ) +
      ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  obtain ⟨d, _, hd, hsum⟩ :=
    historyLeafChord_contraction I select localHistory queryHistory σ hU hW common x h O contract hρ
  exact (rpow_inv_two_tsum_le_of_le_add hd).trans (add_le_add le_rfl hsum)

end QuantumRuntime

end Quantum
