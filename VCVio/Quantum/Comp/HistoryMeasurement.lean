/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryChord
public import VCVio.Quantum.Comp.HistoryEffectHybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import all VCVio.Quantum.Comp.HistoryChord
import all VCVio.Quantum.Comp.HistoryHybrid
import QuantumFoundations.MatrixMap.Comparison
import VCVio.Quantum.Foundations.Hybrid

/-!
# Measurements on terminal histories

A terminal subinstrument can depend on the entire leaf. Apply it to the two
branches of the controlled execution and to their difference. The latter
allocates the leaf error among measurement outcomes. The sum of these
allocations is bounded by the original leaf error even for a lossy measurement.
A stop before a query retains its input as a distinct measurable leaf.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- Stopping adds a terminal outcome and preserves losslessness of local operations. -/
theorem QuantumComp.Lossless.stopBeforeQuery {I : L.Interp} {x : QuantumComp L spec Z A}
    (hx : x.Lossless I) (stop : spec.Port → H → Bool) (h : H) :
    (x.stopBeforeQuery localHistory queryHistory stop h).Lossless I := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure => simp
  | primBind A o k ih =>
    rw [QuantumComp.stopBeforeQuery_primBind, QuantumComp.lossless_primBind_iff]
    rw [QuantumComp.lossless_primBind_iff] at hx
    exact ⟨hx.1, fun b => ih b (hx.2 b) _⟩
  | queryBind A i E e k ih =>
    rw [QuantumComp.stopBeforeQuery_queryBind]
    split
    · simp
    · rw [QuantumComp.lossless_queryBind_iff] at hx ⊢
      exact fun r => ih r (hx r) _

namespace QuantumRuntime

open Hybrid

variable (σ : SubState D)
  {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
  (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))
  {Y : H × (Σ B, Z B) → Type*} [∀ b, Fintype (Y b)] {R : Type*}
  (M : ∀ b : H × (Σ B, Z B), SubInstrument (b.2.1 × D) (Y b) R)

/-- Terminal joint mass of the classical leaf and a measurement outcome. -/
@[expose] noncomputable def measuredHistoryMass
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ)
    (p : (H × (Σ B, Z B)) × R) : ℝ≥0∞ :=
  ENNReal.ofReal ((M p.1).branch p.2
    ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch p.1 ρ)).trace.re

include hU hW in
/-- A common family of errors bounds both root-mass differences at every measured leaf. Its
squared norm is bounded by the squared sum of the selected reference rank square roots. -/
theorem measuredHistoryChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    let mass := fun s => measuredHistoryMass I localHistory queryHistory σ M s x h ρ
    ∃ d : (H × (Σ B, Z B)) × R → ℝ≥0∞,
      (∀ p, mass s₀ p ^ (2⁻¹ : ℝ) ≤ mass s₁ p ^ (2⁻¹ : ℝ) + d p ^ (2⁻¹ : ℝ)) ∧
      (∀ p, mass s₁ p ^ (2⁻¹ : ℝ) ≤ mass s₀ p ^ (2⁻¹ : ℝ) + d p ^ (2⁻¹ : ℝ)) ∧
      (∑' p, d p) ^ (2⁻¹ : ℝ) ≤
        ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  classical
  intro mass
  let Γ := MatrixMap.conj ((sel (D := D) A false)ᴴ + (sel A true)ᴴ) ρ
  let T := ctrlRun I localHistory queryHistory hU hW x h
  have hΓ : Γ.PosSemidef := hp.mul_mul_conjTranspose_same _
  let d := fun p : (H × (Σ B, Z B)) × R =>
    ENNReal.ofReal ((M p.1).branch p.2
      (MatrixMap.conj (seld p.1.2.1) (T.branch p.1 Γ))).trace.re
  have project (b : H × (Σ B, Z B)) (flag : Bool) :
      MatrixMap.conj (sel b.2.1 flag) (T.branch b Γ) =
        (runWithRuntimeHistory I localHistory queryHistory σ
        (match flag with | false => s₀ | true => s₁) x h).branch b ρ := by
    unfold T
    rw [project_ctrl_run I localHistory queryHistory σ hU hW x h b flag]
    simp only [Γ, conj_sel_conj_add]
    cases flag <;> rfl
  have ht (b : H × (Σ B, Z B)) (r : R) : ((M b).branch r).IsTNI := by
    simpa using (M b).isTNI_sum {r}
  refine ⟨d, ?_, ?_, ?_⟩
  · rintro ⟨b, r⟩
    dsimp only [mass, measuredHistoryMass, d]
    rw [← project b false, ← project b true]
    have hh := ((M b).isCP_branch r).finish_triangle (ht b r)
      (T.posSemidef_branch_apply b hΓ) (sel b.2.1 true) (seld b.2.1)
    rwa [show sel (D := D) b.2.1 true + seld b.2.1 = sel b.2.1 false by rw [seld_eq]; abel] at hh
  · rintro ⟨b, r⟩
    dsimp only [mass, measuredHistoryMass, d]
    rw [← project b false, ← project b true]
    have hh := ((M b).isCP_branch r).finish_triangle (ht b r)
      (T.posSemidef_branch_apply b hΓ) (sel b.2.1 false) (-seld b.2.1)
    rw [show sel (D := D) b.2.1 false + -seld b.2.1 = sel b.2.1 true by rw [seld_eq]; abel] at hh
    simpa only [MatrixMap.conj_apply, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg] using hh
  · refine le_trans ?_ (rpow_inv_two_tsum_historyLeafError_le I select localHistory queryHistory σ
      hU hW common x h hp)
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [(CompleteLattice.summable (f := d)).tsum_prod' (fun _ => CompleteLattice.summable)]
    exact tsum_le_tsum fun b => (M b).isCPTNIFamily.tsum_ofReal_trace_re_le
      ((MatrixMap.isCP_conj (seld b.2.1)).posSemidef (T.posSemidef_branch_apply b hΓ))

include hU hW in
/-- A binary decision made after a terminal measurement has a single squared
error budget for acceptance and rejection, including subnormalized runs. -/
theorem measuredBinaryChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef)
    (report : (H × (Σ B, Z B)) × R → Bool) :
    let root := fun s i =>
      bitMass report (measuredHistoryMass I localHistory queryHistory σ M s x h ρ) i ^ (2⁻¹ : ℝ)
    let gap := fun i => max (root s₀ i - root s₁ i) (root s₁ i - root s₀ i)
    gap false ^ 2 + gap true ^ 2 ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 := by
  obtain ⟨d, h₀, h₁, hd⟩ := measuredHistoryChord I select localHistory queryHistory σ
    hU hW M common x h hp
  refine (binaryChord report _ _ d h₀ h₁).trans ?_
  calc ∑' b, d b = ((∑' b, d b) ^ (2⁻¹ : ℝ)) ^ 2 := by
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
    _ ≤ _ := pow_le_pow_left' hd 2

/-- Complete a square contraction to a binary measurement. Only its rejecting
branch uses a factorization of the residual positive operator. -/
theorem exists_binary_measurement {B : Type*} [Fintype B] [DecidableEq B]
    (K : Matrix B B ℂ) (hc : (1 - Kᴴ * K).PosSemidef) :
    ∃ m : SubInstrument B B Bool, m.Lossless ∧ m.branch true = MatrixMap.conj K := by
  open scoped MatrixOrder in
  obtain ⟨J, hJ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  rw [star_eq_conjTranspose] at hJ
  let F : Bool → Matrix B B ℂ := fun i => if i then K else J
  have hf : ∑ i, (F i)ᴴ * F i = 1 := by
    simp only [Fintype.sum_bool, F, Bool.false_eq_true, ↓reduceIte, ← hJ]
    abel
  exact ⟨SubInstrument.ofKraus F hf, DSubInstrument.lossless_ofKraus _ hf, rfl⟩

/-- The accepting measurement outcome has exactly the effect mass used by
the one-sided history comparison. -/
theorem measuredHistoryMass_true_eq
    (m : ∀ b : H × (Σ B, Z B), SubInstrument (b.2.1 × D) (b.2.1 × D) Bool)
    (O : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ)
    (hm : ∀ b, (m b).branch true = MatrixMap.conj (O b))
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    bitMass Prod.snd (measuredHistoryMass I localHistory queryHistory σ m s x h ρ) true =
      QuantumComp.historyEffectMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) O x h ρ := by
  rw [historyEffectMass_runtime_eq_tsum, bitMass, tsum_prod']
  exact tsum_congr fun b => by
    simp [tsum_fintype, measuredHistoryMass, hm]

/-- Summing both outcomes of a complete terminal measurement recovers exactly
the surviving trace, even when earlier steps have lost probability. -/
theorem measuredHistoryMass_add
    (m : ∀ b : H × (Σ B, Z B), SubInstrument (b.2.1 × D) (b.2.1 × D) Bool)
    (hm : ∀ b, (m b).Lossless)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hp : ρ.PosSemidef) :
    let mass := measuredHistoryMass I localHistory queryHistory σ m s x h ρ
    bitMass Prod.snd mass false + bitMass Prod.snd mass true =
      ∑' b, ENNReal.ofReal
        ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re := by
  intro mass
  rw [bitMass, bitMass, ← tsum_add, tsum_prod']
  refine tsum_congr fun b => ?_
  let run := runWithRuntimeHistory I localHistory queryHistory σ s x h
  have hb := run.posSemidef_branch_apply b hp
  have eq : ∑' r, ENNReal.ofReal ((m b).branch r (run.branch b ρ)).trace.re =
      ENNReal.ofReal (run.branch b ρ).trace.re := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => (m b).trace_re_branch_apply_nonneg r hb)
      ((m b).isCPTNIFamily.summable_trace_re_apply hb),
      ← (m b).isCPTNIFamily.re_tsum_trace_apply, (hm b).tsum_trace_eq]
  refine Eq.trans (tsum_congr fun r => ?_) eq
  cases r <;> simp [mass, measuredHistoryMass, run]

/-- Root gap between subprobabilities, without a finiteness assumption. -/
@[expose] noncomputable def rootGap (p q : ℝ≥0∞) : ℝ≥0∞ :=
  max (p ^ (2⁻¹ : ℝ) - q ^ (2⁻¹ : ℝ)) (q ^ (2⁻¹ : ℝ) - p ^ (2⁻¹ : ℝ))

include hU hW in
/-- Assume only port `i` is selected and the program calls it at most `q` times. The squared root
gaps for acceptance and rejection sum to at most `q` times the sum of the reference Kraus
weights. These two outcomes exhaust the surviving trace of each run. -/
theorem historyEffectChord_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (O : ∀ b : H × (Σ B, Z B), Matrix (b.2.1 × D) (b.2.1 × D) ℂ)
    (hc : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef)
    (i : spec.Port) (hi : ∀ j, select j = true ↔ j = i) {q : ℕ}
    (bound : x.IsQueryBoundAt i q) :
    let accept := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
      QuantumComp.historyEffectMass localHistory queryHistory D
      (fun o _ => (I o).frame D)
      (fun j E e h => (QuantumRuntime.mk D σ (s h)).queryStep j E e) O x h ρ
    let total := fun s => ∑' b, ENNReal.ofReal
      ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re
    ∃ u v, u + accept s₀ = total s₀ ∧ v + accept s₁ = total s₁ ∧
      rootGap u v ^ 2 + rootGap (accept s₀) (accept s₁) ^ 2 ≤
        (q : ℝ≥0∞) * ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h j r => U h j r - W h j r) x h ρ n := by
  intro accept total
  choose m hm ht using fun b => exists_binary_measurement (O b) (hc b)
  let p := fun s => bitMass Prod.snd (measuredHistoryMass I localHistory queryHistory σ m s x h ρ)
  have yes (s) : p s true = accept s :=
    measuredHistoryMass_true_eq I localHistory queryHistory σ m O ht s x h ρ
  have eq (s) : p s false + accept s = total s := by
    rw [← yes]
    exact measuredHistoryMass_add I localHistory queryHistory σ m hm s x h hp
  refine ⟨_, _, eq s₀, eq s₁, ?_⟩
  rw [← yes, ← yes]
  refine le_trans (measuredBinaryChord I select localHistory queryHistory σ
    hU hW m common x h hp Prod.snd) ?_
  refine (pow_le_pow_left' (tsum_rpow_inv_two_le_of_cutoff _ q ?_) 2).trans_eq ?_
  · exact fun n hn => rankKrausWeight_eq_zero_of_queryBoundAt I select localHistory queryHistory
      σ i hi _ x h ρ bound hn
  · rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]

/-- Aggregating first can only decrease the squared root gap. Weights need
not sum to one, so the result also applies to restricted experiments. -/
theorem rootGap_mean_sq_le {K : Type*} (w p q : K → ℝ≥0∞) :
    rootGap (∑' k, w k * p k) (∑' k, w k * q k) ^ 2 ≤
      ∑' k, w k * rootGap (p k) (q k) ^ 2 := by
  let e := fun k => rootGap (p k) (q k) ^ 2
  have he (k) : e k ^ (2⁻¹ : ℝ) = rootGap (p k) (q k) := by
    unfold e
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ENNReal.rpow_rpow_inv two_ne_zero]
  have gap : rootGap (∑' k, w k * p k) (∑' k, w k * q k) ≤
      (∑' k, w k * e k) ^ (2⁻¹ : ℝ) := by
    apply max_le <;> rw [tsub_le_iff_right, add_comm]
    · apply rpow_inv_two_tsum_mul_le_of_le_add w p q e
      intro k
      rw [he, add_comm, ← tsub_le_iff_right]
      exact le_max_left _ _
    · apply rpow_inv_two_tsum_mul_le_of_le_add w q p e
      intro k
      rw [he, add_comm, ← tsub_le_iff_right]
      exact le_max_right _ _
  refine (pow_le_pow_left' gap 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]

/-- A reference can accept with mass `p`. Its accepting mass and its missing
mass both reduce the guaranteed rejecting mass. The curved bound applies
to the positive part of the increase in square-root acceptance. -/
theorem le_of_chord_with_reference {u v p r c loss : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hu' : u + p ≤ 1) (hv' : v + r ≤ 1)
    (survive : 1 ≤ u + p + loss)
    (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ c) :
    √r ≤ √p + √(min c (loss + p +
      (1 - (1 - min 1 (max 0 (c - (loss + p)) / 2)) ^ 2))) := by
  rcases le_total (√r) (√p) with h | h
  · exact h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hsmall : (√r - √p) ^ 2 ≤ r :=
    (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt hr)
  have bound := le_of_chord_loss (p := (√r - √p) ^ 2) (loss := loss + p)
    hu hv (by linarith) (by linarith) (by linarith) (by linarith)
    (show (√u - √v) ^ 2 + (√r - √p) ^ 2 ≤ c by nlinarith only [hd])
  have sq := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_sq (sub_nonneg.mpr h)] at sq
  linarith

/-- For finite masses, the square of the extended root gap equals the squared difference of their
real square roots. -/
theorem ofReal_rootGap_sq {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    ENNReal.ofReal ((√p.toReal - √q.toReal) ^ 2) = rootGap p q ^ 2 := by
  have eq (t : ℝ≥0∞) : √t.toReal = (t ^ (2⁻¹ : ℝ)).toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]
  rw [eq, eq, rootGap]
  exact ofReal_sub_toReal_sq (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hq)

end QuantumRuntime

end Quantum
