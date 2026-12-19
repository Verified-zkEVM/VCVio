/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.CheckedRun

/-!
# Correctness of the extraction challenger

A successful branch fixes a prescription for the selected rounds. The log budget bounds
the loss from checked reads. Apply the extraction comparison to the shape-dependent challenger
to obtain the stated extraction error.
-/

public section

section

open Quantum Matrix OracleSpec MerkleTreeHashing

namespace SharedMerkle.Localized

variable {X Y LeafRole Msg : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)

/-- Either some selected round fails to parse, giving a zero projector, or all
its checks together are one prescription with the sum of the round log lengths. -/
theorem shaped_pass_log (W : Finset (Fin k)) (σ : Fin k → RoundShape dmax)
    (cm : Fin k → RoundCm Msg Y plainLen)
    (ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg) (pf : ∀ i, RoundPf Y (σ i)) :
    let P := diagonal (fun D : Database X Y =>
      if ∀ i ∈ W, roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true
      then (1 : ℂ) else 0)
    P = 0 ∨ ∃ L : QueryLog (X →ₒ Y), P = checkProjector Y L ∧
      L.length = ∑ i ∈ W, ((roundPairs enc role i (σ i) (cm i) (ans i) (pf i)).getD []).length := by
  dsimp only
  let logs := fun i => roundPairs enc role i (σ i) (cm i) (ans i) (pf i)
  by_cases hall : ∀ i ∈ W, (logs i).isSome
  · let L : QueryLog (X →ₒ Y) := (List.finRange k).flatMap fun i =>
      if i ∈ W then (logs i).getD [] else []
    have hmem : ∀ p, p ∈ L ↔ ∃ i ∈ W, p ∈ (logs i).getD [] := by
      intro p
      simp only [L, List.mem_flatMap, List.mem_finRange, true_and]
      refine exists_congr fun i => ?_
      split_ifs with h <;> simp [h]
    have hc (D : Database X Y) (i : Fin k) (hi : i ∈ W) :
        roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true ↔
          ∀ p ∈ (logs i).getD [], D p.1 = some p.2 := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hall i hi)
      unfold logs at hl ⊢
      simp [table_log, hl, QueryLog.agreesWith_eq_true_iff]
    refine Or.inr ⟨L, ?_, ?_⟩
    · rw [checkProjector]
      congr 1
      funext D
      have key : (∀ i ∈ W, roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true) ↔
          ∀ p ∈ L, D p.1 = some p.2 := by
        refine ⟨fun h p hp => ?_, fun h i hi => (hc D i hi).mpr fun p hp => ?_⟩
        · obtain ⟨i, hi, hp'⟩ := (hmem p).mp hp
          exact (hc D i hi).mp (h i hi) p hp'
        · exact h p ((hmem p).mpr ⟨i, hi, hp⟩)
      simp only [key]
    · simp only [L, List.length_flatMap, ← Fin.sum_univ_def, apply_ite List.length,
        List.length_nil, Finset.sum_ite_mem, Finset.univ_inter, logs]
  · simp only [not_forall] at hall
    obtain ⟨i, hi, hn⟩ := hall
    have hn' := Option.not_isSome_iff_eq_none.mp hn
    unfold logs at hn'
    left
    rw [← diagonal_zero]
    congr 1
    funext D
    refine ite_eq_right_iff.mpr fun h => ?_
    have := h i hi
    simp [table_log, hn'] at this

variable [AddCommGroup Y]

/-- Exact shared-table overlap for generated openings. The exponent charges at
most one full tree per selected round, irrespective of the length of its plain part. -/
theorem exists_le_shaped_pass (n : ℕ) (W : Finset (Fin k)) (hW : W.card ≤ n)
    (σ : Fin k → RoundShape dmax) (cm : Fin k → RoundCm Msg Y plainLen)
    (ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg) (td : ∀ i, RoundTd Y (σ i)) :
    let pf := fun i => (roundSchemeAt enc role i (σ i)).opening (ans i).dom (td i)
    let P := diagonal (fun D : Database X Y =>
      if ∀ i ∈ W, roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true
      then (1 : ℂ) else 0)
    ∃ a : ℝ, (1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * n * (2 * 2 ^ dmax - 1)) ≤ a ∧
      P * (compressAll X Y * P * compressAll X Y) * P = (a : ℂ) • P := by
  intro pf P
  rcases shaped_pass_log enc role W σ cm ans pf with hP | ⟨L, hP, hlen⟩
  · exact ⟨_, le_rfl, by simp [P, hP]⟩
  have hcells : (loggedCells L).card ≤ n * (2 * 2 ^ dmax - 1) := by
    refine (card_loggedCells_le_length L).trans ?_
    rw [hlen]
    calc
      _ ≤ ∑ _i ∈ W, (2 * 2 ^ dmax - 1 : ℕ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases h : roundPairs enc role i (σ i) (cm i) (ans i) (pf i) with
        | none => simp
        | some l => exact generated_budget enc role i (σ i) (cm i) (ans i) (td i) l h
      _ = W.card * (2 * 2 ^ dmax - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hW
  have hN : (0 : ℝ) ≤ 1 - (Fintype.card Y : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hN1 : 1 - (Fintype.card Y : ℝ)⁻¹ ≤ 1 :=
    sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨(1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * (loggedCells L).card),
    pow_le_pow_of_le_one hN hN1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hcells), ?_⟩
  change P = checkProjector Y L at hP
  rw [hP, ← compressedCheckProjector,
    checkProjector_mul_compressedCheckProjector_mul_checkProjector]
  push_cast
  rfl

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing Matrix
open scoped ENNReal Kronecker

namespace SharedMerkle.Localized
universe v w u

theorem piPure {spec : QuantumOracleSpec.{v, w}} (B : QReg) {k : ℕ}
    {β : Fin k → Type u} (f : ∀ i, β i) :
    QComp.pi (spec := spec) (B := B) (fun i => QuantumComp₂.pure (f i)) =
      QuantumComp₂.pure f := by
  induction k with
  | zero =>
    rw [QComp.pi_zero]
    congr 1
    funext i
    exact i.elim0
  | succ k ih =>
    rw [QComp.pi_succ, QuantumComp₂.pure_bind, ih, QuantumComp₂.pure_bind]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

omit [Fintype X] [Fintype Msg] in
theorem roundTuple {spec : QuantumOracleSpec.{v, w}} (B : QReg) (σ : Fin k → RoundShape dmax)
    (ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg)
    (td : ∀ i, RoundTd Y (σ i)) :
    (QComp.pi fun i : Fin k => shapedOpenAt (spec := spec)
      (roundShapedFamily k plainLen dmax enc role) B i (σ i) (ans i).dom (td i)) =
    QuantumComp₂.pure (fun i => (roundSchemeAt enc role i (σ i)).opening
      (ans i).dom (td i)) :=
  piPure B _

theorem support_projector (hk : 1 ≤ k) (cm : Fin k → RoundCm Msg Y plainLen)
    (W : Finset (Fin k))
    (tdm : TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role))
      (SharedTpIC.full hk cm).1) :
    (diagonal fun D : Database X Y =>
      if ∀ i ∈ W, roundCheckOn enc role i (tdm i).1 D (cm i) (tdm i).2.1
        ((roundSchemeAt enc role i (tdm i).1).opening (tdm i).2.1.dom (tdm i).2.2)
        = true then (1 : ℂ) else 0) *
    (diagonal fun D : Database X Y =>
      if (multiExtract enc role rule).extract (SharedTpIC.full hk cm) D = tdm
      then 1 else 0) =
    (diagonal fun D : Database X Y =>
      if (multiExtract enc role rule).extract (SharedTpIC.full hk cm) D = tdm
      then 1 else 0) := by
  rw [Matrix.diagonal_ite_mul_diagonal_ite]
  congr 1
  funext D
  by_cases h : (multiExtract enc role rule).extract (SharedTpIC.full hk cm) D = tdm
  · refine (ite_eq_left_iff.mpr fun hn => absurd ⟨fun i _ => ?_, h⟩ hn).trans
      (ite_eq_left_iff.mpr fun hn => absurd h hn).symm
    subst tdm
    exact extract_valid enc role rule (SharedTpIC.full hk cm) D i
  · simp [h]

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing Matrix
open scoped ENNReal Kronecker ComplexOrder
universe v w
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)

local notation "family" => roundShapedFamily k plainLen dmax enc role

local notation "sharedRuntime" =>
  SharedVCOracle.mixedExtractRuntime (sharedCompressedVCOracle X Y)
    (multiExtract enc role rule) code

theorem checks_correct (hk : 1 ≤ k) (n : ℕ)
    (c : SharedExtractClaim k (RoundCm Msg Y plainLen)) {B : QReg}
    (tdm : TpDLen k (ShapedDm family) (SharedTpIC.full hk c.cm).1)
    (ρ : SubState (B × (sharedRuntime).D))
    (hρ : MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : Database X Y =>
      if (multiExtract enc role rule).extract (SharedTpIC.full hk c.cm) D = tdm then 1 else 0)
      ρ.matrix = ρ.matrix) :
    ((sharedRuntime).run₂ .instruments
      ((QComp.allIn c.W fun i => shapedCheckAt (Z := Z) family B i (tdm i).1 (c.cm i)
        (tdm i).2.1 ((roundSchemeAt enc role i (tdm i).1).opening (tdm i).2.1.dom
          (tdm i).2.2)).bind fun b => QuantumComp₂.pure
            (!b && decide (c.W.card ≤ n)))).outcomeMeasure
        ρ {true} ≤
      ENNReal.ofReal (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * n * (2 * 2 ^ dmax - 1))) *
        ENNReal.ofReal ρ.matrix.trace.re := by
  rw [QuantumRuntime.run₂_bind, DSubInstrument.outcomeMeasure_apply_singleton,
    DSubInstrument.branch_bind_apply_univ, Fintype.sum_bool]
  simp only [QuantumRuntime.run₂_pure, Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and]
  rw [SubInstrument.branch_pure_of_ne (by decide : true ≠ false), LinearMap.zero_comp, zero_add]
  by_cases hW : c.W.card ≤ n
  · simp only [hW, decide_true, SubInstrument.branch_pure_self, LinearMap.id_comp]
    have hN : (0 : ℝ) ≤ 1 - (Fintype.card Y : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
    have hN1 : 1 - (Fintype.card Y : ℝ)⁻¹ ≤ 1 :=
      sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    let σ : Fin k → RoundShape dmax := fun i => (tdm i).1
    let ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg := fun i => (tdm i).2.1
    let td : ∀ i, RoundTd Y (σ i) := fun i => (tdm i).2.2
    let pf := fun i => (roundSchemeAt enc role i (σ i)).opening (ans i).dom (td i)
    have hloss := QuantumRuntime.lossless_run₂ (sharedRuntime) .instruments
      (lossless_shaped_batch (Z := Z) enc role B c.W σ c.cm ans pf)
      (SharedMeasurement.lossless_mixedExtractRuntime_step _ _ _)
    have hsum := SubInstrument.trace_re_branch_add_of_lossless hloss ρ.matrix
    obtain ⟨a, ha0, ha⟩ := exists_le_shaped_pass enc role n c.W hW σ c.cm ans td
    have hPQ := support_projector enc role rule hk c.cm c.W tdm
    have htrue : a * ρ.matrix.trace.re ≤
        (((sharedRuntime).run₂ .instruments (QComp.allIn c.W fun i =>
          shapedCheckAt (Z := Z) family B i (σ i) (c.cm i) (ans i) (pf i))).branch true
          ρ.matrix).trace.re := by
      rw [branch_shaped_batch enc role (multiExtract enc role rule) code B c.W σ c.cm ans pf]
      exact le_of_eq (MatrixMap.trace_re_conj_one_kronecker_eq_of_conj
        (conjTranspose_compressAll X Y) (compressAll_mul_self X Y)
        (Matrix.conjTranspose_diagonal_ite _) (Matrix.diagonal_ite_mul_self _) ha hPQ
        ρ.posSemidef.isHermitian hρ)
    have hmono := mul_le_mul_of_nonneg_right ha0 ρ.trace_re_nonneg
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_one₀ hN hN1))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_mul, one_mul, le_sub_iff_add_le']
    exact (add_le_add (hmono.trans htrue) le_rfl).trans_eq hsum
  · rw [decide_eq_false hW, SubInstrument.branch_pure_of_ne (by decide), LinearMap.zero_comp,
      LinearMap.zero_apply, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]
    exact zero_le

theorem challenger_correct (hk : 1 ≤ k) (n : ℕ)
    (c : SharedExtractClaim k (RoundCm Msg Y plainLen)) {B : QReg}
    (ρ : SubState (B × (sharedRuntime).D)) :
    ((sharedRuntime).run₂ .instruments
      (shapedExtractChallenger family code hk n c B)).outcomeMeasure ρ {true} ≤
      ENNReal.ofReal (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * n * (2 * 2 ^ dmax - 1))) *
        ENNReal.ofReal ρ.matrix.trace.re := by
  unfold shapedExtractChallenger
  erw [QuantumRuntime.run₂_bind]
  refine SubInstrument.outcomeMeasure_bind_le _ _ _ (measurableSet_singleton _) fun o => ?_
  cases o with
  | none =>
    rw [QuantumRuntime.run₂_pure, DSubInstrument.outcomeMeasure_ret]
    simp
  | some tdm =>
    dsimp only
    erw [roundTuple enc role B (fun i => (tdm i).1) (fun i => (tdm i).2.1)
      (fun i => (tdm i).2.2), QuantumComp₂.pure_bind]
    exact checks_correct enc role rule code hk n c tdm _
      (SharedMeasurement.post_supported (sharedCompressedVCOracle X Y)
        (multiExtract enc role rule) code B (SharedTpIC.full hk c.cm) tdm ρ)

/-- P3 actually works before the localizeIV, with no bound on the number of active trees. -/
theorem shaped_correct (kc : ℕ) :
    ShapedExtractionCorrect.{v, w} family (sharedCompressedVCOracle X Y)
      (multiExtract enc role rule) code (sharedMerkleErrors (Fintype.card Y) kc dmax).extract := by
  intro hk t n wVC wME A W x claim ρ _ _ _ _
  simp only [sharedMerkleErrors, SaltedMerkle.extractErrorBound, Fintype.card_fin]
  exact outcomeLawWith_experiment_true_le _ (QuantumComp.liftOrdinary x) _ ρ fun u y σ =>
    challenger_correct enc role rule code hk n (claim u y) σ

end SharedMerkle.Localized

end
