/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.RecordingGame

/-!
# Online security from joint label stability

The table and recording register share a budget. Each occupied key consumes one unit
before counting reachable entries. Sum these bounds over the adversary and compare the
result with the prescribed online error.
-/

public section

section

open Quantum Matrix OracleSpec MerkleTreeHashing
open scoped Matrix.Norms.L2Operator Kronecker ENNReal

namespace SharedMerkle.Localized
variable {k : ℕ} {X Y Cm Cell : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm]
  {Dm : Fin k → Type} [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  [Fintype Cell] [DecidableEq Cell] [UniformAnswerMeasure (X →ₒ Y)]
  (ME : SharedMultiExtractor k Cm Dm (Database X Y))

/-- A uniform instability bound for each possible set of occupied recording keys. -/
def SectorBudget (j : ℕ) (r : ℝ) :=
  ∀ keys : Finset (SharedTpIC k Cm), keys.card ≤ j →
    24 * (Database.instability (fun D => fun q : keys => ME.extract q.1 D)
      (j - keys.card + 1)).toReal ≤ r

theorem ordinary_sectors (bot : Cell) (j : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hi : SectorBudget ME j r) :
    ‖permutationDefect (SharedRecReg.swapEquiv ME) (compressedOracle X Y) *
      diagonal (fun a : (X × Y) × Database X Y × SharedRecReg k Cm Dm Cell =>
        if a.2.1.size + SharedRecReg.population bot a.2.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ r := by
  refine le_trans ?_ (le_of_eq (Real.sq_sqrt hr))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg r)).mpr
  apply SharedOnline.l2_opNorm_recordingDefect_le ME _ Database.size bot j
    (Real.sqrt r) (Real.sqrt_nonneg r) Database.empty
  intro keys
  by_cases h : keys.card ≤ j
  · have hb := (l2_opNorm_permutationDefect_source_sq_le
      (fun D => fun q : keys => ME.extract q.1 D) (j - keys.card)
      (SharedRecReg.swapEquiv (Cell := Cell)
        (SharedRecReg.restrictedExtractor ME keys Database.empty))).trans (hi keys h)
    have hcut (D : Database X Y) : D.size + keys.card ≤ j ↔ D.size ≤ j - keys.card := by omega
    simpa only [hcut] using (Real.le_sqrt (norm_nonneg _) hr).mpr hb
  · have hcut (D : Database X Y) : ¬ D.size + keys.card ≤ j := by omega
    simp only [hcut, ite_false, diagonal_zero, Matrix.mul_zero, norm_zero]
    exact Real.sqrt_nonneg r

theorem read_sectors (bot : Cell) (x : X) (j : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hi : SectorBudget ME j r) :
    ‖readPermutationDefect (SharedRecReg.swapEquiv ME) (checkedReadProjector x) *
      diagonal (fun a : Database X Y × SharedRecReg k Cm Dm Cell =>
        if a.1.size + SharedRecReg.population bot a.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ r := by
  refine le_trans ?_ (le_of_eq (Real.sq_sqrt hr))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg r)).mpr
  apply SharedOnline.l2_opNorm_readRecordingDefect_le ME _ Database.size bot j
    (Real.sqrt r) (Real.sqrt_nonneg r) Database.empty
  intro keys
  by_cases h : keys.card ≤ j
  · have hb := (l2_opNorm_fixedReadPermutationDefect_sq_le
      (fun D => fun q : keys => ME.extract q.1 D)
      (SharedRecReg.swapEquiv (Cell := Cell)
        (SharedRecReg.restrictedExtractor ME keys Database.empty)) x (j - keys.card)).trans
          (hi keys h)
    have hcut (D : Database X Y) : D.size + keys.card ≤ j ↔ D.size ≤ j - keys.card := by omega
    simpa only [hcut] using (Real.le_sqrt (norm_nonneg _) hr).mpr hb
  · have hcut (D : Database X Y) : ¬ D.size + keys.card ≤ j := by omega
    simp only [hcut, ite_false, diagonal_zero, Matrix.mul_zero, norm_zero]
    exact Real.sqrt_nonneg r

/-- A common upper bound on the per-step growth of the exception count. -/
def slope (kc : ℕ) := if kc = 0 then 0 else max kc 2

end SharedMerkle.Localized

namespace SharedMerkle.Localized
variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax kc : ℕ}
  [Finite X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [UniformAnswerMeasure (X →ₒ Y)]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

theorem sector_budget (hkc : Cap rule kc) (j : ℕ) :
    SectorBudget (multiExtract enc role (localizeIV enc rule)) j
      (24 * (slope kc : ℝ) * j / Fintype.card Y) := by
  intro keys h
  by_cases hz : kc = 0
  · subst kc
    let ME := multiExtract enc role (localizeIV enc rule)
    have hconst : (fun D : Database X Y => fun q : keys => ME.extract q.1 D) =
        (fun _ => fun q : keys => ME.extract q.1 Database.empty) := by
      funext D q
      exact zero_cap enc role rule hkc q.1 D
    rw [hconst, Database.instability_const]
    simp [slope]
  · have hi := (key_rate enc rule role hkc keys j h).trans (min_le_right _ _)
    have hr := ENNReal.toReal_mono (by finiteness) hi
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_mul] at hr
    rw [slope, ite_eq_right hz, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing
open scoped ENNReal

namespace SharedMerkle.Localized

/-- Query j has a joint budget of j populated table entries and occupied keys.
If a key is occupied, at least one unit goes to recording. -/
def weight (kc j : ℕ) : ℕ :=
  if kc = 0 then 0 else if kc = 1 then 2 * j - 1 else kc * j

private theorem sum_indices (t : ℕ) :
    ∑ j ∈ Finset.range t, j = t.choose 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ t 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

theorem weight_sum (kc t : ℕ) :
    ∑ j ∈ Finset.range t, weight kc j =
      if kc = 0 then 0 else if kc = 1 then (t - 1) ^ 2 else kc * t.choose 2 := by
  by_cases hz : kc = 0
  · simp [weight, hz]
  by_cases ho : kc = 1
  · subst kc
    simpa [weight, onlineStepWeight] using sum_onlineStepWeight t
  · simp only [weight, ite_eq_right hz, ite_eq_right ho]
    rw [← sum_indices t, Finset.mul_sum]

theorem weight_sum_le (kc t : ℕ) :
    ∑ j ∈ Finset.range t, weight kc j ≤ (kc + 2) * (t - 1) ^ 2 := by
  rw [← sum_onlineStepWeight t, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold weight onlineStepWeight
  split_ifs
  · exact Nat.zero_le _
  · simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (2 * j - 1) (show 1 ≤ kc + 2 by omega)
  · exact Nat.mul_le_mul (by omega) (by omega)

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax kc : ℕ}
  [Finite X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [UniformAnswerMeasure (X →ₒ Y)]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

/-- A joint label is constant on the empty key sector. For a nonempty sector
with one root per key, n + 2(j - n) is at most 2j - 1. -/
theorem sharp_budget (hkc : Cap rule kc) (j : ℕ) :
    SectorBudget (multiExtract enc role (localizeIV enc rule)) j
      (24 * (weight kc j : ℝ) / Fintype.card Y) := by
  by_cases ho : kc = 1
  · subst kc
    intro keys hj
    let ME := multiExtract enc role (localizeIV enc rule)
    by_cases hz : keys.card = 0
    · have hconst : (fun D : Database X Y => fun q : keys => ME.extract q.1 D) =
          (fun _ => fun q : keys => ME.extract q.1 Database.empty) := by
        funext D q
        exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨q.val, q.property⟩) hz).elim
      rw [hconst, Database.instability_const, ENNReal.toReal_zero, mul_zero]
      positivity
    let tics : Fin keys.card → SharedTpIC k (RoundCm Msg Y plainLen) :=
      fun a => (keys.equivFin.symm a).1
    have hi := Database.instability_le_of_eq_imp
      (fun D => fun q : keys => ME.extract q.1 D)
      (joint enc rule role tics) (fun D D' h => ?_) (j - keys.card + 1)
    · have hb := hi.trans ((instability enc rule role tics hkc _).trans (min_le_right _ _))
      have hr := ENNReal.toReal_mono (by finiteness) hb
      simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at hr
      have ht : keys.card * 1 + 2 * (j - keys.card) ≤ weight 1 j := by
        change keys.card * 1 + 2 * (j - keys.card) ≤ 2 * j - 1
        rw [Nat.mul_one]
        omega
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (hr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))) (by norm_num)
    · funext q
      obtain ⟨a, rfl⟩ := keys.equivFin.symm.surjective q
      exact congrFun h a
  · have he : weight kc j = slope kc * j := by
      by_cases hz : kc = 0
      · simp [weight, slope, hz]
      · simp [weight, slope, hz, ho, max_eq_left (show 2 ≤ kc by omega)]
    rw [he, Nat.cast_mul, ← mul_assoc]
    exact sector_budget enc role rule hkc j

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing Matrix
open scoped ENNReal Kronecker

namespace SharedMerkle.Localized
universe v w

section Generic
variable {X Y Cm Z : Type} {k : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  (ME : SharedMultiExtractor k Cm Dm (Database X Y))
  (code : TpDCode k Dm Z)

theorem sum_rates (f : ℕ → ℕ) {N : ℕ} (hN : 0 < N) (t : ℕ) :
    ∑ j ∈ Finset.range t, ENNReal.ofReal (24 * (f j : ℝ) / N) =
      (24 * (↑(∑ j ∈ Finset.range t, f j) : ℝ≥0∞) / N) := by
  have hr (j : ℕ) : ENNReal.ofReal (24 * (f j : ℝ) / N) =
      (24 * f j / N : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_mul (by norm_num)]
    simp
  simp_rw [hr, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Nat.cast_sum]

/-- Accumulate the step costs of the recording comparison with a probability cap. -/
noncomputable def recordingError (N : ℕ) (f : ℕ → ℕ)
    (t : ℕ) (w _ _ : ℝ≥0∞) : ℝ≥0∞ :=
  min 1 (24 * (↑(∑ j ∈ Finset.range t, f j) : ℝ≥0∞) / N * min w t)

theorem online_of_sectors [UniformAnswerMeasure (X →ₒ Y)]
    (f : ℕ → ℕ)
    (h : ∀ j, SectorBudget ME j (24 * (f j : ℝ) / Fintype.card Y)) :
    SharedOnlineIndistinguishable.{v, w} (sharedCompressedVCOracle X Y) ME code
      (recordingError (Fintype.card Y) f) := by
  let rate := fun j => 24 * (f j : ℝ) / Fintype.card Y
  have hp : ∀ j, 0 ≤ rate j := by intro j; unfold rate; positivity
  have hinit : QuerySupportedOn Database.size (Set.Iic 0)
      (sharedCompressedVCOracle X Y).init.matrix := by
    change QuerySupportedOn (fun D : Database X Y => D.size) _
      (SubState.basis (Database.empty : Database X Y)).matrix
    rw [SubState.matrix_basis]
    intro a b hab
    rw [Matrix.single_apply] at hab
    split_ifs at hab with he
    · rcases he with ⟨rfl, rfl⟩
      simp [Database.size]
    · exact (hab rfl).elim
  have he := SharedVCOracle.onlineIndistinguishable_of_recording_source_bounds.{v, w}
    (sharedCompressedVCOracle X Y) ME code Database.size
    (fun _ _ _ _ _ h0 => size_le_of_compressedOracle_apply_ne_zero h0)
    (fun x a s r h0 => by
      change sharedReadProjector X Y x a s r ≠ 0 at h0
      rw [SharedBound.read_eq] at h0
      exact size_le_of_checkedReadProjector_ne_zero x a h0)
    hinit rate hp
    (fun _ _ _ bot j _ => ordinary_sectors ME bot j (rate j) (hp j) (h j))
    (fun Cell _ _ bot j x => by
      have hread : (sharedCompressedVCOracle X Y).classicalRead.A x = checkedReadProjector x :=
        funext (SharedBound.read_eq x)
      rw [hread]
      exact read_sectors ME bot x j (rate j) (hp j) (h j))
  simp only [rate, sum_rates f (N := Fintype.card Y) Fintype.card_pos] at he
  exact he
end Generic

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax kc : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)

theorem online_sharp (hkc : Cap rule kc) :
    SharedOnlineIndistinguishable.{v, w} (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code
      (recordingError (Fintype.card Y) (weight kc)) := by
  let : UniformAnswerMeasure (X →ₒ Y) := UniformAnswerMeasure.ofFiniteNonempty _
  exact online_of_sectors _ code (weight kc) (sharp_budget enc role rule hkc)

theorem sharp_le (N kc dmax t : ℕ) (w u v : ℝ≥0∞) :
    recordingError N (weight kc) t w u v ≤ (sharedMerkleErrors N kc dmax).online t w u v := by
  simp only [recordingError, sharedMerkleErrors]
  apply min_le_min le_rfl
  calc _ ≤ (24 * (((kc+2)*(t-1)^2 : ℕ) : ℝ≥0∞) / N * min w t) := by
          gcongr
          exact weight_sum_le kc t
       _ = _ := by
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
          ring

/-- Property P5 at the error function prescribed by the shared interface. -/
theorem online_correct (hkc : Cap rule kc) :
    SharedOnlineIndistinguishable.{v, w} (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code
      (sharedMerkleErrors (Fintype.card Y) kc dmax).online := by
  intro Yr Cell _ _ _ _ bot U hU t w a b A W x f ρ hx hw ha hb
  have h := online_sharp enc role rule code hkc Yr Cell bot U hU t w a b x f ρ hx hw ha hb
  have hle := ENNReal.rpow_le_rpow (sharp_le (Fintype.card Y) kc dmax t w a b)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  exact ⟨h.1.trans (add_le_add le_rfl hle), h.2.trans (add_le_add le_rfl hle)⟩

end SharedMerkle.Localized

end
