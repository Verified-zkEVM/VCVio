/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Recording

/-!
# Comparison of the two recording games

Charge a swap defect to each call using the sum of the table size and the number of
occupied keys. The shared recording comparison accounts for both ordinary and checked reads.
-/

public section

open Matrix
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace Quantum
namespace SharedVCOracle

private def sharedOrdinaryPort : (Unit ⊕ Unit) ⊕ Unit → Bool
  | .inl (.inl _) => true
  | _ => false

private theorem one_kronecker_sub {J D : Type*} [DecidableEq J]
    (C B : Matrix D D ℂ) : (1 : Matrix J J ℂ) ⊗ₖ (C - B) = 1 ⊗ₖ C - 1 ⊗ₖ B := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]

variable {k : ℕ} {X Y Cm Z Yr Cell : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  {Dm : Fin k → Type} [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
  (bot : Cell) (g : E.S → ℕ)

/-- The ivRoots workspace and empty recording register have joint grade zero. -/
theorem recording_initial_grade
    (hinit : QuerySupportedOn g (Set.Iic 0) E.init.matrix)
    {A : QReg} (ρ : SubState A) :
    QuerySupportedOn (fun m : A × (E.S × SharedRecReg k Cm Dm Cell) ↦
      g m.2.1 + SharedRecReg.population bot m.2.2) (Set.Iic 0)
      (ρ.matrix ⊗ₖ (E.init.matrix ⊗ₖ
        (SubState.basis (SharedRecReg.const bot : SharedRecReg k Cm Dm Cell)).matrix)) := by
  intro a b hab
  simp only [kroneckerMap_apply] at hab
  have hd := left_ne_zero_of_mul (right_ne_zero_of_mul hab)
  have hr := right_ne_zero_of_mul (right_ne_zero_of_mul hab)
  rw [SubState.matrix_basis, Matrix.single_apply] at hr
  split_ifs at hr with he
  · obtain ⟨ha, hb⟩ := hinit _ _ hd
    change g a.2.1 + SharedRecReg.population bot a.2.2 ≤ 0 ∧
      g b.2.1 + SharedRecReg.population bot b.2.2 ≤ 0
    rw [← he.1, ← he.2, SharedRecReg.population_const]
    exact ⟨by simpa using ha, by simpa using hb⟩
  · exact (hr rfl).elim
end SharedVCOracle

namespace SharedVCOracle
open EmulatedOracle
variable {k : ℕ} {X Y Cm Z Yr Cell : Type} {Dm : Fin k → Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
  (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
  (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup _ ℂ)
omit [Fintype Z] [DecidableEq Z] [AddGroup Z] in
/-- A recording read applies its private answer projector and carries all record cells. -/
theorem recordingRead_branch (c : X) (a : Option Y) :
    (E.recordingRead (Cell := Cell) ME code c).branch a =
      MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        (E.classicalRead.A c a ⊗ₖ (1 : Matrix (SharedRecReg k Cm Dm Cell)
          (SharedRecReg k Cm Dm Cell) ℂ))) := by
  ext σ : 1
  rw [recordingRead, SubInstrument.branch_reindex_apply, DSubInstrument.branch_frame_apply,
    ProjectiveClassicalAnswers.step_branch, MatrixMap.amplify_conj, MatrixMap.conj_apply,
    ← MatrixMap.conj_reindex_apply]
  congr 2
  ext ⟨u, s, r⟩ ⟨v, s', r'⟩
  simp only [reindex_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, mul_assoc]

/-- Each branch of the unsplit mixed recording runtime has its explicit Kraus operator. -/
theorem mixedRecordRuntime_step_branch (p : (sharedMixedRecSpec X Y k Cm Z Yr).Port)
    (a : (sharedMixedRecSpec X Y k Cm Z Yr).Result p) :
    ((E.mixedRecordRuntime ME code bot U hU).step p).branch a =
      MatrixMap.conj ((E.withRecord ME code bot U hU).withReadKraus
        (fun c a ↦ E.classicalRead.A c a ⊗ₖ
          (1 : Matrix (SharedRecReg k Cm Dm Cell) (SharedRecReg k Cm Dm Cell) ℂ)) p a) := by
  cases p with
  | inl p => exact (E.withRecord ME code bot U hU).coherent.toRuntime_step_branch p a
  | inr c => exact recordingRead_branch E ME code c a

/-- The split mixed recording runtime uses the same read branch matrices. -/
theorem mixedRecordMERuntime_step_branch (p : (sharedMixedRecSpec X Y k Cm Z Yr).Port)
    (a : (sharedMixedRecSpec X Y k Cm Z Yr).Result p) :
    ((E.mixedRecordMERuntime ME code bot U hU).step p).branch a =
      MatrixMap.conj ((E.withRecordME ME code bot U hU).withReadKraus
        (fun c a ↦ E.classicalRead.A c a ⊗ₖ
          (1 : Matrix (SharedRecReg k Cm Dm Cell) (SharedRecReg k Cm Dm Cell) ℂ)) p a) := by
  cases p with
  | inl p => exact (E.withRecordME ME code bot U hU).coherent.toRuntime_step_branch p a
  | inr c => exact recordingRead_branch E ME code c a

/-- Every mixed call advances the joint population grade by at most one. -/
theorem mixedRecordRuntime_step_grade (g : E.S → ℕ)
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (hread : ∀ c a s r, E.classicalRead.A c a s r ≠ 0 → g s ≤ g r + 1)
    (p : (sharedMixedRecSpec X Y k Cm Z Yr).Port)
    (a : (sharedMixedRecSpec X Y k Cm Z Yr).Result p) (t : ℕ)
    (σ : Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).In p × (E.S × SharedRecReg k Cm Dm Cell))
      ((sharedMixedRecSpec X Y k Cm Z Yr).In p × (E.S × SharedRecReg k Cm Dm Cell)) ℂ)
    (hs : QuerySupportedOn (fun m ↦ g m.2.1 + SharedRecReg.population bot m.2.2) (Set.Iic t) σ) :
    QuerySupportedOn (fun m ↦ g m.2.1 + SharedRecReg.population bot m.2.2) (Set.Iic (t + 1))
      (((E.mixedRecordRuntime ME code bot U hU).step p).branch a σ) := by
  cases p with
  | inl p =>
    exact (E.withRecord ME code bot U hU).coherent.querySupportedOn_toRuntime_step
      (fun s ↦ g s.1 + SharedRecReg.population bot s.2)
      ((E.withRecord ME code bot U hU).coherent_U_grade _
        (fun p a b d d' h ↦ withRecord_U_grade E ME code bot g hE U hU p b a d' d h))
      p a t σ hs
  | inr c =>
    rw [mixedRecordRuntime_step_branch]
    refine hs.conj ?_
    intro i j hij hj
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ
      (E.classicalRead.A c a ⊗ₖ (1 : Matrix (SharedRecReg k Cm Dm Cell)
        (SharedRecReg k Cm Dm Cell) ℂ))) i j ≠ 0 at hij
    have ha := left_ne_zero_of_mul (right_ne_zero_of_mul hij)
    have hh := right_ne_zero_of_mul (right_ne_zero_of_mul hij)
    have he : i.2.2 = j.2.2 := by
      simpa only [Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] using hh
    have hg := hread c a i.2.1 j.2.1 ha
    change g i.2.1 + SharedRecReg.population bot i.2.2 ≤ t + 1
    change g j.2.1 + SharedRecReg.population bot j.2.2 ≤ t at hj
    rw [he]
    omega

/-- Ordinary index weights and each read-input trace are bounded by the full input trace. -/
theorem recordVCWeight_le_trace (p : (sharedMixedRecSpec X Y k Cm Z Yr).Port)
    (σ : Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).In p × (E.S × SharedRecReg k Cm Dm Cell))
      ((sharedMixedRecSpec X Y k Cm Z Yr).In p × (E.S × SharedRecReg k Cm Dm Cell)) ℂ)
    (hσ : σ.PosSemidef) :
    E.recordVCWeight ME code bot U hU p σ ≤ ENNReal.ofReal σ.trace.re := by
  cases p with
  | inr c => exact le_rfl
  | inl p =>
    cases p
    let R := E.withRecord ME code bot U hU
    change Matrix (EmulatedOracle.cohIn (sharedRecIn X Y k Cm Z Yr) × R.S)
      (EmulatedOracle.cohIn (sharedRecIn X Y k Cm Z Yr) × R.S) ℂ at σ
    have hn (i) : 0 ≤ (MatrixMap.conj (R.indexProj i) σ).trace.re :=
      (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
    have ht : ∑ i, ENNReal.ofReal (MatrixMap.conj (R.indexProj i) σ).trace.re =
        ENNReal.ofReal σ.trace.re := by
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun i _ ↦ hn i),
        ← Complex.re_sum, R.sum_trace_conj_indexProj]
    change ENNReal.ofReal
      (MatrixMap.conj (R.indexProj (.inl (.inl ()))) σ).trace.re ≤ ENNReal.ofReal σ.trace.re
    rw [← ht, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    exact le_self_add.trans le_self_add

/-- The ordinary-port recording comparison satisfies the source-projected Gram bound. -/
theorem withRecord_rotated_ordinary_gram
    (g : E.S → ℕ) (j : ℕ) (r : ℝ) (i : Unit)
    (h : ‖permutationDefect (SharedRecReg.swapEquiv ME) (E.U i) *
      diagonal (fun a : (X × Y) × E.S × SharedRecReg k Cm Dm Cell ↦
        if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ r) :
    let F := (E.withRecordME ME code bot U hU).rotatePrivate (SharedRecReg.swapUnitary ME)
      (SharedRecReg.swapUnitary_mem_unitaryGroup ME)
    let C : Matrix ((X × Y) × E.S × SharedRecReg k Cm Dm Cell)
        ((X × Y) × E.S × SharedRecReg k Cm Dm Cell) ℂ :=
      (show Matrix ((X × Y) × E.S × SharedRecReg k Cm Dm Cell)
          ((X × Y) × E.S × SharedRecReg k Cm Dm Cell) ℂ from
        (E.withRecord ME code bot U hU).U (.inl (.inl i))) -
      (show Matrix ((X × Y) × E.S × SharedRecReg k Cm Dm Cell)
          ((X × Y) × E.S × SharedRecReg k Cm Dm Cell) ℂ from F.U (.inl (.inl i)))
    let P := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal
      (fun a : E.S × SharedRecReg k Cm Dm Cell ↦
        if g a.1 + SharedRecReg.population bot a.2 ≤ j then (1 : ℂ) else 0)
    (r • 1 - (C * P)ᴴ * (C * P)).PosSemidef := by
  exact SharedOnline.posSemidef_rotated_port_difference_of_source_bound ME (E.U i) g bot j r h

/-- The private recording swap commutes with extraction (ePrint 2025/2166, Lemma 9.7, p. 69). -/
theorem withRecord_rotated_extract :
    let F := (E.withRecordME ME code bot U hU).rotatePrivate (SharedRecReg.swapUnitary ME)
      (SharedRecReg.swapUnitary_mem_unitaryGroup ME)
    F.U (.inl (.inr ())) = (E.withRecord ME code bot U hU).U (.inl (.inr ())) := by
  exact SharedOnline.extractUnitary_swap_conjugacy ME code

/-- Conjugating split recording gives unsplit recording (ePrint 2025/2166, Lemma 9.13, p. 67). -/
theorem withRecord_rotated_record :
    let F := (E.withRecordME ME code bot U hU).rotatePrivate (SharedRecReg.swapUnitary ME)
      (SharedRecReg.swapUnitary_mem_unitaryGroup ME)
    F.U (.inr ()) = (E.withRecord ME code bot U hU).U (.inr ()) := by
  have hc := SharedOnline.recordUnitary_swap_conjugacy ME U
  have hv := kronecker_mem_unitary (one_mem (unitaryGroup (SharedTpIC k Cm × Yr) ℂ))
    (SharedRecReg.swapUnitary_mem_unitaryGroup (Cell := Cell) ME)
  have hh : ((1 : Matrix (SharedTpIC k Cm × Yr) (SharedTpIC k Cm × Yr) ℂ) ⊗ₖ
      SharedRecReg.swapUnitary (Cell := Cell) ME)ᴴ = 1 ⊗ₖ SharedRecReg.swapUnitary ME := by
    rw [conjTranspose_kronecker, conjTranspose_one, SharedRecReg.swapUnitary_conjTranspose]
  have he := Matrix.conjugate_involution _ (sharedRecordUnitary (S := E.S) U) hh
    (mem_unitaryGroup_iff'.mp hv)
  rw [hc] at he
  exact he

private theorem recording_ordinary_weight_le (g : E.S → ℕ) (j : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hC : ∀ i,
      ‖permutationDefect (SharedRecReg.swapEquiv ME) (E.U i) *
        diagonal (fun a : (X × Y) × E.S × SharedRecReg k Cm Dm Cell ↦
          if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ r)
    (σ : Matrix (cohIn (sharedRecIn X Y k Cm Z Yr) × (E.S × SharedRecReg k Cm Dm Cell))
      (cohIn (sharedRecIn X Y k Cm Z Yr) × (E.S × SharedRecReg k Cm Dm Cell)) ℂ)
    (hσ : σ.PosSemidef)
    (hsupp : QuerySupportedOn
      (fun s : cohIn (sharedRecIn X Y k Cm Z Yr) × (E.S × SharedRecReg k Cm Dm Cell) ↦
        g s.2.1 + SharedRecReg.population bot s.2.2) (Set.Iic j) σ) :
    let R := E.withRecord ME code bot U hU
    let F := (E.withRecordME ME code bot U hU).rotatePrivate
      (SharedRecReg.swapUnitary ME) (SharedRecReg.swapUnitary_mem_unitaryGroup ME)
    ENNReal.ofReal (MatrixMap.conj (R.coherent.U () -
      (show Matrix (cohIn (sharedRecIn X Y k Cm Z Yr) × R.S)
        (cohIn (sharedRecIn X Y k Cm Z Yr) × R.S) ℂ from F.coherent.U ())) σ).trace.re ≤
      ENNReal.ofReal r *
        ENNReal.ofReal (MatrixMap.conj (R.indexProj (.inl (.inl ()))) σ).trace.re := by
  let D := QReg.of (E.S × SharedRecReg k Cm Dm Cell)
  let R : EmulatedOracle ((Unit ⊕ Unit) ⊕ Unit) (sharedRecIn X Y k Cm Z Yr) :=
    { S := D, init := (E.withRecord ME code bot U hU).init,
      U := (E.withRecord ME code bot U hU).U,
      unitary := (E.withRecord ME code bot U hU).unitary }
  let F := (E.withRecordME ME code bot U hU).rotatePrivate
    (SharedRecReg.swapUnitary ME) (SharedRecReg.swapUnitary_mem_unitaryGroup ME)
  have hp : ∀ p,
      ((if sharedOrdinaryPort p then r else 0) •
        (1 : Matrix (sharedRecIn X Y k Cm Z Yr p × R.S) (sharedRecIn X Y k Cm Z Yr p × R.S) ℂ) -
        ((R.U p - (show Matrix (sharedRecIn X Y k Cm Z Yr p × R.S)
          (sharedRecIn X Y k Cm Z Yr p × R.S) ℂ from F.U p)) *
          (1 ⊗ₖ diagonal (fun s : E.S × SharedRecReg k Cm Dm Cell ↦
          if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)))ᴴ *
        ((R.U p - (show Matrix (sharedRecIn X Y k Cm Z Yr p × R.S)
          (sharedRecIn X Y k Cm Z Yr p × R.S) ℂ from F.U p)) *
          (1 ⊗ₖ diagonal (fun s : E.S × SharedRecReg k Cm Dm Cell ↦
          if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)))).PosSemidef := by
    rintro ((i | u) | u)
    · exact withRecord_rotated_ordinary_gram E ME code bot U hU g j (r) i (hC i)
    · cases u
      exact gram_zero_of_eq _ _ _ (withRecord_rotated_extract E ME code bot U hU)
    · cases u
      exact gram_zero_of_eq _ _ _ (withRecord_rotated_record E ME code bot U hU)
  have h := R.ofReal_trace_coherentBlocks_conj_le_selectedMass
    (fun p ↦ R.U p - (show Matrix (sharedRecIn X Y k Cm Z Yr p × R.S)
      (sharedRecIn X Y k Cm Z Yr p × R.S) ℂ from F.U p)) _
    sharedOrdinaryPort hr hp hσ ?_
  · change ENNReal.ofReal (MatrixMap.conj
      (coherentBlocks R.U - coherentBlocks (In := sharedRecIn X Y k Cm Z Yr) (D := R.S) (show ∀ p,
        Matrix (sharedRecIn X Y k Cm Z Yr p × R.S) (sharedRecIn X Y k Cm Z Yr p × R.S) ℂ
          from F.U)) σ).trace.re ≤ _
    rw [← coherentBlocks_sub]
    convert h using 1
    simp [selectedMass, sharedOrdinaryPort, Fintype.sum_sum_type]
    rfl
  · change MatrixMap.conj ((1 : Matrix (cohIn (sharedRecIn X Y k Cm Z Yr))
      (cohIn (sharedRecIn X Y k Cm Z Yr)) ℂ) ⊗ₖ diagonal (fun s : D ↦
        if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)) σ = σ
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    exact hsupp.conj_diagonal_eq_self fun m hm ↦ by simp [Set.mem_Iic.mp hm]

private theorem recording_read_gram (g : E.S → ℕ) (j : ℕ) (r : ℝ)
    (c : X)
    (h : ‖readPermutationDefect (SharedRecReg.swapEquiv ME) (E.classicalRead.A c) *
      diagonal (fun s : E.S × SharedRecReg k Cm Dm Cell ↦
        if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ r) :
    let D := E.S × SharedRecReg k Cm Dm Cell
    let V := SharedRecReg.swapUnitary (Cell := Cell) ME
    let C := fun a ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ
      (E.classicalRead.A c a ⊗ₖ (1 : Matrix (SharedRecReg k Cm Dm Cell) _ ℂ)) -
      (1 ⊗ₖ V) * (1 ⊗ₖ (E.classicalRead.A c a ⊗ₖ 1)) * (1 ⊗ₖ Vᴴ)
    let P := (1 : Matrix Unit Unit ℂ) ⊗ₖ diagonal (fun s : D ↦
      if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)
    (r • (1 : Matrix (Unit × D) (Unit × D) ℂ) -
      ∑ a : Option Y, (C a * P)ᴴ * (C a * P)).PosSemidef := by
  have hb := sum_gram_frame (J := Unit) _ _
    (read_rotated_sum_gram (SharedRecReg.swapEquiv ME) (E.classicalRead.A c) _ h)
  dsimp only
  simp only [← mul_kronecker_mul, Matrix.one_mul, ← one_kronecker_sub,
    SharedRecReg.swapUnitary_conjTranspose]
  change (r • (1 : Matrix (Unit × (E.S × SharedRecReg k Cm Dm Cell))
    (Unit × (E.S × SharedRecReg k Cm Dm Cell)) ℂ) - ∑ a : Option Y,
    (((1 : Matrix Unit Unit ℂ) ⊗ₖ (E.classicalRead.A c a ⊗ₖ 1 -
      (SharedRecReg.swapUnitary ME)ᴴ * (E.classicalRead.A c a ⊗ₖ 1) *
        SharedRecReg.swapUnitary ME)) * (1 ⊗ₖ _))ᴴ *
    (((1 : Matrix Unit Unit ℂ) ⊗ₖ (E.classicalRead.A c a ⊗ₖ 1 -
      (SharedRecReg.swapUnitary ME)ᴴ * (E.classicalRead.A c a ⊗ₖ 1) *
        SharedRecReg.swapUnitary ME)) * (1 ⊗ₖ _))).PosSemidef at hb
  simpa only [← mul_kronecker_mul, Matrix.one_mul, SharedRecReg.swapUnitary_conjTranspose] using hb

/-- Mixed recording comparison charges ordinary queries and checked reads in the source world.
Extraction and recording are exactly conjugate; read branches contribute a summed Gram defect. -/
theorem outcomeLawWith_recording_rpow_bounds
    (g : E.S → ℕ)
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (hread : ∀ c a s r, E.classicalRead.A c a s r ≠ 0 → g s ≤ g r + 1)
    (hinit : QuerySupportedOn g (Set.Iic 0) E.init.matrix)
    (rate : ℕ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    {L : LocalSig} (I : L.Interp) {W : QReg → Type*} {A : QReg}
    {x : QuantumComp L (sharedMixedRecSpec X Y k Cm Z Yr) W A}
    {t : ℕ} (hx : x.IsTotalQueryBound t) (ρ : SubState A)
    (hC : ∀ j < t, ∀ i,
      ‖permutationDefect (SharedRecReg.swapEquiv ME) (E.U i) *
        diagonal (fun a : (X × Y) × E.S × SharedRecReg k Cm Dm Cell ↦
          if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ rate j)
    (hreadC : ∀ j < t, ∀ c,
      ‖readPermutationDefect (SharedRecReg.swapEquiv ME) (E.classicalRead.A c) *
        diagonal (fun a : E.S × SharedRecReg k Cm Dm Cell ↦
          if g a.1 + SharedRecReg.population bot a.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ rate j)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ B, W B) → γ) {event : Set γ}
    (hevent : MeasurableSet event) :
    let R := E.mixedRecordRuntime ME code bot U hU
    let T := E.mixedRecordMERuntime ME code bot U hU
    let err := ((∑ j ∈ Finset.range t, ENNReal.ofReal (rate j)) *
      R.totalWeight I (E.recordVCWeight ME code bot U hU) x
        (ρ.matrix ⊗ₖ R.init.matrix)) ^ (2⁻¹ : ℝ)
    R.evalDistMap I x ρ f event ^ (2⁻¹ : ℝ) ≤
      T.evalDistMap I x ρ f event ^ (2⁻¹ : ℝ) + err ∧
    T.evalDistMap I x ρ f event ^ (2⁻¹ : ℝ) ≤
      R.evalDistMap I x ρ f event ^ (2⁻¹ : ℝ) + err := by
  let : ∀ p, Fintype ((sharedMixedRecSpec X Y k Cm Z Yr).Result p) := fun p ↦
    match p with
    | .inl _ => inferInstanceAs (Fintype Unit)
    | .inr _ => inferInstanceAs (Fintype (Option Y))
  let D := QReg.of (E.S × SharedRecReg k Cm Dm Cell)
  let R : EmulatedOracle ((Unit ⊕ Unit) ⊕ Unit) (sharedRecIn X Y k Cm Z Yr) :=
    { S := D, init := (E.withRecord ME code bot U hU).init,
      U := (E.withRecord ME code bot U hU).U,
      unitary := (E.withRecord ME code bot U hU).unitary }
  let T : EmulatedOracle ((Unit ⊕ Unit) ⊕ Unit) (sharedRecIn X Y k Cm Z Yr) :=
    { S := D, init := R.init, U := (E.withRecordME ME code bot U hU).U,
      unitary := (E.withRecordME ME code bot U hU).unitary }
  let Rm : QuantumRuntime (sharedMixedRecSpec X Y k Cm Z Yr) :=
    { D := D, init := R.init, step := (E.mixedRecordRuntime ME code bot U hU).step }
  let Tm : QuantumRuntime (sharedMixedRecSpec X Y k Cm Z Yr) :=
    { D := D, init := R.init, step := (E.mixedRecordMERuntime ME code bot U hU).step }
  let V := SharedRecReg.swapUnitary (Cell := Cell) ME
  have hv : Vᴴ = V := SharedRecReg.swapUnitary_conjTranspose ME
  have hV := SharedRecReg.swapUnitary_mem_unitaryGroup (Cell := Cell) ME
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  let F := T.rotatePrivate V hV
  let reads := fun c a ↦ E.classicalRead.A c a ⊗ₖ
    (1 : Matrix (SharedRecReg k Cm Dm Cell) (SharedRecReg k Cm Dm Cell) ℂ)
  let K₀ : ∀ p : (sharedMixedRecSpec X Y k Cm Z Yr).Port,
      (sharedMixedRecSpec X Y k Cm Z Yr).Result p →
        Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).Out p × D)
          ((sharedMixedRecSpec X Y k Cm Z Yr).In p × D) ℂ := R.withReadKraus reads
  let K₁ : ∀ p : (sharedMixedRecSpec X Y k Cm Z Yr).Port,
      (sharedMixedRecSpec X Y k Cm Z Yr).Result p →
        Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).Out p × D)
          ((sharedMixedRecSpec X Y k Cm Z Yr).In p × D) ℂ := T.withReadKraus reads
  let Kr : ∀ p : (sharedMixedRecSpec X Y k Cm Z Yr).Port,
      (sharedMixedRecSpec X Y k Cm Z Yr).Result p →
        Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).Out p × D)
          ((sharedMixedRecSpec X Y k Cm Z Yr).In p × D) ℂ := fun p a ↦
    ((1 : Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).Out p)
      ((sharedMixedRecSpec X Y k Cm Z Yr).Out p) ℂ) ⊗ₖ V) * K₁ p a * (1 ⊗ₖ Vᴴ)
  have h₀ : ∀ p a, (Rm.step p).branch a = MatrixMap.conj (K₀ p a) :=
    mixedRecordRuntime_step_branch E ME code bot U hU
  have h₁ : ∀ p a, (Tm.step p).branch a = MatrixMap.conj (K₁ p a) :=
    mixedRecordMERuntime_step_branch E ME code bot U hU
  have hrot : ∀ p a, (Hybrid.rotateSteps V hVV Tm.step p).branch a =
      MatrixMap.conj (Kr p a) := by
    intro p a
    exact Hybrid.branch_krausSandwich_of_eq_conj (h₁ p) _ _ _ _ a
  have hg : QuerySupportedOn
      (fun a : A × R.S ↦ g a.2.1 + SharedRecReg.population bot a.2.2) (Set.Iic 0)
        (ρ.matrix ⊗ₖ R.init.matrix) := recording_initial_grade E bot g hinit ρ
  have hb := Rm.tsum_rpow_queryWeight_le_of_total_grade I
    (fun s ↦ g s.1 + SharedRecReg.population bot s.2)
    (mixedRecordRuntime_step_grade E ME code bot U hU g hE hread)
    (QuantumRuntime.krausWeight (fun p a ↦ K₀ p a - Kr p a))
    (E.recordVCWeight ME code bot U hU) hx (ρ.prod R.init).posSemidef hg
    (fun j ↦ ENNReal.ofReal (rate j)) ?_
  · have hb₀ := QuantumRuntime.rpow_inv_two_outcomeLawWith_le I R.init h₀ hrot x ρ f hevent
    have hb₁ := QuantumRuntime.rpow_inv_two_outcomeLawWith_le' I R.init h₀ hrot x ρ f hevent
    have hl := Tm.evalDistMap_rotateSteps V hVV
      (SharedRecReg.swapUnitary_initial ME E.init.matrix bot) I x ρ f
    change (QuantumRuntime.mk R.S R.init (Hybrid.rotateSteps V hVV Tm.step)).evalDistMap
      I x ρ f = Tm.evalDistMap I x ρ f at hl
    rw [hl] at hb₀ hb₁
    exact ⟨hb₀.trans (add_le_add le_rfl hb), hb₁.trans (add_le_add le_rfl hb)⟩
  · intro j hj p σ hσ hsupp
    cases p with
    | inl p =>
      cases p
      let TU : ∀ p, Matrix (sharedRecIn X Y k Cm Z Yr p × D)
          (sharedRecIn X Y k Cm Z Yr p × D) ℂ := T.U
      have he : Kr (.inl ()) () = F.coherent.U () := by
        dsimp only [Kr, K₁, EmulatedOracle.withReadKraus]
        change ((1 : Matrix (cohIn (sharedRecIn X Y k Cm Z Yr))
          (cohIn (sharedRecIn X Y k Cm Z Yr)) ℂ) ⊗ₖ V) * coherentBlocks TU *
            ((1 : Matrix (cohIn (sharedRecIn X Y k Cm Z Yr))
              (cohIn (sharedRecIn X Y k Cm Z Yr)) ℂ) ⊗ₖ Vᴴ) =
          coherentBlocks (In := sharedRecIn X Y k Cm Z Yr) (D := D)
            (fun p ↦ ((1 : Matrix (sharedRecIn X Y k Cm Z Yr p)
            (sharedRecIn X Y k Cm Z Yr p) ℂ) ⊗ₖ V)ᴴ * TU p * (1 ⊗ₖ V))
        simp only [conjTranspose_kronecker, conjTranspose_one]
        change _ = coherentBlocks (In := sharedRecIn X Y k Cm Z Yr) (D := D)
          ((fun p ↦ (1 : Matrix (sharedRecIn X Y k Cm Z Yr p)
          (sharedRecIn X Y k Cm Z Yr p) ℂ) ⊗ₖ Vᴴ) * TU * (fun p ↦ 1 ⊗ₖ V))
        rw [coherentBlocks_mul, coherentBlocks_mul, coherentBlocks_database,
          coherentBlocks_database, hv]
      change (∑' a : Unit, ENNReal.ofReal
        (MatrixMap.conj (K₀ (.inl ()) a - Kr (.inl ()) a) σ).trace.re) ≤ _
      rw [tsum_fintype, Fintype.sum_unique, he]
      exact recording_ordinary_weight_le E ME code bot U hU g j (rate j)
        (hrate j) (hC j hj) σ hσ hsupp
    | inr c =>
      let P := diagonal (fun s : E.S × SharedRecReg k Cm Dm Cell ↦
        if g s.1 + SharedRecReg.population bot s.2 ≤ j then (1 : ℂ) else 0)
      have hgram : ((rate j) • (1 : Matrix (Unit × R.S) (Unit × R.S) ℂ) -
          ∑ a : Option Y, ((K₀ (.inr c) a - Kr (.inr c) a) * (1 ⊗ₖ P))ᴴ *
            ((K₀ (.inr c) a - Kr (.inr c) a) * (1 ⊗ₖ P))).PosSemidef :=
        recording_read_gram E ME bot g j (rate j) c (hreadC j hj c)
      have h := Rm.krausWeight_le_of_sum_gram (fun p a ↦ K₀ p a - Kr p a) (.inr c)
        (1 ⊗ₖ P) 1 (hrate j) hgram hσ ?_
      · rw [Matrix.one_mul] at h
        change (∑' a : Option Y, ENNReal.ofReal
          (MatrixMap.conj (K₀ (.inr c) a - Kr (.inr c) a) σ).trace.re) ≤ _ at h ⊢
        exact h
      · rw [← diagonal_one, diagonal_kronecker_diagonal]
        exact hsupp.conj_diagonal_eq_self fun m hm ↦ by simp [Set.mem_Iic.mp hm]

end SharedVCOracle
universe v w
namespace SharedVCOracle
open EmulatedOracle
variable {k : ℕ} {X Y Cm Z : Type} {Dm : Fin k → Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
/-- P5 from ordinary-query commutators and summed checked-read branch Grams.
The local operator hypothesis is quantified over finite recording cell types, independently
of the recording unitary and adversary. The conclusion covers every mixed adaptive program
and arbitrary local instruments in `SharedOnlineIndistinguishable`
(ePrint 2025/2166, Definition 7.3,
pp. 50–51). -/
theorem onlineIndistinguishable_of_recording_source_bounds
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
    (g : E.S → ℕ)
    (hE : ∀ i a b s r, E.U i (a, s) (b, r) ≠ 0 → g s ≤ g r + 1)
    (hread : ∀ c a s r, E.classicalRead.A c a s r ≠ 0 → g s ≤ g r + 1)
    (hinit : QuerySupportedOn g (Set.Iic 0) E.init.matrix)
    (rate : ℕ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (hC : ∀ (Cell : Type) [Fintype Cell] [DecidableEq Cell] (bot : Cell) (j : ℕ) (i : Unit),
      ‖permutationDefect (SharedRecReg.swapEquiv ME) (E.U i) *
        diagonal (fun a : (X × Y) × E.S × SharedRecReg k Cm Dm Cell ↦
          if g a.2.1 + SharedRecReg.population bot a.2.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ rate j)
    (hreadC : ∀ (Cell : Type) [Fintype Cell] [DecidableEq Cell] (bot : Cell) (j : ℕ)
      (c : X),
      ‖readPermutationDefect (SharedRecReg.swapEquiv ME) (E.classicalRead.A c) *
        diagonal (fun a : E.S × SharedRecReg k Cm Dm Cell ↦
          if g a.1 + SharedRecReg.population bot a.2 ≤ j then (1 : ℂ) else 0)‖ ^ 2 ≤ rate j) :
    SharedOnlineIndistinguishable.{v, w} E ME code
      (fun t wVC _ _ ↦ min 1
        ((∑ j ∈ Finset.range t, ENNReal.ofReal (rate j)) * min wVC (t : ℝ≥0∞))) := by
  intro Yr Cell _ _ _ _ bot U hU t wVC wME wRec A W x f ρ hx h₁ _ _
  let R := E.mixedRecordRuntime ME code bot U hU
  have hb := outcomeLawWith_recording_rpow_bounds E ME code bot U hU g hE hread hinit rate hrate
    .instruments hx ρ (fun j _ i ↦ hC Cell bot j i) (fun j _ c ↦ hreadC Cell bot j c)
    f (measurableSet_singleton true)
  have ht := R.totalWeight_le_of_isTotalQueryBound .instruments
    (recordVCWeight_le_trace E ME code bot U hU) hx (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have hmass : R.totalWeight .instruments (E.recordVCWeight ME code bot U hU) x
      (ρ.matrix ⊗ₖ R.init.matrix) ≤ min wVC (t : ℝ≥0∞) :=
    le_min h₁ (ht.trans (mul_le_of_le_one_right' htr))
  have hm := ENNReal.rpow_le_rpow (mul_le_mul_right hmass
    (∑ j ∈ Finset.range t, ENNReal.ofReal (rate j))) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  exact rpow_bounds_cap
    (R.outcomeLawWith_le_one .instruments x ρ f {true})
    ((E.mixedRecordMERuntime ME code bot U hU).outcomeLawWith_le_one .instruments x ρ f {true})
    ⟨hb.1.trans (add_le_add le_rfl hm), hb.2.trans (add_le_add le_rfl hm)⟩

end SharedVCOracle

end Quantum
