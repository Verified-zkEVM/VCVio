/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchOverlay
public import VCVio.Quantum.Oracle.Compressed.BatchFourier
public import VCVio.Quantum.Comp.RowWeight
import all VCVio.Quantum.Oracle.Overlay

/-!
# Kraus representation of a routed compressed batch

Preparation and decoding keep a copy of every address in the auxiliary
lanes. The shared compressed query acts identically on these lanes.
-/

public section
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
namespace Quantum.AdditiveOracle.Parallel
open QuantumRuntime
noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z]
  (address : X → Z) (over : X → Option Y) (k : ℕ) (E : QReg)
local notation "W" => (Fin k → X × Y)
local notation "F" => (Fin k → Z × Y)
local notation "V" => (W × E)
local notation "C" => ((F × W) × E)
local notation "D" => Database Z Y

private theorem iso_tensor {A B T : Type} [Fintype A] [Fintype T]
    [DecidableEq B] [DecidableEq T] {M : Matrix A B ℂ} (iso : Mᴴ * M = 1) :
    (M ⊗ₖ (1 : Matrix T T ℂ))ᴴ * (M ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, iso, Matrix.one_mul,
    one_kronecker_one]

private theorem iso_layout {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {M : Matrix A A ℂ} (e : B ≃ A) (iso : Mᴴ * M = 1) :
    (M.submatrix e e)ᴴ * M.submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, iso]
  ext
  simp [Matrix.one_apply]

private theorem iso_seq (l : List (Fin k)) :
    (PhaseBatch.sequence Z Y l)ᴴ * PhaseBatch.sequence Z Y l = 1 := by
  induction l with
  | nil => simp [PhaseBatch.sequence]
  | cons i l ih =>
    rw [PhaseBatch.sequence, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (PhaseBatch.sequence Z Y l), ih, Matrix.one_mul]
    exact iso_layout _ (iso_tensor conjTranspose_compressedOracle_mul_self)

variable (X Y Z) in
/-- The simultaneous call in the workspace between preparation and decoding. -/
@[expose] def middle : Matrix (C × D) (C × D) ℂ :=
  let e : C ≃ F × V := Equiv.prodAssoc _ _ _
  let b := queryEquivIn e D
  ((PhaseBatch.sequence Z Y (List.finRange k)) ⊗ₖ (1 : Matrix V V ℂ)).submatrix b b

/-- The routed operator, including spectator memory and the compressed database. -/
@[expose] def routedKraus : Matrix (V × D) (V × D) ℂ :=
  (((encode address over k ⊗ₖ (1 : Matrix E E ℂ)) ⊗ₖ (1 : Matrix D D ℂ)))ᴴ *
    (middle X Y Z k E * ((prepare address over k ⊗ₖ (1 : Matrix E E ℂ)) ⊗ₖ
      (1 : Matrix D D ℂ)))

set_option synthInstance.maxSize 4096 in
/-- Every routed batch is a contraction, including off the total-table subspace. -/
theorem norm_routedKraus_le : ‖routedKraus address over k E‖ ≤ 1 := by
  unfold routedKraus
  refine (l2_opNorm_mul _ _).trans (le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (le_trans (one_mul _).le ?_))
  · rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self (iso_tensor (iso_tensor (encode_iso ..)))
  refine (l2_opNorm_mul _ _).trans (le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (le_trans (one_mul _).le ?_))
  · exact l2_opNorm_le_one_of_conjTranspose_mul_self (iso_layout _ (iso_tensor (iso_seq ..)))
  · exact l2_opNorm_le_one_of_conjTranspose_mul_self (iso_tensor (iso_tensor (prepare_iso ..)))

set_option synthInstance.maxSize 4096 in
private theorem middle_eq :
    let e : C ≃ F × V := Equiv.prodAssoc _ _ _
    middle X Y Z k E =
      (basisMatrix e.symm ⊗ₖ (1 : Matrix D D ℂ)) *
        (basisMatrix (queryEquivOut F D V) *
          ((PhaseBatch.sequence Z Y (List.finRange k)) ⊗ₖ (1 : Matrix V V ℂ)) *
          basisMatrix (queryEquivIn e D)) := by
  intro e
  have eq : (basisMatrix e.symm ⊗ₖ (1 : Matrix D D ℂ)) =
      basisMatrix (e.symm.prodCongr (Equiv.refl D)) := by
    ext x y
    simp [kroneckerMap_apply, basisMatrix_apply, Matrix.one_apply, Prod.ext_iff, ite_and]
    split_ifs <;> simp_all
  rw [eq]
  ext i j
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply, basisMatrix_equiv_mul_apply]
  rfl

/-- The single operator implements the actual routed call on arbitrary inputs. -/
theorem routed_eq_conj (ρ : Matrix (V × D) (V × D) ℂ) :
    routed address over k E (compressedRuntime Z Y).batch ρ =
      MatrixMap.conj (routedKraus address over k E) ρ := by
  let R := (compressedRuntime Z Y).batch
  have step : (R.step ((), k)).branch () =
      MatrixMap.conj (PhaseBatch.sequence Z Y (List.finRange k)) :=
    LinearMap.ext (PhaseBatch.branch_batch k)
  have call := R.queryStep_branch_eq_conj (i := ((), k)) (r := ()) step
    (QReg.of V) (A := QReg.of C) (Equiv.prodAssoc _ _ _)
  unfold routedKraus
  rw [middle_eq]
  dsimp only [routed]
  erw [call]
  simp only [DSubInstrument.branch_frame_apply, before, afterQuery, SubInstrument.branch_ofMap,
    SubInstrument.branch_ofIsometry_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj,
    MatrixMap.conj_mul, LinearMap.comp_apply, conjTranspose_kronecker, conjTranspose_one]
  rfl

omit [AddCommGroup Y] [Fintype Z] in
private theorem enc_support {a : (Z × Y) × (X × Y)} {b : X × Y}
    (nz : overlayEncoding address over a b ≠ 0) : a.2.1 = b.1 := by
  rw [overlayEncoding, Matrix.mul_apply] at nz
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  simp only [basisMatrix_apply, appendUniform, of_apply, ite_mul, one_mul, zero_mul] at hm
  split_ifs at hm with hi hk
  · rw [hi, pack, hk]
    split <;> rfl
  · exact absurd rfl hm
  · exact absurd rfl hm

omit [AddCommGroup Y] [Fintype Z] in
private theorem enc_congr (other : X → Option Y) (a : (Z × Y) × (X × Y)) (b : X × Y)
    (eq : over b.1 = other b.1) :
    overlayEncoding address over a b = overlayEncoding address other a b := by
  rw [overlayEncoding, overlayEncoding, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m.1 = b <;> simp [appendUniform, h, basisMatrix_apply, pack, eq]

omit [Fintype Z] in
private theorem pre_support {a : (Z × Y) × (X × Y)} {b : X × Y}
    (nz : overlayPreparation address over a b ≠ 0) : a.2.1 = b.1 := by
  rw [overlayPreparation, oracleUnitary, mul_basisMatrix_apply] at nz
  exact enc_support address over (b := oracleEquiv (localOffset over) b) nz

omit [Fintype Z] in
private theorem pre_congr (other : X → Option Y) (a : (Z × Y) × (X × Y)) (b : X × Y)
    (eq : over b.1 = other b.1) :
    overlayPreparation address over a b = overlayPreparation address other a b := by
  simp only [overlayPreparation, oracleUnitary, mul_basisMatrix_apply]
  have e : oracleEquiv (localOffset over) b = oracleEquiv (localOffset other) b := by
    simp [oracleEquiv_apply, localOffset, eq]
  rw [e]
  exact enc_congr address over other a _ eq

private theorem control (u v : V × D) (nz : routedKraus address over k E u v ≠ 0) :
    ∀ i, (u.1.1 i).1 = (v.1.1 i).1 := by
  rw [routedKraus, Matrix.mul_apply] at nz
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨left, right⟩ := mul_ne_zero_iff.mp ha
  rw [Matrix.mul_apply] at right
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero right
  obtain ⟨mid, pre⟩ := mul_ne_zero_iff.mp hb
  have same : a.1.1.2 = b.1.1.2 := by
    by_contra ne
    apply mid
    change _ * (1 : Matrix V V ℂ) (a.1.1.2, a.1.2) (b.1.1.2, b.1.2) = 0
    simp [ne]
  simp only [conjTranspose_apply, star_ne_zero, kroneckerMap_apply, mul_ne_zero_iff] at left pre
  intro i
  have x : encode address over k a.1.1 u.1.1 ≠ 0 := left.1.1
  have y : prepare address over k b.1.1 v.1.1 ≠ 0 := pre.1.1
  simp only [encode, prepare, lift, of_apply, Finset.prod_ne_zero_iff] at x y
  have h₁ : (a.1.1.2 i).1 = (u.1.1 i).1 := enc_support address over (x i (Finset.mem_univ i))
  have h₂ : (b.1.1.2 i).1 = (v.1.1 i).1 := pre_support address over (y i (Finset.mem_univ i))
  rw [← h₁, ← h₂, same]

private theorem apply_congr (other : X → Option Y) (u v : V × D)
    (eq : ∀ i, over (v.1.1 i).1 = other (v.1.1 i).1) :
    routedKraus address over k E u v = routedKraus address other k E u v := by
  by_cases same : ∀ i, (u.1.1 i).1 = (v.1.1 i).1
  · have he (a : F × W) : encode address over k a u.1.1 = encode address other k a u.1.1 := by
      simp only [encode, lift, of_apply]
      apply Finset.prod_congr rfl
      intro i _
      exact enc_congr address over other _ (u.1.1 i) (by rw [same i, eq i])
    have hp (b : F × W) : prepare address over k b v.1.1 = prepare address other k b v.1.1 := by
      simp only [prepare, lift, of_apply]
      apply Finset.prod_congr rfl
      intro i _
      exact pre_congr address over other _ (v.1.1 i) (eq i)
    simp only [routedKraus, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, he, hp]
  · rw [not_ne_iff.mp (mt (control address over k E u v) same),
      not_ne_iff.mp (mt (control address other k E u v) same)]

variable (p : X → Prop) [DecidablePred p]

/-- Address predicates are conserved coherently through the entire call. -/
theorem commute_routedKraus :
    Commute (routedKraus address over k E)
      (rowProjector (fun j : V => ∃ i, p (j.1 i).1) ⊗ₖ (1 : Matrix D D ℂ)) := by
  change _ * _ = _ * _
  rw [rowProjector, ← diagonal_one, diagonal_kronecker_diagonal]
  ext u v
  rw [mul_diagonal, diagonal_mul]
  by_cases nz : routedKraus address over k E u v ≠ 0
  · simp only [control address over k E u v nz]
    exact mul_comm _ _
  · simp [not_ne_iff.mp nz]

/-- Overlays agreeing outside a set have equal columns whenever all lanes avoid it. -/
theorem routedKraus_agree (other : X → Option Y) (agree : ∀ x, ¬ p x → over x = other x) :
    let P := rowProjector (fun j : V => ∃ i, p (j.1 i).1) ⊗ₖ (1 : Matrix D D ℂ)
    routedKraus address over k E * (1 - P) = routedKraus address other k E * (1 - P) := by
  dsimp only
  rw [one_sub_rowProjector_kronecker_one, rowProjector, ← diagonal_one,
    diagonal_kronecker_diagonal]
  ext u v
  rw [mul_diagonal, mul_diagonal]
  by_cases hit : ∃ i, p (v.1.1 i).1
  · simp [hit]
  · rw [apply_congr address over k E other u v (fun i => agree _ fun hi => hit ⟨i, hi⟩)]

end
end Quantum.AdditiveOracle.Parallel
