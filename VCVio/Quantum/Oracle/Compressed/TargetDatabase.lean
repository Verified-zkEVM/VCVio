/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Compressed.GoodProjector
public import VCVio.Quantum.Comp.RowWeight
public import VCVio.Quantum.Comp.Potential
import VCVio.Quantum.Foundations.ProjectedDisagreement
import QuantumFoundations.MatrixMap.BlockNorm

/-!
# Target sets on the database register

A *target assignment* `T : X → Option (Finset Y)` gives some cells `x` of the database a set of
target values `T x = some t`. The *good projector* of the assignment (`Quantum.goodProjector T`)
is the pi-tensor product of the one-cell good projectors `Quantum.cellGoodProjector t` on the
cells with a target, and of identities on the other cells. Each factor keeps its cell out of the
target and out of the uniform superposition `|φ₀⟩`.

The results lift the one-cell facts of `VCVio.Quantum.Oracle.Compressed.GoodProjector` to the
compressed oracle acting on a query register and the database:

* **No component along `|φ₀⟩` is created.** The compressed oracle commutes with the projector
  onto `|φ₀⟩` at every cell (`Quantum.commute_compressedOracle_uniformAt`), so a state with no
  such component at a cell keeps that property through every query.
* **One query leaves the good subspace with little weight.** With `ε` bounding the density
  `|t| / |Y|` of every target set, the Kraus operator
  `(1 ⊗ (1 - G)) cO (1 ⊗ G)` carries at most `(√2 + 2√ε)² ε / (1 - ε)` times the weight of the
  queries to cells with a target
  (`Quantum.re_trace_conj_badTransition_compressedOracle_le`). In the phase basis the compressed
  oracle acts on the queried cell alone (`Quantum.phaseOracle_eq_controlledCell`), so the
  Kraus operator is block diagonal in the query and each block is the one-cell transition
  `Quantum.l2_opNorm_one_sub_cellGoodProjector_mul_phaseCell_mul_le` at the queried cell.
* **Stumbling.** On a state with no component along `|φ₀⟩` at the cell `x`, the weight outside
  the good projector at `x` is at most `(1 - ε)⁻¹` times the weight on the target values at `x`
  (`Quantum.re_trace_one_sub_goodAt_le`).
* **Adding targets.** Giving new cells a target adds at most the weight outside the new one-cell
  factors (`Quantum.re_trace_one_sub_goodProjector_le_add`). Averaged over a uniformly chosen
  label of the fibres of a map `f : Y → κ` of density `ε`, the targets released on fresh cells
  cost `ε / (1 - ε)` times the recorded weight of those cells
  (`Quantum.expect_re_trace_one_sub_goodProjector_release_le`); the target sets that are the
  fibres of `f` partition the recorded values (`Quantum.targetAt_preimage_eq_labelProjector`).

## Main definitions

* `Quantum.goodCell`, `Quantum.goodProjector T`.
* `Quantum.uniformAt x`, `Quantum.targetAt x t`: the projectors onto `|φ₀⟩` and onto the values
  in `t` at the cell `x`.

## Main results

Besides the results named above: `Quantum.isStarProjection_goodProjector`,
`Quantum.isStarProjection_uniformAt`, `Quantum.commute_goodProjector_uniformAt`,
`Quantum.uniformAt_mul_single_empty` and `Quantum.potential_uniformAt_kronecker_single_empty`
(the empty database has no component along `|φ₀⟩`), `Quantum.goodProjector_mul_single_empty`
(the good projector fixes the empty database), `Quantum.commute_goodProjector_diagonal` (the good
projector commutes with diagonal weights that read only cells without a target), and, for the
good projector beside another register, `Quantum.isStarProjection_one_kronecker_goodProjector`,
`Quantum.commute_one_kronecker_goodProjector_kronecker_one` and `Quantum.potential_one_sub_eq`
(the potential of the complement of a projector is the weight outside it).
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker

namespace Quantum

/-! ## Operators that act blockwise on the first register -/

section block

variable {Q C : Type*} [DecidableEq Q]

/-- The operator on `Q × C` that applies `A q` to the second register on the block of `q`. -/
private def blockOf (A : Q → Matrix C C ℂ) : Matrix (Q × C) (Q × C) ℂ :=
  Matrix.of fun p p' ↦ if p.1 = p'.1 then A p.1 p.2 p'.2 else 0

private theorem one_kronecker_eq_blockOf (K : Matrix C C ℂ) :
    (1 : Matrix Q Q ℂ) ⊗ₖ K = blockOf fun _ ↦ K := by
  ext ⟨q, c⟩ ⟨q', c'⟩
  by_cases h : q = q' <;> simp [blockOf, h]

private theorem kronecker_one_eq_blockOf [DecidableEq C] (R : Matrix Q Q ℂ)
    (hR : ∀ q q', q ≠ q' → R q q' = 0) :
    R ⊗ₖ (1 : Matrix C C ℂ) = blockOf fun q ↦ R q q • 1 := by
  ext ⟨q, c⟩ ⟨q', c'⟩
  by_cases h : q = q'
  · subst h
    simp [blockOf, Matrix.one_apply]
  · simp [blockOf, h, hR q q' h]

variable [Fintype Q] [Fintype C]

private theorem blockOf_mul (A B : Q → Matrix C C ℂ) :
    blockOf A * blockOf B = blockOf fun q ↦ A q * B q := by
  ext ⟨q, c⟩ ⟨q', c'⟩
  simp only [blockOf, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q]
  · by_cases h : q = q'
    · subst h
      simp
    · simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem l2_opNorm_blockOf_le [DecidableEq C] (A : Q → Matrix C C ℂ) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ q, ‖A q‖ ≤ a) : ‖blockOf A‖ ≤ a := by
  have he : blockOf A =
      (blockDiagonal A).submatrix (Equiv.prodComm Q C) (Equiv.prodComm Q C) := by
    ext ⟨q, c⟩ ⟨q', c'⟩
    by_cases hq : q = q' <;> simp [blockOf, blockDiagonal_apply, hq]
  rw [he, l2_opNorm_submatrix_equiv]
  exact l2_opNorm_blockDiagonal_le A ha h

end block

/-! ## Lifting projectors to a register beside the database -/

section lift

variable {A W : Type*} [DecidableEq A]

/-- The identity beside a complement is the complement of the identity beside the operator. -/
theorem one_kronecker_one_sub [DecidableEq W] (K : Matrix W W ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ (1 - K) = 1 - (1 : Matrix A A ℂ) ⊗ₖ K := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

variable [Fintype A] [Fintype W]

/-- A projector beside an identity is a projector. -/
theorem isStarProjection_one_kronecker {P : Matrix W W ℂ} (hP : IsStarProjection P) :
    IsStarProjection ((1 : Matrix A A ℂ) ⊗ₖ P) where
  isIdempotentElem := by
    rw [IsIdempotentElem, ← mul_kronecker_mul, Matrix.one_mul, hP.isIdempotentElem.eq]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]

private theorem commute_one_kronecker {P R : Matrix W W ℂ} (h : Commute P R) :
    Commute ((1 : Matrix A A ℂ) ⊗ₖ P) ((1 : Matrix A A ℂ) ⊗ₖ R) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq]

/-- The potential of the complement of a projector `g` is the weight outside `1 ⊗ g`. -/
theorem potential_one_sub_eq [DecidableEq W] {g : Matrix W W ℂ} (hg : IsStarProjection g)
    (τ : Matrix (A × W) (A × W) ℂ) :
    QuantumRuntime.potential (1 - g) τ =
      ENNReal.ofReal (((1 - (1 : Matrix A A ℂ) ⊗ₖ g) * τ).trace.re) := by
  rw [QuantumRuntime.potential, MatrixMap.amplifyLeft_conj, one_kronecker_one_sub,
    MatrixMap.trace_conj_eq_trace_mul (isStarProjection_one_kronecker hg).one_sub]

end lift

section database

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## The good projector of a target assignment -/

/-- The factor of the good projector at one cell: the identity on a cell without a target, and
the one-cell good projector `Quantum.cellGoodProjector t` on a cell with target set `t`. -/
@[expose]
noncomputable def goodCell : Option (Finset Y) → Matrix (Option Y) (Option Y) ℂ
  | none => 1
  | some t => cellGoodProjector t

@[simp]
theorem goodCell_none : goodCell (none : Option (Finset Y)) = 1 :=
  rfl

@[simp]
theorem goodCell_some (t : Finset Y) : goodCell (some t) = cellGoodProjector t :=
  rfl

theorem isStarProjection_goodCell (t : Option (Finset Y)) : IsStarProjection (goodCell t) := by
  rcases t with _ | t
  · exact IsStarProjection.one _
  · exact isStarProjection_cellGoodProjector t

/-- The good projector of a target assignment: the pi-tensor product of the one-cell good
projectors on the cells with a target, and of identities elsewhere. -/
@[expose]
noncomputable def goodProjector (T : X → Option (Finset Y)) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  piKron fun x ↦ goodCell (T x)

variable (Y) in
/-- The projector onto the uniform superposition `|φ₀⟩` at the cell `x`. -/
@[expose]
noncomputable def uniformAt (x : X) : Matrix (Database X Y) (Database X Y) ℂ :=
  piKron (Pi.mulSingle x (cellUniformProjector Y))

/-- The projector onto the databases whose cell `x` holds a value in `t`. -/
@[expose]
noncomputable def targetAt (x : X) (t : Finset Y) : Matrix (Database X Y) (Database X Y) ℂ :=
  piKron (Pi.mulSingle x (cellTargetProjector t))

/-- The good projector of a target assignment is an orthogonal projector. -/
theorem isStarProjection_goodProjector (T : X → Option (Finset Y)) :
    IsStarProjection (goodProjector T) :=
  isStarProjection_piKron fun x ↦ isStarProjection_goodCell (T x)

/-- The good projector beside an identity on another register is a projector. -/
theorem isStarProjection_one_kronecker_goodProjector {A : Type*} [Fintype A] [DecidableEq A]
    (T : X → Option (Finset Y)) :
    IsStarProjection ((1 : Matrix A A ℂ) ⊗ₖ goodProjector T) :=
  isStarProjection_one_kronecker (isStarProjection_goodProjector T)

/-- The good projector on the database commutes with every operator on the register beside it. -/
theorem commute_one_kronecker_goodProjector_kronecker_one {A : Type*} [Fintype A] [DecidableEq A]
    (T : X → Option (Finset Y)) (R : Matrix A A ℂ) :
    Commute ((1 : Matrix A A ℂ) ⊗ₖ goodProjector T)
      (R ⊗ₖ (1 : Matrix (Database X Y) (Database X Y) ℂ)) :=
  (kronecker_one_mul_one_kronecker R (goodProjector T)).symm

/-- The good projector commutes with the projector onto `|φ₀⟩` at every cell: on a cell with a
target both products vanish, and elsewhere the good projector is the identity on that cell. -/
theorem commute_goodProjector_uniformAt (T : X → Option (Finset Y)) (x : X) :
    Commute (goodProjector T) (uniformAt Y x) := by
  rw [Commute, SemiconjBy, goodProjector, uniformAt, piKron_mul, piKron_mul]
  congr 1
  funext j
  by_cases hj : j = x
  · subst hj
    rcases T j with _ | t
    · simp
    · simp [cellGoodProjector_mul_cellUniformProjector, cellUniformProjector_mul_cellGoodProjector]
  · simp [Pi.mulSingle_eq_of_ne hj]

/-- The empty database has no component along `|φ₀⟩` at any cell. -/
theorem uniformAt_mul_single_empty (x : X) :
    uniformAt Y x * Matrix.single Database.empty Database.empty (1 : ℂ) = 0 := by
  ext D D'
  by_cases h : D' = Database.empty
  · subst h
    rw [Matrix.mul_single_apply_same, uniformAt, piKron_mulSingle_apply, Matrix.zero_apply]
    simp [Database.empty, cellUniformProjector, vecMulVec_apply, cellUniform_none]
  · exact Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) _ _ _ _ h _

private theorem goodCell_apply_none (t : Option (Finset Y)) (a : Option Y) :
    goodCell t a none = if a = none then 1 else 0 := by
  rcases t with _ | t
  · simp [Matrix.one_apply]
  · have h := congrFun (cellGoodProjector_mulVec_none t) a
    rw [Matrix.mulVec_single_one] at h
    simpa [Pi.single_apply] using h

/-- The good projector fixes the empty database. -/
theorem goodProjector_mul_single_empty (T : X → Option (Finset Y)) :
    goodProjector T * Matrix.single Database.empty Database.empty (1 : ℂ) =
      Matrix.single Database.empty Database.empty 1 := by
  ext D D'
  by_cases h : D' = Database.empty
  · subst h
    rw [Matrix.mul_single_apply_same, mul_one, goodProjector, piKron_apply]
    simp only [goodCell_apply_none, Database.empty, Finset.prod_boole, Finset.mem_univ,
      true_implies, Matrix.single_apply, and_true]
    exact if_congr ⟨fun h => funext fun x => (h x).symm, fun h j => (congrFun h j).symm⟩ rfl rfl
  · rw [Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) _ _ _ _ h, Matrix.single_apply_of_ne]
    exact fun h' => h h'.2.symm

/-- The good projector commutes with a diagonal operator that reads only cells without a
target. -/
theorem commute_goodProjector_diagonal (T : X → Option (Finset Y)) (f : Database X Y → ℂ)
    (hf : ∀ D D' : Database X Y, (∀ j, T j = none → D j = D' j) → f D = f D') :
    Commute (goodProjector T) (diagonal f) := by
  rw [Commute, SemiconjBy]
  ext D D'
  rw [mul_diagonal, diagonal_mul]
  by_cases h : ∀ j, T j = none → D j = D' j
  · rw [hf D D' h, mul_comm]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hzero : goodProjector T D D' = 0 := by
      rw [goodProjector, piKron_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne hne])
    rw [hzero, zero_mul, mul_zero]

/-- The empty database beside any register has no component along `|φ₀⟩` at any cell. -/
theorem potential_uniformAt_kronecker_single_empty {A : Type*} [Fintype A] (ρ : Matrix A A ℂ)
    (x : X) :
    QuantumRuntime.potential (uniformAt Y x)
      (ρ ⊗ₖ Matrix.single (Database.empty : Database X Y) Database.empty 1) = 0 := by
  classical
  rw [QuantumRuntime.potential_eq, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
    uniformAt_mul_single_empty, Matrix.mul_zero, kronecker_zero, trace_zero, Complex.zero_re,
    ENNReal.ofReal_zero]

/-- For nonempty `Y`, the projector onto `|φ₀⟩` at a cell is an orthogonal projector. -/
theorem isStarProjection_uniformAt [Nonempty Y] (x : X) : IsStarProjection (uniformAt Y x) :=
  isStarProjection_piKron fun j ↦ by
    by_cases hj : j = x
    · subst hj
      rw [Pi.mulSingle_eq_same]
      exact isStarProjection_cellUniformProjector
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact IsStarProjection.one _

/-- The part of a cell operator that leaves the good subspace, as a single-cell factor of the
good projector: `(1 - ⨂ M) S_x (⨂ M) = ⨂ M[x ↦ (1 - M x) S (M x)]` for projectors `M`. -/
private theorem one_sub_piKron_mul_piKron_mulSingle_mul_piKron {M : X → Matrix (Option Y)
    (Option Y) ℂ} (hM : ∀ j, M j * M j = M j) (x : X) (S : Matrix (Option Y) (Option Y) ℂ) :
    (1 - piKron M) * piKron (Pi.mulSingle x S) * piKron M =
      piKron (Function.update M x ((1 - M x) * S * M x)) := by
  have h₁ : piKron (Pi.mulSingle x S) * piKron M = piKron (Function.update M x (S * M x)) := by
    rw [piKron_mul]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
  have h₂ : piKron M * piKron (Pi.mulSingle x S) * piKron M =
      piKron (Function.update M x (M x * S * M x)) := by
    rw [Matrix.mul_assoc, h₁, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      simp [Matrix.mul_assoc]
    · simp [Function.update_of_ne hj, hM j]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h₁, h₂, piKron_update_sub, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.one_mul]

/-! ## The compressed oracle in the phase basis acts on the queried cell -/

variable [AddCommGroup Y]

/-- **The phase oracle as a controlled cell operator.** On the block of the query `(x, χ)` the
phase oracle is `Quantum.phaseCell Y χ` on the cell `x` and the identity on the other cells. -/
theorem phaseOracle_eq_controlledCell :
    phaseOracle X Y = Matrix.of fun p p' ↦
      if p.1 = p'.1 then piKron (Pi.mulSingle p.1.1 (phaseCell Y p.1.2)) p.2 p'.2 else 0 := by
  ext ⟨⟨x', χ'⟩, D'⟩ ⟨⟨x, χ⟩, D⟩
  rw [phaseOracle_apply, of_apply]
  by_cases h : (x', χ') = (x, χ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [true_and, ↓reduceIte, piKron_mulSingle_apply, Matrix.one_apply, Finset.prod_boole]
    by_cases hD : ∀ j ≠ x', D' j = D j
    · rw [ite_eq_left hD, ite_eq_left fun j hj ↦ hD j (Finset.ne_of_mem_erase hj), mul_one]
    · rw [ite_eq_right hD, ite_eq_right fun h' ↦ hD fun j hj ↦ h' j (Finset.mem_erase.mpr ⟨hj,
        Finset.mem_univ j⟩), mul_zero]
  · simp [h]

private theorem phaseOracle_eq_blockOf :
    phaseOracle X Y =
      blockOf fun q : X × AddChar Y ℂ ↦ piKron (Pi.mulSingle q.1 (phaseCell Y q.2)) :=
  phaseOracle_eq_controlledCell

/-- The compressed oracle is the phase oracle conjugated by the Fourier transform of the response
register. -/
theorem compressedOracle_eq_conj_phaseOracle :
    compressedOracle X Y = (queryFourier X Y)ᴴ * phaseOracle X Y * queryFourier X Y := by
  rw [phaseOracle, ← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_queryFourier_mul,
    Matrix.one_mul, Matrix.mul_assoc, conjTranspose_queryFourier_mul, Matrix.mul_one]

/-- **The compressed oracle creates no component along `|φ₀⟩`.** It commutes with the projector
onto the uniform superposition at every cell. In the phase basis a query acts on the queried cell
by `Quantum.phaseCell Y χ`, which fixes `|φ₀⟩` on both sides, and leaves the other cells alone. -/
theorem commute_compressedOracle_uniformAt (x : X) :
    Commute (compressedOracle X Y) ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ uniformAt Y x) := by
  have hph : phaseOracle X Y *
        ((1 : Matrix (X × AddChar Y ℂ) (X × AddChar Y ℂ) ℂ) ⊗ₖ uniformAt Y x) =
      ((1 : Matrix (X × AddChar Y ℂ) (X × AddChar Y ℂ) ℂ) ⊗ₖ uniformAt Y x) * phaseOracle X Y := by
    rw [phaseOracle_eq_blockOf, one_kronecker_eq_blockOf, blockOf_mul, blockOf_mul]
    congr 1
    funext q
    rw [uniformAt, piKron_mul, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      by_cases hq : q.1 = j
      · rw [← hq]
        simp [phaseCell_mul_cellUniformProjector, cellUniformProjector_mul_phaseCell]
      · simp [Pi.mulSingle_eq_of_ne (Ne.symm hq)]
    · by_cases hq : q.1 = j
      · rw [← hq] at hj ⊢
        simp [Pi.mulSingle_eq_of_ne hj]
      · simp [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne (Ne.symm hq)]
  rw [Commute, SemiconjBy, compressedOracle_eq_conj_phaseOracle, Matrix.mul_assoc,
    queryFourier_mul_one_kronecker, ← Matrix.mul_assoc, Matrix.mul_assoc _ (phaseOracle X Y), hph,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← one_kronecker_mul_conjTranspose_queryFourier,
    Matrix.mul_assoc _ _ (queryFourier X Y), Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

/-! ## One query out of the good subspace -/

/-- The one-cell bound is monotone in the target density. -/
private theorem transitionBound_mono {e ε : ℝ} (he : 0 ≤ e) (heε : e ≤ ε) (hε : ε < 1) :
    (√2 + 2 * √e) ^ 2 * e / (1 - e) ≤ (√2 + 2 * √ε) ^ 2 * ε / (1 - ε) := by
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 1 - ε ≤ 1 - e := by linarith
  have h3 : (√2 + 2 * √e) ^ 2 * e ≤ (√2 + 2 * √ε) ^ 2 * ε := by
    gcongr
  calc (√2 + 2 * √e) ^ 2 * e / (1 - e) ≤ (√2 + 2 * √ε) ^ 2 * ε / (1 - e) :=
        div_le_div_of_nonneg_right h3 (by linarith)
    _ ≤ (√2 + 2 * √ε) ^ 2 * ε / (1 - ε) :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (he.trans heε)) h1 h2

/-- **One query leaves the good subspace with little weight** (database form, standard basis,
mixed state). Let every target set of `T` have density `|t| / |Y| ≤ ε < 1`. For a positive
semidefinite state `ρ` of the query register and the database, the Kraus operator
`(1 ⊗ (1 - G)) cO (1 ⊗ G)` of the compressed oracle `cO` and the good projector `G` of `T` carries
weight at most

`(√2 + 2√ε)² ε / (1 - ε)`

times the weight of `ρ` on the queries to cells with a target. -/
theorem re_trace_conj_badTransition_compressedOracle_le (T : X → Option (Finset Y)) (ε : ℝ)
    (hε : ε < 1) (hT : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (1 - goodProjector T)) *
        compressedOracle X Y * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ goodProjector T)) ρ).trace.re ≤
      (√2 + 2 * √ε) ^ 2 * ε / (1 - ε) *
        (QuantumRuntime.rowWeight (fun q : X × Y ↦ (T q.1).isSome) ρ).toReal := by
  set c := (√2 + 2 * √ε) ^ 2 * ε / (1 - ε) with hcdef
  set F := queryFourier X Y
  set G := goodProjector T
  set M : X → Matrix (Option Y) (Option Y) ℂ := fun x ↦ goodCell (T x)
  set p : X × Y → Prop := fun q ↦ (T q.1).isSome
  set p' : X × AddChar Y ℂ → Prop := fun q ↦ (T q.1).isSome
  set P := QuantumRuntime.rowProjector p ⊗ₖ (1 : Matrix (Database X Y) (Database X Y) ℂ)
  set P' := QuantumRuntime.rowProjector p' ⊗ₖ (1 : Matrix (Database X Y) (Database X Y) ℂ)
  have hNpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hε0 : 0 ≤ ε
  swap
  · -- No cell has a target: the good projector is the identity and the operator vanishes.
    have hnone : ∀ x, T x = none := fun x ↦ by
      rcases h : T x with _ | t
      · rfl
      · exact absurd ((div_nonneg (Nat.cast_nonneg _) hNpos.le).trans (hT x t h)) hε0
    have hG : G = 1 := by
      simp only [G, goodProjector, hnone, goodCell_none]
      exact piKron_one
    rw [hG, sub_self, kronecker_zero, Matrix.zero_mul, Matrix.zero_mul, MatrixMap.conj_apply,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hw : QuantumRuntime.rowWeight (fun q : X × Y ↦ (T q.1).isSome) ρ = 0 := by
      rw [QuantumRuntime.rowWeight_eq_sum]
      simp [hnone]
    rw [hw, ENNReal.toReal_zero, mul_zero]
  have hc : 0 ≤ c := by positivity
  have hMM : ∀ j, M j * M j = M j := fun j ↦ (isStarProjection_goodCell (T j)).isIdempotentElem.eq
  -- The Kraus operator in the phase basis is block diagonal.
  set B : X × AddChar Y ℂ → Matrix (Database X Y) (Database X Y) ℂ := fun q ↦
    piKron (Function.update M q.1 ((1 - M q.1) * phaseCell Y q.2 * M q.1))
  have hK' : ((1 : Matrix (X × AddChar Y ℂ) (X × AddChar Y ℂ) ℂ) ⊗ₖ (1 - G)) * phaseOracle X Y *
      ((1 : Matrix (X × AddChar Y ℂ) (X × AddChar Y ℂ) ℂ) ⊗ₖ G) = blockOf B := by
    rw [phaseOracle_eq_blockOf, one_kronecker_eq_blockOf, one_kronecker_eq_blockOf, blockOf_mul,
      blockOf_mul]
    congr 1
    funext q
    exact one_sub_piKron_mul_piKron_mulSingle_mul_piKron hMM q.1 _
  have hB0 : ∀ q, ¬ p' q → B q = 0 := by
    intro q hq
    have hn : T q.1 = none := by simpa [p', Option.not_isSome_iff_eq_none] using hq
    simp only [B, M, hn, goodCell_none, sub_self, Matrix.zero_mul, piKron_update_zero]
  have hBn : ∀ q, ‖B q‖ ≤ √c := by
    intro q
    refine (l2_opNorm_piKron_update_le (fun j ↦ isStarProjection_goodCell (T j)) q.1 _).trans ?_
    rcases hq : T q.1 with _ | t
    · simp [M, hq]
    · have ht := hT q.1 t hq
      have htlt : (t.card : ℝ) < Fintype.card Y := by
        exact (div_lt_one hNpos).mp (ht.trans_lt hε)
      refine Real.le_sqrt_of_sq_le ?_
      simp only [M, hq, goodCell_some]
      exact (l2_opNorm_one_sub_cellGoodProjector_mul_phaseCell_mul_le q.2 t htlt).trans
        (transitionBound_mono (by positivity) ht hε)
  have hnorm : ‖blockOf B‖ ^ 2 ≤ c := by
    have h := l2_opNorm_blockOf_le B (Real.sqrt_nonneg c) hBn
    calc ‖blockOf B‖ ^ 2 ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = c := Real.sq_sqrt hc
  have hdiag : ∀ q q', q ≠ q' → QuantumRuntime.rowProjector p' q q' = 0 := fun q q' h ↦ by
    simp [QuantumRuntime.rowProjector, diagonal_apply_ne _ h]
  have hBP : blockOf B * P' = blockOf B := by
    rw [show P' = _ from kronecker_one_eq_blockOf (C := Database X Y) _ hdiag, blockOf_mul]
    congr 1
    funext q
    by_cases hq : p' q
    · simp [QuantumRuntime.rowProjector, hq]
    · simp [hB0 q hq]
  have hFP : F * P = P' * F := by
    simp only [P, P', F, QuantumRuntime.rowProjector]
    rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    ext ⟨⟨x', χ⟩, D'⟩ ⟨⟨x, y⟩, D⟩
    rw [mul_diagonal, diagonal_mul, queryFourier_apply]
    split_ifs <;> simp_all [p, p']
  -- The Kraus operator in the standard basis is the phase-basis one conjugated by `F`.
  have hK : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (1 - G)) * compressedOracle X Y *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G) = Fᴴ * (blockOf B * F) := by
    rw [← hK', compressedOracle_eq_conj_phaseOracle]
    simp only [← Matrix.mul_assoc]
    rw [one_kronecker_mul_conjTranspose_queryFourier]
    simp only [Matrix.mul_assoc]
    rw [queryFourier_mul_one_kronecker]
  have hσ : (MatrixMap.conj F ρ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hρ.mul_mul_conjTranspose_same F
  have htrF : ∀ τ, (MatrixMap.conj Fᴴ τ).trace = τ.trace := fun τ ↦ by
    rw [MatrixMap.trace_conj_apply, conjTranspose_conjTranspose, queryFourier_mul_conjTranspose,
      Matrix.one_mul]
  have htrF' : ∀ τ, (MatrixMap.conj F τ).trace = τ.trace := fun τ ↦ by
    rw [MatrixMap.trace_conj_apply, conjTranspose_queryFourier_mul, Matrix.one_mul]
  have hrw : (QuantumRuntime.rowWeight (fun q : X × Y ↦ (T q.1).isSome) ρ).toReal =
      (MatrixMap.conj P ρ).trace.re := by
    rw [QuantumRuntime.rowWeight, ENNReal.toReal_ofReal]
    rw [MatrixMap.conj_apply]
    exact (hρ.mul_mul_conjTranspose_same _).trace_re_nonneg
  have hPσ : (MatrixMap.conj P' (MatrixMap.conj F ρ)).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same P'
  have heq : (MatrixMap.conj P' (MatrixMap.conj F ρ)).trace = (MatrixMap.conj P ρ).trace := by
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← hFP, MatrixMap.conj_mul,
      LinearMap.comp_apply, htrF']
  rw [hK, hrw, MatrixMap.conj_mul, LinearMap.comp_apply, htrF, MatrixMap.conj_mul,
    LinearMap.comp_apply, ← hBP, MatrixMap.conj_mul, LinearMap.comp_apply]
  refine (MatrixMap.re_trace_conj_le _ hPσ).trans ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_right hnorm
    (by rw [← heq]; exact hPσ.trace_re_nonneg)

end database

section stumble

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Stumbling on a target -/

/-- **Target fibres are label projectors.** The target projector at the cell `x` for the fibre of
a labelling `f` over `k` is the projector onto the databases whose cell `x` holds a value of
label `k`. With `Quantum.sum_labelProjector_map_apply` the target projectors of the fibres add up
to the projector onto the databases whose cell `x` is recorded. -/
theorem targetAt_preimage_eq_labelProjector {κ : Type*} [DecidableEq κ] (x : X) (f : Y → κ)
    (k : κ) :
    targetAt x (Finset.univ.filter (f · = k)) =
      labelProjector (fun D : Database X Y ↦ (D x).map f) (some k) := by
  ext D D'
  rw [targetAt, piKron_mulSingle_apply, cellTargetProjector, labelProjector, labelProjector]
  simp only [Matrix.one_apply, Finset.prod_boole]
  by_cases h : D = D'
  · subst h
    rcases hx : D x with _ | y <;> simp [hx]
  · rw [diagonal_apply_ne _ h]
    by_cases hx : D x = D' x
    · have hne : ¬ ∀ j ∈ Finset.univ.erase x, D j = D' j := fun h' ↦ h (funext fun j ↦ by
        by_cases hj : j = x
        · subst hj
          exact hx
        · exact h' j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      rw [ite_eq_right hne, mul_zero]
    · rw [diagonal_apply_ne _ hx, zero_mul]

/-- **Stumbling with the good projector.** On a positive semidefinite state with no component
along `|φ₀⟩` at the cell `x`, that is `ρ (1 ⊗ |φ₀⟩⟨φ₀|_x) = 0`, the weight outside the good
projector of `T` at `x` is at most `(1 - ε)⁻¹` times the weight on the values of `T` at `x`, with
`ε = |T| / |Y| < 1`. The register `A` beside the database is arbitrary. -/
theorem re_trace_one_sub_goodAt_le {A : Type*} [Fintype A] [DecidableEq A] [Nonempty Y]
    (x : X) (T : Finset Y) (hT : (T.card : ℝ) < Fintype.card Y)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : ρ.PosSemidef)
    (hV : ρ * ((1 : Matrix A A ℂ) ⊗ₖ uniformAt Y x) = 0) :
    (((1 : Matrix A A ℂ) ⊗ₖ (1 - piKron (Pi.mulSingle x (cellGoodProjector T)))) * ρ).trace.re ≤
      (1 - (T.card : ℝ) / Fintype.card Y)⁻¹ *
        (((1 : Matrix A A ℂ) ⊗ₖ targetAt x T) * ρ).trace.re := by
  set c : ℝ := (1 - (T.card : ℝ) / Fintype.card Y)⁻¹
  set U := cellUniformProjector Y
  set L : Matrix (Option Y) (Option Y) ℂ → Matrix (A × Database X Y) (A × Database X Y) ℂ :=
    fun K ↦ (1 : Matrix A A ℂ) ⊗ₖ piKron (Pi.mulSingle x K) with hLdef
  have hLmul : ∀ K K', L (K * K') = L K * L K' := fun K K' ↦ by
    simp only [L]
    rw [← piKron_mulSingle_mul, ← mul_kronecker_mul, Matrix.one_mul]
  have hLsub : ∀ K K', L (K - K') = L K - L K' := fun K K' ↦ by
    simp only [L]
    rw [← piKron_mulSingle_sub]
    ext ⟨a, d⟩ ⟨a', d'⟩
    simp [mul_sub]
  have hLsmul : ∀ (z : ℂ) K, L (z • K) = z • L K := fun z K ↦ by
    simp only [L]
    rw [piKron_mulSingle_smul, kronecker_smul]
  have hL1 : L 1 = 1 := by
    simp only [L]
    rw [piKron_mulSingle_one, one_kronecker_one]
  have hUat : IsStarProjection (uniformAt Y x) := isStarProjection_piKron fun j ↦ by
    by_cases hj : j = x
    · subst hj
      simpa using isStarProjection_cellUniformProjector
    · simp [Pi.mulSingle_eq_of_ne hj]
  have hLQ : L (1 - U) = 1 - (1 : Matrix A A ℂ) ⊗ₖ uniformAt Y x := by
    rw [hLsub, hL1]
    rfl
  have hQ : IsStarProjection (L (1 - U)) := by
    rw [hLQ]
    exact (isStarProjection_one_kronecker hUat).one_sub
  have hQr : ρ * L (1 - U) = ρ := by
    rw [hLQ, Matrix.mul_sub, Matrix.mul_one, hV, sub_zero]
  have hQl : L (1 - U) * ρ = ρ := by
    have h := congrArg conjTranspose hQr
    rwa [conjTranspose_mul, hρ.isHermitian.eq, ← star_eq_conjTranspose,
      hQ.isSelfAdjoint.star_eq] at h
  have hsand : ∀ K, (L (1 - U) * L K * L (1 - U) * ρ).trace = (L K * ρ).trace := fun K ↦ by
    rw [Matrix.mul_assoc (L (1 - U) * L K), hQl, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hQr]
  have hpos : (L ((c : ℂ) • ((1 - U) * cellTargetProjector T * (1 - U)) -
      (1 - U) * (1 - cellGoodProjector T) * (1 - U))).PosSemidef := by
    refine PosSemidef.one.kronecker (posSemidef_piKron fun j ↦ ?_)
    by_cases hj : j = x
    · subst hj
      simp only [Pi.mulSingle_eq_same]
      exact posSemidef_cellStumble T hT
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact PosSemidef.one
  have h0 := hpos.trace_mul_re_nonneg hρ
  rw [hLsub, hLsmul, hLmul, hLmul, hLmul, hLmul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, hsand, hsand, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h0
  have e₁ : L (1 - cellGoodProjector T) =
      (1 : Matrix A A ℂ) ⊗ₖ (1 - piKron (Pi.mulSingle x (cellGoodProjector T))) := by
    rw [one_sub_piKron_mulSingle]
  have e₂ : L (cellTargetProjector T) = (1 : Matrix A A ℂ) ⊗ₖ targetAt x T := rfl
  rw [e₁, e₂] at h0
  linarith

/-- **Adding targets.** If `T'` keeps every target of `T` and gives targets to some cells without
one, then the weight outside the good projector of `T'` is at most the weight outside the good
projector of `T` plus, for each newly targeted cell, the weight outside its one-cell factor. -/
theorem re_trace_one_sub_goodProjector_le_add {A : Type*} [Fintype A] [DecidableEq A]
    (T T' : X → Option (Finset Y)) (hext : ∀ x t, T x = some t → T' x = some t)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : ρ.PosSemidef) :
    (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector T')) * ρ).trace.re ≤
      (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector T)) * ρ).trace.re +
        ∑ x ∈ Finset.univ.filter (fun x ↦ T x = none ∧ (T' x).isSome),
          (((1 : Matrix A A ℂ) ⊗ₖ (1 - piKron (Pi.mulSingle x (goodCell (T' x))))) *
            ρ).trace.re := by
  set w : Matrix (Database X Y) (Database X Y) ℂ → ℝ :=
    fun K ↦ (((1 : Matrix A A ℂ) ⊗ₖ (1 - K)) * ρ).trace.re
  have key : ∀ s : Finset X, (∀ x ∈ s, T x = none) →
      w (goodProjector fun x ↦ if x ∈ s then T' x else T x) ≤
        w (goodProjector T) + ∑ x ∈ s, w (piKron (Pi.mulSingle x (goodCell (T' x)))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hs
      have hTa : T a = none := hs a (Finset.mem_insert_self a s)
      set G := goodProjector fun x ↦ if x ∈ s then T' x else T x
      set N := piKron (Pi.mulSingle a (goodCell (T' a)))
      have hGN : goodProjector (fun x ↦ if x ∈ insert a s then T' x else T x) = G * N := by
        simp only [G, N, goodProjector]
        rw [piKron_mul]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha, hTa]
        · simp [hj]
      have hcomm : Commute G N := by
        simp only [G, N, goodProjector]
        rw [Commute, SemiconjBy, piKron_mul, piKron_mul]
        congr 1
        funext j
        by_cases hj : j = a
        · subst hj
          simp [ha, hTa]
        · simp [Pi.mulSingle_eq_of_ne hj]
      have hG := isStarProjection_goodProjector (fun x ↦ if x ∈ s then T' x else T x)
      have hN : IsStarProjection N := isStarProjection_piKron fun j ↦ by
        by_cases hj : j = a
        · subst hj
          simpa using isStarProjection_goodCell (T' j)
        · simp [Pi.mulSingle_eq_of_ne hj]
      have h := MatrixMap.re_trace_mul_one_sub_mul_le (isStarProjection_one_kronecker (A := A) hG)
        (isStarProjection_one_kronecker hN) (commute_one_kronecker hcomm) hρ
      rw [← mul_kronecker_mul, Matrix.one_mul, ← one_kronecker_one_sub, ← one_kronecker_one_sub,
        ← one_kronecker_one_sub] at h
      have ih' := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
      simp only [w] at ih' ⊢
      rw [hGN, Finset.sum_insert ha]
      linarith
  have hs : ∀ x ∈ Finset.univ.filter (fun x ↦ T x = none ∧ (T' x).isSome), T x = none :=
    fun x hx ↦ (Finset.mem_filter.mp hx).2.1
  have hT' : (fun x ↦ if x ∈ Finset.univ.filter (fun x ↦ T x = none ∧ (T' x).isSome) then T' x
      else T x) = T' := by
    funext x
    by_cases hx : x ∈ Finset.univ.filter (fun x ↦ T x = none ∧ (T' x).isSome)
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
      rcases h : T x with _ | t
      · have h' := hx h
        rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
        exact h'.symm
      · exact (hext x t h).symm
  simpa only [hT'] using key _ hs

/-- **Releasing targets on fresh cells.** Let `f : Y → κ` be a labelling whose fibres all have
density `ε < 1`, let the cells of `rows` have no target under `T`, and let a positive semidefinite
state `ρ` have no component along `|φ₀⟩` at those cells. Giving every cell of `rows` the fibre of
a uniformly random label `k` as its target costs, on average over `k`, at most `ε / (1 - ε)` times
the recorded weight of the cells of `rows`:

`|κ|⁻¹ ∑ₖ tr ((1 - G[T, rows ↦ f⁻¹ k]) ρ)
  ≤ tr ((1 - G[T]) ρ) + ε / (1 - ε) ∑_{x ∈ rows} tr (rec_x ρ)`.

The proof combines `Quantum.re_trace_one_sub_goodProjector_le_add`,
`Quantum.re_trace_one_sub_goodAt_le` and the partition of the recorded values by the fibres of
`f` (`Quantum.targetAt_preimage_eq_labelProjector`). -/
theorem expect_re_trace_one_sub_goodProjector_release_le {A κ : Type*} [Fintype A]
    [DecidableEq A] [Fintype κ] [DecidableEq κ] [Nonempty Y] (f : Y → κ) (ε : ℝ) (hε : ε < 1)
    (hfib : ∀ k, ((Finset.univ.filter (f · = k)).card : ℝ) / Fintype.card Y = ε)
    (T : X → Option (Finset Y)) (rows : Finset X) (fresh : ∀ x ∈ rows, T x = none)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : ρ.PosSemidef)
    (hV : ∀ x ∈ rows, ρ * ((1 : Matrix A A ℂ) ⊗ₖ uniformAt Y x) = 0) :
    (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ,
        (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector
          (fun x ↦ if x ∈ rows then some (Finset.univ.filter (f · = k)) else T x))) * ρ).trace.re ≤
      (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector T)) * ρ).trace.re +
        ε / (1 - ε) * ∑ x ∈ rows,
          (((1 : Matrix A A ℂ) ⊗ₖ
            labelProjector (fun D : Database X Y ↦ (D x).isSome) true) * ρ).trace.re := by
  set a := (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector T)) * ρ).trace.re
  set t : X → κ → ℝ := fun x k ↦
    (((1 : Matrix A A ℂ) ⊗ₖ targetAt x (Finset.univ.filter (f · = k))) * ρ).trace.re
  set r : X → ℝ := fun x ↦ (((1 : Matrix A A ℂ) ⊗ₖ
    labelProjector (fun D : Database X Y ↦ (D x).isSome) true) * ρ).trace.re
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hFlt : ∀ k, ((Finset.univ.filter (f · = k)).card : ℝ) < Fintype.card Y := fun k ↦
    (div_lt_one hN).mp ((hfib k).trans_lt hε)
  have hk : ∀ k, (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector
      (fun x ↦ if x ∈ rows then some (Finset.univ.filter (f · = k)) else T x))) * ρ).trace.re ≤
        a + ∑ x ∈ rows, (1 - ε)⁻¹ * t x k := by
    intro k
    have hext : ∀ x t', T x = some t' →
        (if x ∈ rows then some (Finset.univ.filter (f · = k)) else T x) = some t' := by
      intro x t' h
      have hx : x ∉ rows := fun hx ↦ by simp [fresh x hx] at h
      rw [ite_eq_right hx, h]
    have h := re_trace_one_sub_goodProjector_le_add T _ hext hρ
    have hfilter : Finset.univ.filter (fun x ↦ T x = none ∧
        (if x ∈ rows then some (Finset.univ.filter (f · = k)) else T x).isSome) = rows := by
      ext x
      by_cases hx : x ∈ rows
      · simp [hx, fresh x hx]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, ite_false, iff_false,
          not_and]
        intro h0
        simp [h0]
    rw [hfilter] at h
    refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun x hx ↦ ?_))
    simp only [hx, ite_true, goodCell_some]
    have h' := re_trace_one_sub_goodAt_le x _ (hFlt k) hρ (hV x hx)
    rwa [hfib k] at h'
  have hsum : ∀ x, ∑ k, t x k = r x := fun x ↦ by
    simp only [t, r, targetAt_preimage_eq_labelProjector]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      ← sum_labelProjector_map_apply x f]
    congr 3
    ext ⟨b, d⟩ ⟨b', d'⟩
    simp [Matrix.sum_apply, Finset.mul_sum]
  have hcard : (Fintype.card κ : ℝ) * ε = 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    have h1 : (Fintype.card Y : ℝ) = ∑ k : κ, ((Finset.univ.filter (f · = k)).card : ℝ) := by
      rw [Finset.card_univ] at h
      exact_mod_cast h
    have h2 : ∀ k, ((Finset.univ.filter (f · = k)).card : ℝ) = ε * Fintype.card Y := fun k ↦ by
      rw [← hfib k, div_mul_cancel₀ _ hN.ne']
    rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    have : (Fintype.card κ : ℝ) * ε * Fintype.card Y = 1 * Fintype.card Y := by
      rw [one_mul, mul_assoc]
      exact h1.symm
    exact mul_right_cancel₀ hN.ne' this
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcard
    exact zero_ne_one hcard
  have hκ : (Fintype.card κ : ℝ)⁻¹ = ε := (eq_inv_of_mul_eq_one_right hcard).symm
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, (a + ∑ x ∈ rows, (1 - ε)⁻¹ * t x k) := by
        gcongr with k
        exact hk k
    _ = a + ε / (1 - ε) * ∑ x ∈ rows, r x := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hsum]
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul, hκ, div_eq_mul_inv]
        ring

end stumble

end Quantum
