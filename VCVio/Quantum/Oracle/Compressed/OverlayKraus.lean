/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Overlay
public import VCVio.Quantum.Oracle.Compressed.Equivalence
public import VCVio.Quantum.Comp.RowWeight

/-!
# Overlaid calls to the compressed oracle as Kraus operators

An overlaid call `Quantum.AdditiveOracle.overlayCall address over` makes one base query. Against
the compressed runtime its only branch is conjugation by one operator on the input register and
the database, `Quantum.AdditiveOracle.overlayCompressedKraus`: the overlay preparation, the
compressed oracle beside the private register, and the adjoint of the overlay encoding.

## Main definitions

* `Quantum.AdditiveOracle.overlayCompressedKraus address over`: the Kraus operator of an
  overlaid call to the compressed oracle.

## Main statements

* `branch_run₂_overlayCall_compressedRuntime`: the run of an overlaid call conjugates by it.
* `overlayCompressedKraus_eq`: it is the standard oracle of the overlaid tables conjugated by the
  compression of every cell; hence it is an isometry
  (`conjTranspose_overlayCompressedKraus_mul_self`) and a contraction
  (`l2_opNorm_overlayCompressedKraus_le_one`), and with no overlay and the identity
  address it is the compressed oracle (`overlayCompressedKraus_id_none`).
* `overlayCompressedKraus_fst_apply`: a call on `X × E` whose address and overlay read only `X`
  is the call on `X` beside the identity on `E`.
* `commute_overlayCompressedKraus_one_kronecker`: it commutes with every database operator that
  commutes with the compressed oracle.
* `commute_overlayCompressedKraus_rowProjector_kronecker_one` and
  `overlayCompressedKraus_mul_one_sub_rowProjector_kronecker_one_eq`: it is controlled by the
  queried input, and two overlays agreeing off a set of inputs give the same operator off the
  rows of that set.
* `re_trace_conj_one_kronecker_mul_overlayCompressedKraus_mul_le`: a trace bound for the
  compressed oracle sandwiched between database operators, charged on base-address rows,
  transfers to the overlaid call, charged on the inputs with those base addresses.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Quantum.AdditiveOracle

private theorem kronecker_one_eq_blockDiagonal {m n o : Type*} [DecidableEq o]
    (A : Matrix m n ℂ) : A ⊗ₖ (1 : Matrix o o ℂ) = blockDiagonal fun _ => A := by
  ext ⟨i, d⟩ ⟨j, d'⟩
  rw [kroneckerMap_apply, blockDiagonal_apply', Matrix.one_apply]
  split_ifs <;> simp

private theorem oracleUnitary_mul_rowProjector {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (h : X → Y) (p : X → Prop) [DecidablePred p] :
    oracleUnitary h * QuantumRuntime.rowProjector (fun q : X × Y => p q.1) =
      QuantumRuntime.rowProjector (fun q : X × Y => p q.1) * oracleUnitary h := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [QuantumRuntime.rowProjector, mul_diagonal, diagonal_mul, oracleUnitary, basisMatrix_apply,
    oracleEquiv_apply]
  by_cases hx : x = x'
  · subst hx
    exact mul_comm _ _
  · simp [hx]

private theorem oracleUnitary_mul_rowProjector_congr {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {h₁ h₂ : X → Y} (p : X → Prop)
    [DecidablePred p] (agree : ∀ x, p x → h₁ x = h₂ x) :
    oracleUnitary h₁ * QuantumRuntime.rowProjector (fun q : X × Y => p q.1) =
      oracleUnitary h₂ * QuantumRuntime.rowProjector (fun q : X × Y => p q.1) := by
  ext m ⟨x, y⟩
  rw [QuantumRuntime.rowProjector, mul_diagonal, mul_diagonal]
  by_cases hp : p x
  · have same : oracleEquiv h₁ (x, y) = oracleEquiv h₂ (x, y) := by
      simp [oracleEquiv_apply, agree x hp]
    rw [oracleUnitary, oracleUnitary, basisMatrix_apply, basisMatrix_apply, same]
  · simp [hp]

private theorem one_kronecker_mul_mul_one_kronecker_apply {I T : Type} [Fintype I]
    [DecidableEq I] [Fintype T] (C : Matrix T T ℂ) (M : Matrix (I × T) (I × T) ℂ)
    (i i' : I) (d d' : T) :
    (((1 : Matrix I I ℂ) ⊗ₖ C) * M * ((1 : Matrix I I ℂ) ⊗ₖ C)) (i, d) (i', d') =
      ∑ d₂, ∑ d₁, C d d₁ * M (i, d₁) (i', d₂) * C d₂ d' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul]
  simp [Matrix.one_apply, mul_assoc]

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- The bijection exposing the base query and the database of an overlaid call, with the
private register as spectator. -/
private abbrev baseEquiv : ((Z × Y) × (X × Y)) × Database Z Y ≃
    ((Z × Y) × Database Z Y) × (X × Y) :=
  QuantumRuntime.queryEquivIn (Equiv.refl _) (Database Z Y)

/-- An operator on the base query and the database, acting on an overlaid call with the private
register as spectator. -/
private noncomputable def baseLift
    (B : Matrix ((Z × Y) × Database Z Y) ((Z × Y) × Database Z Y) ℂ) :
    Matrix (((Z × Y) × (X × Y)) × Database Z Y) (((Z × Y) × (X × Y)) × Database Z Y) ℂ :=
  (B ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)).submatrix baseEquiv baseEquiv

private theorem baseLift_mul (B C : Matrix ((Z × Y) × Database Z Y) ((Z × Y) × Database Z Y) ℂ) :
    baseLift (X := X) (B * C) = baseLift B * baseLift C := by
  rw [baseLift, baseLift, baseLift, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype X] [Fintype Y] [Fintype Z] in
private theorem baseLift_one_kronecker (G : Matrix (Database Z Y) (Database Z Y) ℂ) :
    baseLift (X := X) ((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ G) = 1 ⊗ₖ G := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  change (1 : Matrix (Z × Y) (Z × Y) ℂ) a a' * G d d' * (1 : Matrix (X × Y) (X × Y) ℂ) b b' =
    (1 : Matrix ((Z × Y) × (X × Y)) ((Z × Y) × (X × Y)) ℂ) (a, b) (a', b') * G d d'
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private theorem baseLift_eq_basisMatrix
    (B : Matrix ((Z × Y) × Database Z Y) ((Z × Y) × Database Z Y) ℂ) :
    baseLift (X := X) B =
      basisMatrix (QuantumRuntime.queryEquivOut (Z × Y) (Database Z Y) (X × Y)) *
        (B ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * basisMatrix baseEquiv := by
  ext i j
  rw [mul_basisMatrix_apply, basisMatrix_equiv_mul_apply]
  rfl

variable [AddCommGroup Y]

omit [Fintype X] [Fintype Y] in
private theorem baseLift_standardOracle :
    baseLift (X := X) (standardOracle Z Y) = blockDiagonal fun D : Database Z Y =>
      oracleUnitary (Database.lookup D) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ) := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  change standardOracle Z Y (a, d) (a', d') * (1 : Matrix (X × Y) (X × Y) ℂ) b b' = _
  rw [standardOracle_apply, standardOracleEquiv_apply, blockDiagonal_apply', kroneckerMap_apply,
    oracleUnitary, basisMatrix_apply]
  by_cases hd : d = d' <;> simp [hd]

omit [Fintype X] [Fintype Y] [DecidableEq Z] in
private theorem tableOracle_eq_blockDiagonal (read : Database Z Y → X → Y) :
    tableOracle read = blockDiagonal fun D => oracleUnitary (read D) := by
  ext ⟨m, d⟩ ⟨m', d'⟩
  rw [tableOracle_apply, tableOracleEquiv_apply, blockDiagonal_apply', oracleUnitary,
    basisMatrix_apply]
  by_cases hd : d = d' <;> simp [hd]

/-- The Kraus operator of an overlaid call to the compressed oracle: the overlay preparation,
the compressed oracle on the base query and the database, and the adjoint of the overlay
encoding. -/
noncomputable def overlayCompressedKraus (address : X → Z) (over : X → Option Y) :
    Matrix ((X × Y) × Database Z Y) ((X × Y) × Database Z Y) ℂ :=
  ((overlayEncoding address over)ᴴ ⊗ₖ (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) *
    baseLift (compressedOracle Z Y) *
      (overlayPreparation address over ⊗ₖ (1 : Matrix (Database Z Y) (Database Z Y) ℂ))

/-- An overlaid call against the compressed runtime conjugates by its Kraus operator. -/
theorem branch_run₂_overlayCall_compressedRuntime (address : X → Z) (over : X → Option Y)
    (u : Unit) :
    ((compressedRuntime Z Y).run₂ .instruments (overlayCall address over)).branch u =
      MatrixMap.conj (overlayCompressedKraus address over) := by
  rw [run₂_overlayCall_eq]
  refine LinearMap.ext fun ρ => ?_
  simp only [DSubInstrument.branch_bind_unit, DSubInstrument.branch_frame_apply,
    LinearMap.comp_apply, branch_overlayDecoding, SubInstrument.branch_ofIsometry_apply,
    MatrixMap.amplify_conj]
  rw [QuantumRuntime.queryStep_branch_apply, overlayCompressedKraus, baseLift_eq_basisMatrix]
  simp only [MatrixMap.conj_mul, LinearMap.comp_apply, DSubInstrument.branch_frame_apply,
    SubInstrument.branch_relabel, branch_compressedQuery_apply,
    MatrixMap.amplify_conj]

/-- **Structure of an overlaid compressed call.** An overlaid call to the compressed oracle is
the standard oracle of the overlaid tables `x ↦ over x` or `D (address x)`, read with `⊥` as zero,
conjugated by the compression of every cell. -/
theorem overlayCompressedKraus_eq (address : X → Z) (over : X → Option Y) :
    overlayCompressedKraus address over =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll Z Y) *
        tableOracle (fun (D : Database Z Y) x => (over x).getD (Database.lookup D (address x))) *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll Z Y) := by
  have core : ((overlayEncoding address over)ᴴ ⊗ₖ (1 : Matrix (Database Z Y) _ ℂ)) *
      baseLift (standardOracle Z Y) *
        (overlayPreparation address over ⊗ₖ (1 : Matrix (Database Z Y) _ ℂ)) =
      tableOracle (fun (D : Database Z Y) x => (over x).getD (Database.lookup D (address x))) := by
    rw [kronecker_one_eq_blockDiagonal, kronecker_one_eq_blockDiagonal, baseLift_standardOracle,
      ← blockDiagonal_mul, ← blockDiagonal_mul, tableOracle_eq_blockDiagonal]
    congr 1
    funext D
    rw [Matrix.mul_assoc,
      conjTranspose_overlayEncoding_mul_oracleUnitary_kronecker_one_mul_overlayPreparation]
  rw [overlayCompressedKraus, compressedOracle, baseLift_mul, baseLift_mul, baseLift_one_kronecker,
    ← core]
  simp only [Matrix.mul_assoc]
  rw [← kronecker_one_mul_one_kronecker (overlayPreparation address over),
    ← Matrix.mul_assoc ((overlayEncoding address over)ᴴ ⊗ₖ _), kronecker_one_mul_one_kronecker]
  simp only [Matrix.mul_assoc]

/-- An overlaid compressed call is an isometry. -/
theorem conjTranspose_overlayCompressedKraus_mul_self (address : X → Z) (over : X → Option Y) :
    (overlayCompressedKraus address over)ᴴ * overlayCompressedKraus address over = 1 := by
  set C := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll Z Y
  have hC : Cᴴ = C := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAll]
  have hCC : C * C = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  rw [overlayCompressedKraus_eq, conjTranspose_mul, conjTranspose_mul, hC]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C C, hCC, Matrix.one_mul, ← Matrix.mul_assoc (tableOracle _)ᴴ,
    conjTranspose_tableOracle_mul_self, Matrix.one_mul, hCC]

/-- An overlaid compressed call is a contraction. -/
theorem l2_opNorm_overlayCompressedKraus_le_one (address : X → Z) (over : X → Option Y) :
    ‖overlayCompressedKraus address over‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (conjTranspose_overlayCompressedKraus_mul_self ..)

/-- With no overlay and the identity address, the overlaid compressed call is the compressed
oracle. -/
theorem overlayCompressedKraus_id_none :
    overlayCompressedKraus (id : Z → Z) (fun _ => (none : Option Y)) = compressedOracle Z Y := by
  rw [overlayCompressedKraus_eq, compressedOracle]
  rfl

/-- **Spectator coordinates of an overlaid call.** When the address and the overlay of a call on
`X × E` depend only on the `X` coordinate, its Kraus operator acts as the identity on the `E`
coordinate and as the Kraus operator of the call on `X` otherwise. -/
theorem overlayCompressedKraus_fst_apply {E : Type} [Fintype E] [DecidableEq E]
    (address : X → Z) (over : X → Option Y) (x x' : X) (e e' : E) (y y' : Y)
    (d d' : Database Z Y) :
    overlayCompressedKraus (fun p : X × E => address p.1) (fun p => over p.1)
        (((x, e), y), d) (((x', e'), y'), d') =
      if e = e' then overlayCompressedKraus address over ((x, y), d) ((x', y'), d') else 0 := by
  rw [overlayCompressedKraus_eq, overlayCompressedKraus_eq,
    one_kronecker_mul_mul_one_kronecker_apply, one_kronecker_mul_mul_one_kronecker_apply]
  simp only [tableOracle_apply, tableOracleEquiv_apply, oracleEquiv_apply, Prod.mk.injEq]
  by_cases he : e = e'
  · subst he
    simp only [ite_true]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp_all
  · simp [he]

/-- An overlaid compressed call commutes with every database operator that commutes with the
compressed oracle. -/
theorem commute_overlayCompressedKraus_one_kronecker (address : X → Z) (over : X → Option Y)
    {M : Matrix (Database Z Y) (Database Z Y) ℂ}
    (hM : Commute (compressedOracle Z Y) ((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ M)) :
    Commute (overlayCompressedKraus address over) ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M) := by
  have lift : Commute (baseLift (X := X) (compressedOracle Z Y)) (1 ⊗ₖ M) := by
    rw [Commute, SemiconjBy, ← baseLift_one_kronecker, ← baseLift_mul, ← baseLift_mul, hM.eq]
  rw [Commute, SemiconjBy, overlayCompressedKraus]
  simp only [Matrix.mul_assoc]
  rw [kronecker_one_mul_one_kronecker (overlayPreparation address over) M,
    ← Matrix.mul_assoc (baseLift _), lift.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((overlayEncoding address over)ᴴ ⊗ₖ _), kronecker_one_mul_one_kronecker]
  simp only [Matrix.mul_assoc]

private theorem commute_tableOracle_rowProjector (read : Database Z Y → X → Y)
    (p : X → Prop) [DecidablePred p] :
    Commute (tableOracle read) (QuantumRuntime.rowProjector (fun q : X × Y => p q.1) ⊗ₖ
      (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) := by
  rw [Commute, SemiconjBy, tableOracle_eq_blockDiagonal, kronecker_one_eq_blockDiagonal,
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext D
  exact oracleUnitary_mul_rowProjector _ p

/-- **Row control.** An overlaid compressed call commutes with the projector onto the inputs
satisfying a predicate. -/
theorem commute_overlayCompressedKraus_rowProjector_kronecker_one (address : X → Z)
    (over : X → Option Y) (p : X → Prop) [DecidablePred p] :
    Commute (overlayCompressedKraus address over)
      (QuantumRuntime.rowProjector (fun q : X × Y => p q.1) ⊗ₖ
        (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) := by
  have hC : Commute ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll Z Y)
      (QuantumRuntime.rowProjector (fun q : X × Y => p q.1) ⊗ₖ
        (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) :=
    (kronecker_one_mul_one_kronecker _ _).symm
  rw [overlayCompressedKraus_eq]
  exact (hC.mul_left (commute_tableOracle_rowProjector _ p)).mul_left hC

/-- **Agreement off a row set.** Overlays that agree off the inputs satisfying `p` give overlaid
compressed calls that agree off the rows of those inputs. -/
theorem overlayCompressedKraus_mul_one_sub_rowProjector_kronecker_one_eq (address : X → Z)
    {over₁ over₂ : X → Option Y} (p : X → Prop) [DecidablePred p]
    (agree : ∀ x, ¬ p x → over₁ x = over₂ x) :
    overlayCompressedKraus address over₁ *
        (1 - QuantumRuntime.rowProjector (fun q : X × Y => p q.1) ⊗ₖ
          (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) =
      overlayCompressedKraus address over₂ *
        (1 - QuantumRuntime.rowProjector (fun q : X × Y => p q.1) ⊗ₖ
          (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) := by
  have hT (over : X → Option Y) (agree' : ∀ x, ¬ p x → over x = over₂ x) :
      tableOracle (fun (D : Database Z Y) x => (over x).getD (Database.lookup D (address x))) *
          (QuantumRuntime.rowProjector (fun q : X × Y => ¬ p q.1) ⊗ₖ
            (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) =
        tableOracle (fun (D : Database Z Y) x => (over₂ x).getD (Database.lookup D (address x))) *
          (QuantumRuntime.rowProjector (fun q : X × Y => ¬ p q.1) ⊗ₖ
            (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) := by
    rw [tableOracle_eq_blockDiagonal, tableOracle_eq_blockDiagonal,
      kronecker_one_eq_blockDiagonal, ← blockDiagonal_mul, ← blockDiagonal_mul]
    congr 1
    funext D
    exact oracleUnitary_mul_rowProjector_congr (fun x => ¬ p x)
      (fun x hx => by rw [agree' x hx])
  rw [QuantumRuntime.one_sub_rowProjector_kronecker_one, overlayCompressedKraus_eq,
    overlayCompressedKraus_eq]
  simp only [Matrix.mul_assoc]
  rw [← kronecker_one_mul_one_kronecker, ← Matrix.mul_assoc (tableOracle _), hT over₁ agree]
  simp only [Matrix.mul_assoc]

/-- **Transition through the overlay.** A trace bound for the compressed oracle between two
database operators, charged on the rows whose base address satisfies `s`, transfers to the
overlaid call between the same operators, charged on the inputs whose base address satisfies
`s`. -/
theorem re_trace_conj_one_kronecker_mul_overlayCompressedKraus_mul_le (address : X → Z)
    (over : X → Option Y) (G G' : Matrix (Database Z Y) (Database Z Y) ℂ) (s : Z → Prop)
    [DecidablePred s] (c : ℝ)
    (base : ∀ ρ : Matrix ((Z × Y) × Database Z Y) ((Z × Y) × Database Z Y) ℂ, ρ.PosSemidef →
      (MatrixMap.conj (((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ G') * compressedOracle Z Y *
        ((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ G)) ρ).trace.re ≤
        c * (QuantumRuntime.rowWeight (fun q : Z × Y => s q.1) ρ).toReal)
    {σ : Matrix ((X × Y) × Database Z Y) ((X × Y) × Database Z Y) ℂ} (hσ : σ.PosSemidef) :
    (MatrixMap.conj (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G') *
        overlayCompressedKraus address over * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G)) σ).trace.re ≤
      c * (QuantumRuntime.rowWeight (fun q : X × Y => s (address q.1)) σ).toReal := by
  set B := ((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ G') * compressedOracle Z Y *
    ((1 : Matrix (Z × Y) (Z × Y) ℂ) ⊗ₖ G)
  set prep := SubInstrument.ofIsometry (overlayPreparation address over)
    (conjTranspose_overlayPreparation_mul_self address over)
  set τ := (prep.frame (Database Z Y)).branch () σ with hτdef
  have hτ : τ.PosSemidef := (prep.frame (Database Z Y)).posSemidef_branch_apply () hσ
  have factor : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G') * overlayCompressedKraus address over *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G) =
      ((overlayEncoding address over)ᴴ ⊗ₖ (1 : Matrix (Database Z Y) _ ℂ)) *
        (baseLift B * (overlayPreparation address over ⊗ₖ (1 : Matrix (Database Z Y) _ ℂ))) := by
    rw [overlayCompressedKraus, baseLift_mul, baseLift_mul, baseLift_one_kronecker,
      baseLift_one_kronecker]
    simp only [Matrix.mul_assoc]
    rw [kronecker_one_mul_one_kronecker, ← Matrix.mul_assoc ((1 : Matrix (X × Y) _ ℂ) ⊗ₖ G'),
      ← kronecker_one_mul_one_kronecker]
    simp only [Matrix.mul_assoc]
  have hτB : (MatrixMap.conj (baseLift B) τ).PosSemidef := hτ.mul_mul_conjTranspose_same _
  have decode := ((overlayDecoding address over).frame (Database Z Y)).trace_re_branch_apply_le ()
    hτB
  rw [DSubInstrument.branch_frame_apply, branch_overlayDecoding, MatrixMap.amplify_conj] at decode
  have hprep : MatrixMap.conj (overlayPreparation address over ⊗ₖ
      (1 : Matrix (Database Z Y) (Database Z Y) ℂ)) σ = τ := by
    rw [hτdef, DSubInstrument.branch_frame_apply, SubInstrument.branch_ofIsometry_apply,
      MatrixMap.amplify_conj]
  rw [factor, MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply,
    hprep]
  refine decode.trans ?_
  have middle : (MatrixMap.conj (baseLift B) τ).trace =
      (MatrixMap.conj B (QuantumRuntime.callInput (Equiv.refl ((Z × Y) × (X × Y)))
        (Database Z Y) τ)).trace := by
    rw [baseLift_eq_basisMatrix, MatrixMap.conj_mul, MatrixMap.conj_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, ← SubInstrument.branch_relabel,
      SubInstrument.trace_relabel_branch_apply,
      ← MatrixMap.amplify_conj, QuantumRuntime.callInput, LinearMap.comp_apply,
      ← LinearMap.comp_apply (MatrixMap.conj B), ← MatrixMap.traceRight_comp_amplify,
      LinearMap.comp_apply, MatrixMap.trace_traceRight, SubInstrument.branch_relabel]
  rw [middle]
  refine (base _ (QuantumRuntime.posSemidef_callInput _ hτ)).trans_eq ?_
  rw [QuantumRuntime.rowWeight_callInput]
  congr 2
  exact QuantumRuntime.rowWeight_frame_ofIsometry _ _ _ _
    (fun i j h => by rw [Equiv.refl_apply, overlayPreparation_apply_ne_zero address over h]) σ

end Quantum.AdditiveOracle
