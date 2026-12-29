/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.Combinators
public import VCVio.Quantum.Comp.HistoryHybrid

/-!
# Adjoining a fixed operator to a quantum register

Left amplification commutes with adjoining an operator up to the product associator.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

namespace MatrixMap

variable (D : Type*) {G : Type*}

/-- The map `ρ ↦ ρ ⊗ₖ M`, which adjoins the fixed operator `M` on a new right factor `G`. -/
@[expose] noncomputable def tensorRight (M : Matrix G G ℂ) : MatrixMap D (D × G) where
  toFun ρ := ρ ⊗ₖ M
  map_add' ρ τ := Matrix.add_kronecker ρ τ M
  map_smul' c ρ := by simp [Matrix.smul_kronecker]

variable {D}

/-- `tensorRight D M` sends `ρ` to `ρ ⊗ₖ M`. -/
@[simp]
theorem tensorRight_apply (M : Matrix G G ℂ) (ρ : Matrix D D ℂ) :
    tensorRight D M ρ = ρ ⊗ₖ M :=
  rfl

/-- The left amplification of `tensorRight D M` by `A` is the product `ρ ⊗ₖ M`, reassociated from
`(A × D) × G` to `A × (D × G)`. -/
theorem amplifyLeft_tensorRight_apply {A : Type*} (M : Matrix G G ℂ)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    (tensorRight D M).amplifyLeft A ρ =
      (ρ ⊗ₖ M).submatrix (Equiv.prodAssoc A D G).symm (Equiv.prodAssoc A D G).symm := by
  ext ⟨a, d, g⟩ ⟨a', d', g'⟩
  rfl

/-- A map `Φ` from `B × D` to `C × D`, framed by `G` after reassociation, sends `ρ ⊗ M` to
`Φ ρ ⊗ M`. -/
theorem amplify_assoc_amplifyLeft_tensorRight {B C : Type*} (Φ : MatrixMap (B × D) (C × D))
    (M : Matrix G G ℂ) (ρ : Matrix (B × D) (B × D) ℂ) :
    (Φ.amplify G (((tensorRight D M).amplifyLeft B ρ).submatrix (Equiv.prodAssoc B D G)
        (Equiv.prodAssoc B D G))).submatrix (Equiv.prodAssoc C D G).symm
        (Equiv.prodAssoc C D G).symm =
      (tensorRight D M).amplifyLeft C (Φ ρ) := by
  rw [amplifyLeft_tensorRight_apply, amplifyLeft_tensorRight_apply, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id, amplify_kronecker]

/-- On a product `ρ ⊗ τ`, the left amplification of `tensorRight D M` adjoins `M` to the right
factor: the result is `ρ ⊗ (τ ⊗ M)`. -/
theorem amplifyLeft_tensorRight_kronecker {A : Type*} (M : Matrix G G ℂ) (ρ : Matrix A A ℂ)
    (τ : Matrix D D ℂ) : (tensorRight D M).amplifyLeft A (ρ ⊗ₖ τ) = ρ ⊗ₖ (τ ⊗ₖ M) := by
  rw [amplifyLeft_kronecker, tensorRight_apply]

end MatrixMap

end Quantum
