/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Compressed.Equivalence
import VCVio.Quantum.Oracle.Compressed.Parallel

/-!
# Total-table support of a compressed random oracle

A compressed runtime starts in the image of the total-function register. Its
oracle steps intertwine with the total-function runtime, and local operations
act on the workspace alone, so every branch keeps total-table support.
Decompressing a single cell of such an operator exposes a present answer at
that address.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

universe u v w

variable (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Tabulate a total-function state and compress each of its cells. -/
noncomputable def compressTotalTable : MatrixMap (X → Y) (Database X Y) :=
  MatrixMap.conj (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y))

variable {X Y}

/-- The joint operator comes from a total-function register by compression of the private
database. The workspace may be entangled with that register. -/
def CompressedTotalTable {A : Type*} (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) : Prop :=
  ∃ σ, ρ = (compressTotalTable X Y).amplifyLeft A σ

/-- A joint operator has the total-table form exactly when it is the compression of an operator
on the workspace and a total-function register. -/
theorem compressedTotalTable_iff {A : Type*} {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} :
    CompressedTotalTable ρ ↔ ∃ σ, ρ = (compressTotalTable X Y).amplifyLeft A σ := by
  rw [CompressedTotalTable]

private theorem tabulatedCell_eq_of_ne_zero [Nonempty Y] (x : X)
    {left : Database X Y} {table : X → Y}
    (h : ((compressAt Y x * compressAll X Y) * basisMatrix
      (Database.ofFun : (X → Y) → Database X Y)) left table ≠ 0) :
    left x = some (table x) := by
  rw [mul_basisMatrix_apply, compressAt, compressAll, piKron_mul, piKron_apply] at h
  by_contra ne
  apply h
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  simp [Pi.mulSingle_eq_same, cellCompress_mul_self, ne]

private theorem addressedCell_of_tabulate_ne_zero [Nonempty Y] (x : X)
    (σ : Matrix (X → Y) (X → Y) ℂ) {left right : Database X Y}
    (h : MatrixMap.conj ((compressAt Y x * compressAll X Y) * basisMatrix
      (Database.ofFun : (X → Y) → Database X Y)) σ left right ≠ 0) :
    left x ≠ none ∧ right x ≠ none := by
  have support := (querySupportedOn_univ (fun _ : X → Y => ()) σ).conj
    (q' := fun d : Database X Y => d x) (S' := {u | u ≠ none})
    (K := (compressAt Y x * compressAll X Y) * basisMatrix
      (Database.ofFun : (X → Y) → Database X Y))
    (fun d table he _ => by simp [tabulatedCell_eq_of_ne_zero x he])
  exact support left right h

private theorem decompressAt_comp_compressTotalTable (x : X) :
    MatrixMap.conj (compressAt Y x) ∘ₗ compressTotalTable X Y =
      MatrixMap.conj ((compressAt Y x * compressAll X Y) * basisMatrix
        (Database.ofFun : (X → Y) → Database X Y)) := by
  rw [compressTotalTable, ← MatrixMap.conj_mul, ← Matrix.mul_assoc]

/-- Decompressing the selected cell alone exposes a present answer at that address. -/
theorem CompressedTotalTable.decompressAt [Nonempty Y] {A : Type*} (x : X)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ) :
    QuerySupportedOn (fun p => p.2 x) {u | u ≠ none}
      ((MatrixMap.conj (compressAt Y x)).amplifyLeft A ρ) := by
  obtain ⟨σ, rfl⟩ := h
  intro left right hne
  rw [← LinearMap.comp_apply, ← MatrixMap.amplifyLeft_comp,
    decompressAt_comp_compressTotalTable, MatrixMap.amplifyLeft_apply] at hne
  exact addressedCell_of_tabulate_ne_zero x _ hne

/-- The empty compressed database represents the uniform total-function register. -/
theorem compressedTotalTable_prod_init [AddCommGroup Y] {A : QReg} (ρ : SubState A) :
    CompressedTotalTable (ρ.prod (compressedRuntime X Y).init).matrix := by
  refine ⟨ρ.matrix ⊗ₖ (uniformFunctionState X Y).matrix, ?_⟩
  rw [SubState.matrix_prod, compressedRuntime_init, MatrixMap.amplifyLeft_kronecker,
    compressTotalTable, conj_compressAll_mul_basisMatrix_uniformFunctionState]

variable [AddCommGroup Y]
  {L : LocalSig.{u, v}} {Z : QReg → Type w} {A : QReg}

/-- Every branch of a call of the compressed oracle intertwines with the same branch of the
purified oracle through the compression of total tables. -/
theorem intertwines_compressTotalTable_step (i : (qromSpec X Y).Port)
    (r : (qromSpec X Y).Result i) :
    ((compressedRuntime X Y).step i).branch r ∘ₗ
        (compressTotalTable X Y).amplifyLeft ((qromSpec X Y).In i) =
      (compressTotalTable X Y).amplifyLeft ((qromSpec X Y).Out i) ∘ₗ
        ((purifiedRuntime X Y).step i).branch r :=
  intertwines_purifiedRuntime_compressedRuntime_step i r

/-- Every branch of a compressed execution preserves total-table support. -/
theorem CompressedTotalTable.run_compressedRuntime (I : L.Interp)
    (program : QuantumComp L (qromSpec X Y) Z A)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ)
    (leaf : Σ U, Z U) :
    CompressedTotalTable (((compressedRuntime X Y).run I program).branch leaf ρ) := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨((purifiedRuntime X Y).run I program).branch leaf σ,
    LinearMap.congr_fun (QuantumRuntime.simulation
      (R₁ := purifiedRuntime X Y) (R₂ := compressedRuntime X Y) (V := compressTotalTable X Y)
      I intertwines_compressTotalTable_step program leaf) σ⟩

end Quantum
