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
act on the workspace alone. Full decompression has zero weight on
incomplete databases in every branch and at every query.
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

private theorem decompress_comp_compressTotalTable [Nonempty Y] :
    MatrixMap.conj (compressAll X Y) ∘ₗ compressTotalTable X Y =
      MatrixMap.conj (basisMatrix (Database.ofFun : (X → Y) → Database X Y)) := by
  rw [compressTotalTable, ← MatrixMap.conj_mul, ← Matrix.mul_assoc, compressAll_mul_self,
    Matrix.one_mul]

private theorem total_of_tabulate_ne_zero (σ : Matrix (X → Y) (X → Y) ℂ) {left right : Database X Y}
    (h : MatrixMap.conj (basisMatrix (Database.ofFun : (X → Y) → Database X Y)) σ left right
      ≠ 0) : (∀ x, left x ≠ none) ∧ ∀ x, right x ≠ none := by
  have support := (querySupportedOn_univ (fun _ : X → Y => ()) σ).conj
    (q' := id) (S' := {D : Database X Y | ∀ x, D x ≠ none})
    (K := basisMatrix (Database.ofFun : (X → Y) → Database X Y)) (fun d f hd _ => by
      have he : d = Database.ofFun f := by
        by_contra hn
        simp [basisMatrix_apply, hn] at hd
      subst d
      simp)
  exact support left right h

/-- After decompression, each nonzero row and column has a total table. -/
theorem CompressedTotalTable.decompress [Nonempty Y] {A : Type*}
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ) :
    QuerySupportedOn Prod.snd {D | ∀ x, D x ≠ none}
      ((MatrixMap.conj (compressAll X Y)).amplifyLeft A ρ) := by
  obtain ⟨σ, rfl⟩ := h
  intro left right hne
  rw [← LinearMap.comp_apply, ← MatrixMap.amplifyLeft_comp,
    decompress_comp_compressTotalTable, MatrixMap.amplifyLeft_apply] at hne
  exact total_of_tabulate_ne_zero _ hne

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

private theorem compressTotalTable_step (i : (qromSpec X Y).Port)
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
      I compressTotalTable_step program leaf) σ⟩

/-- At each call the range witness remains valid with the spectator kept in its original
position beside the exposed query and database. -/
theorem CompressedTotalTable.forallQueries_compressedRuntime (I : L.Interp)
    (program : QuantumComp L (qromSpec X Y) Z A)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ) :
    (compressedRuntime X Y).ForallQueries I
      (fun i E state => ∃ σ, state =
        ((compressTotalTable X Y).amplifyLeft ((qromSpec X Y).In i)).amplify E σ)
      program ρ := by
  induction program using QuantumComp.inductionOn with
  | pure U y => trivial
  | primBind U o k ih =>
    intro b
    apply ih b
    obtain ⟨σ, rfl⟩ := h
    refine ⟨(((I o).frame (purifiedRuntime X Y).D).branch b) σ, ?_⟩
    simp only [DSubInstrument.branch_frame_apply]
    exact LinearMap.congr_fun (MatrixMap.amplify_comp_amplifyLeft ((I o).branch b)
      (compressTotalTable X Y)) σ
  | queryBind U i E e k ih =>
    obtain ⟨σ, rfl⟩ := h
    constructor
    · refine ⟨(SubInstrument.relabel (QuantumRuntime.queryEquivIn e
        (purifiedRuntime X Y).D)).branch () σ, ?_⟩
      exact LinearMap.congr_fun
        (QuantumRuntime.intertwines_relabel_queryEquivIn (compressTotalTable X Y) e ()) σ
    · intro r
      apply ih r
      refine ⟨((purifiedRuntime X Y).queryStep i E e).branch r σ, ?_⟩
      exact LinearMap.congr_fun (QuantumRuntime.intertwines_queryStep
        (R₁ := purifiedRuntime X Y) (R₂ := compressedRuntime X Y) (V := compressTotalTable X Y)
        (fun r => compressTotalTable_step i r) E e r) σ

/-- Every call of the compressed program sees a total database after decompression.
The operator includes the query workspace, private database and spectator. -/
theorem forallQueries_decompress_compressedRuntime (I : L.Interp)
    (program : QuantumComp L (qromSpec X Y) Z A) (initial : SubState A) :
    (compressedRuntime X Y).ForallQueries I
      (fun i E state =>
        QuerySupportedOn (fun p => p.1.2) {D | ∀ x, D x ≠ none}
          (((MatrixMap.conj (compressAll X Y)).amplifyLeft
            ((qromSpec X Y).In i)).amplify E state))
      program (initial.prod (compressedRuntime X Y).init).matrix := by
  apply QuantumRuntime.ForallQueries.mono I
    _ (CompressedTotalTable.forallQueries_compressedRuntime I program
      (compressedTotalTable_prod_init initial))
  rintro i E _ ⟨σ, rfl⟩ left right hne
  rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp, ← MatrixMap.amplifyLeft_comp,
    decompress_comp_compressTotalTable, MatrixMap.amplify_apply,
    MatrixMap.amplifyLeft_apply] at hne
  exact total_of_tabulate_ne_zero _ hne

/-- At each incoming query, decompressing any selected database cell exposes a present
answer, with the workspace and spectator retained. -/
theorem forallQueries_decompressAt_compressedRuntime (I : L.Interp)
    (program : QuantumComp L (qromSpec X Y) Z A) (initial : SubState A) :
    (compressedRuntime X Y).ForallQueries I
      (fun i E state => ∀ x : X,
        QuerySupportedOn (fun p => p.1.2 x) {u | u ≠ none}
          (((MatrixMap.conj (compressAt Y x)).amplifyLeft
            ((qromSpec X Y).In i)).amplify E state))
      program (initial.prod (compressedRuntime X Y).init).matrix := by
  apply QuantumRuntime.ForallQueries.mono I
    _ (CompressedTotalTable.forallQueries_compressedRuntime I program
      (compressedTotalTable_prod_init initial))
  rintro i E _ ⟨σ, rfl⟩ x left right hne
  rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp, ← MatrixMap.amplifyLeft_comp,
    decompressAt_comp_compressTotalTable, MatrixMap.amplify_apply,
    MatrixMap.amplifyLeft_apply] at hne
  exact addressedCell_of_tabulate_ne_zero x _ hne

end Quantum
