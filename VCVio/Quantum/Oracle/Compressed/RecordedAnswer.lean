/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TotalTable
public import VCVio.Quantum.Oracle.ClassicalCalls
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# Repeating a basis read of a compressed random oracle

Reading an address projects the purified table onto its recorded answer. This
projection commutes with every intervening oracle program. A repeat read at the
same address therefore preserves the entire joint branch at that answer and
gives zero at every other answer.
-/

public section

open Matrix
open scoped Kronecker
namespace Quantum

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private def answerMask (x : X) (y : Y) : Matrix (X → Y) (X → Y) ℂ :=
  diagonal (fun t => if t x = y then 1 else 0)

private noncomputable def projectAnswer (x : X) (y : Y) := MatrixMap.conj (answerMask x y)

private noncomputable def emulatedTable (X Y : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    EmulatedOracle Unit (fun _ => QReg.of (X × Y)) where
  S := QReg.of (X → Y)
  init := uniformFunctionState X Y
  U _ := tableOracle id
  unitary _ := basisMatrix_perm_mem_unitaryGroup _

private noncomputable abbrev basisRead (B : QReg) (x : X) :=
  QComp.callBasis (spec := qromSpec X Y) () B (x, 0) (fun p _ => p.2)

private theorem purified_read (B : QReg) (x : X) (y : Y) :
    ((purifiedRuntime X Y).run₂ .instruments (basisRead B x)).branch y =
      (projectAnswer x y).amplifyLeft B := by
  let E := emulatedTable X Y
  change (E.toRuntime.run₂ .instruments (basisRead B x)).branch y = _
  rw [basisRead, E.branch_run₂_callBasis, Finset.sum_eq_single (x, y)]
  · simp only [ite_true, projectAnswer, MatrixMap.amplifyLeft_conj]
    have block : E.block () (x, y) (x, 0) = answerMask x y := by
      ext t s
      change tableOracle id ((x, y), t) ((x, 0), s) = _
      change (if ((x, y), t) = ((x, 0 + s x), s) then (1 : ℂ) else 0) =
        diagonal (fun u : X → Y => if u x = y then (1 : ℂ) else 0) t s
      change (if ((x, y), t) = ((x, 0 + s x), s) then (1 : ℂ) else 0) =
        (if t = s then (if t x = y then 1 else 0) else 0)
      by_cases eq : t = s
      · subst s
        simp [eq_comm]
      · simp [eq]
    rw [block]
    rfl
  · rintro ⟨w,z⟩ _ ne
    by_cases eq : z = y
    · subst z
      have hx : w ≠ x := fun e => ne (Prod.ext e rfl)
      have block : E.block () (w, y) (x, 0) = 0 := by
        ext t s
        change tableOracle id ((w, y), t) ((x, 0), s) = 0
        change (if ((w, y), t) = ((x, 0 + s x), s) then (1 : ℂ) else 0) = 0
        simp [hx]
      simp [block]
    · simp [eq]
  · simp

private theorem commute_table (x : X) (y : Y) :
    tableOracle (id : (X → Y) → X → Y) *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ answerMask x y) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ answerMask x y) * tableOracle id := by
  ext p q
  simp only [answerMask, ← diagonal_one, diagonal_kronecker_diagonal, one_mul,
    mul_diagonal, diagonal_mul, tableOracle_apply]
  by_cases h : p = tableOracleEquiv id q
  · subst p
    simp [tableOracleEquiv]
    rfl
  · simp [h]

private theorem projectAnswer_run {L : LocalSig} {Z : QReg → Type*} {A : QReg} (I : L.Interp)
    (p : QuantumComp L (qromSpec X Y) Z A) (leaf : Σ U, Z U) (x : X) (y : Y) :
    ((purifiedRuntime X Y).run I p).branch leaf ∘ₗ (projectAnswer x y).amplifyLeft A =
      (projectAnswer x y).amplifyLeft leaf.1 ∘ₗ ((purifiedRuntime X Y).run I p).branch leaf := by
  refine QuantumRuntime.simulation (R₁ := purifiedRuntime X Y) (R₂ := purifiedRuntime X Y)
    (V := projectAnswer x y) I ?_ p leaf
  intro i r
  dsimp only [purifiedRuntime]
  simp only [SubInstrument.branch_ofIsometry_apply, projectAnswer, MatrixMap.amplifyLeft_conj]
  have eq := congrArg (fun K => MatrixMap.conj K) (commute_table x y)
  simp only [MatrixMap.conj_mul] at eq
  exact eq

omit [AddCommGroup Y] in
private theorem mask_mul (x : X) (z y : Y) :
    answerMask x z * answerMask x y = if z = y then answerMask x y else 0 := by
  rw [answerMask, answerMask, diagonal_mul_diagonal]
  by_cases h : z = y
  · subst z
    simp
  · rw [ite_eq_right h, ← diagonal_zero]
    congr 1
    funext t
    by_cases ht : t x = y <;> simp [ht, Ne.symm h]

/-- A joint branch represents total tables whose answer at `x` is `y`. The
witness includes coherences between all such tables and the whole workspace. -/
def CompressedRecordedAnswer {A : Type*}
    (x : X) (y : Y) (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) : Prop :=
  ∃ σ, ρ = (compressTotalTable X Y).amplifyLeft A ((projectAnswer x y).amplifyLeft A σ)

private theorem recordedCellSupport (x : X) (y : Y) (σ : Matrix (X → Y) (X → Y) ℂ) :
    let K := (compressAt Y x * compressAll X Y) * basisMatrix
      (Database.ofFun : (X → Y) → Database X Y)
    QuerySupportedOn (fun d : Database X Y => d x) {some y}
      (MatrixMap.conj (K * answerMask x y) σ) := by
  intro K
  apply (querySupportedOn_univ (fun _ : X → Y => ()) σ).conj
  intro d t hit _
  rw [answerMask, mul_diagonal] at hit
  have addr := tabulatedCell_eq_of_ne_zero x (left := d) (table := t)
    (left_ne_zero_of_mul hit)
  have val : t x = y := by
    by_contra h
    simp [h] at hit
  simp [addr, val]

/-- Decompressing a recorded cell gives its recorded value on every nonzero
row and column of the joint operator, including off-diagonal coherences. -/
theorem CompressedRecordedAnswer.decompressAt {A : Type*}
    {x : X} {y : Y} {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (known : CompressedRecordedAnswer x y ρ) :
    QuerySupportedOn (fun p => p.2 x) {some y}
      ((MatrixMap.conj (compressAt Y x)).amplifyLeft A ρ) := by
  obtain ⟨σ, rfl⟩ := known
  intro l r hit
  rw [← LinearMap.comp_apply, ← MatrixMap.amplifyLeft_comp, decompressAt_comp_compressTotalTable,
    ← LinearMap.comp_apply, ← MatrixMap.amplifyLeft_comp, projectAnswer, ← MatrixMap.conj_mul,
    MatrixMap.amplifyLeft_apply] at hit
  exact recordedCellSupport x y _ _ _ hit

private theorem simulate_compressed {L : LocalSig} {Z : QReg → Type*} {A : QReg} (I : L.Interp)
    (p : QuantumComp L (qromSpec X Y) Z A) (leaf : Σ U, Z U)
    (σ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    ((compressedRuntime X Y).run I p).branch leaf ((compressTotalTable X Y).amplifyLeft A σ) =
      (compressTotalTable X Y).amplifyLeft leaf.1 (((purifiedRuntime X Y).run I p).branch leaf σ) :=
  LinearMap.congr_fun (QuantumRuntime.simulation (R₁ := purifiedRuntime X Y)
    (R₂ := compressedRuntime X Y) (V := compressTotalTable X Y) I compressTotalTable_step p leaf) σ

private theorem simulate_compressed₂ {A B : QReg} {α : Type}
    (p : QComp (qromSpec X Y) A B α) (z : α) (σ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    ((compressedRuntime X Y).run₂ .instruments p).branch z
        ((compressTotalTable X Y).amplifyLeft A σ) =
      (compressTotalTable X Y).amplifyLeft B
        (((purifiedRuntime X Y).run₂ .instruments p).branch z σ) := by
  rw [QuantumRuntime.branch_run₂, QuantumRuntime.branch_run₂]
  exact simulate_compressed .instruments p ⟨B, rfl, z⟩ σ

/-- The actual basis read installs its observed answer on any total-table input. -/
theorem CompressedTotalTable.record_read {B : QReg} {ρ : Matrix (B × Database X Y)
    (B × Database X Y) ℂ} (valid : CompressedTotalTable ρ) (x : X) (y : Y) :
    CompressedRecordedAnswer x y (((compressedRuntime X Y).run₂ .instruments
      (QComp.callBasis () B (x, 0) (fun p _ => p.2))).branch y ρ) := by
  obtain ⟨σ, rfl⟩ := valid
  refine ⟨σ, ?_⟩
  change ((compressedRuntime X Y).run₂ .instruments (basisRead B x)).branch y _ = _
  rw [simulate_compressed₂, purified_read]
  rfl

/-- Any intervening quantum program preserves the recorded answer on every
branch, even if it measures or changes the workspace or loses trace. -/
theorem CompressedRecordedAnswer.run {L : LocalSig} {Z : QReg → Type*} {A : QReg}
    {x : X} {y : Y} {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (recorded : CompressedRecordedAnswer x y ρ) (I : L.Interp)
    (p : QuantumComp L (qromSpec X Y) Z A) (leaf : Σ U, Z U) :
    CompressedRecordedAnswer x y (((compressedRuntime X Y).run I p).branch leaf ρ) := by
  obtain ⟨σ, rfl⟩ := recorded
  refine ⟨((purifiedRuntime X Y).run I p).branch leaf σ, ?_⟩
  rw [simulate_compressed]
  exact congrArg ((compressTotalTable X Y).amplifyLeft leaf.1)
    (LinearMap.congr_fun (projectAnswer_run I p leaf x y) σ)

/-- A repeated physical read acts as the identity on the entire recorded branch
when the answer agrees and as zero otherwise. -/
theorem CompressedRecordedAnswer.read {B : QReg} {x : X} {y : Y}
    {ρ : Matrix (B × Database X Y) (B × Database X Y) ℂ}
    (recorded : CompressedRecordedAnswer x y ρ) (z : Y) :
    ((compressedRuntime X Y).run₂ .instruments
        (QComp.callBasis () B (x, 0) (fun p _ => p.2))).branch z ρ =
      if z = y then ρ else 0 := by
  obtain ⟨σ, rfl⟩ := recorded
  change ((compressedRuntime X Y).run₂ .instruments (basisRead B x)).branch z _ = _
  rw [simulate_compressed₂, purified_read]
  have comp : (projectAnswer x z).amplifyLeft B ∘ₗ (projectAnswer x y).amplifyLeft B =
      (MatrixMap.conj (answerMask x z * answerMask x y)).amplifyLeft B := by
    rw [← MatrixMap.amplifyLeft_comp, projectAnswer, projectAnswer, MatrixMap.conj_mul]
  have pair := LinearMap.congr_fun comp σ
  change (projectAnswer x z).amplifyLeft B ((projectAnswer x y).amplifyLeft B σ) = _ at pair
  erw [pair, mask_mul]
  split_ifs <;> simp [projectAnswer]

end Quantum
