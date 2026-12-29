/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.AllowedCell
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QuantumFoundations.Pure.Vector
public import VCVio.Quantum.Oracle.Compressed.Oracle
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The allowed-table embedding and its reference oracle

A table assigns each cell `c` an answer in `Y`. The set `A c` specifies the allowed answers.
The embedding sends the uniform superposition of allowed tables to the uniform superposition
of all tables. The reference oracle transports the routed query along this embedding.

For one cell, `J_A = P_A + |u - e_A⟩⟨e_A|`. Here `P_A` projects onto allowed answers.
The partial isometry sends the allowed uniform vector `e_A` to the uniform vector `u` on `Y`.
It fixes allowed vectors orthogonal to `e_A` and kills forbidden basis vectors.
The table embedding is the tensor product of the cell embeddings.
Each input `x` routes to a cell or to a constant answer.

## Main definitions

* `AllowedTable.cellEmbed A`: the cell embedding `J_A`.
* `AllowedTable.allowedProj A`, `AllowedTable.embed A`: the projection onto the allowed tables and
  the table embedding `⊗_c J_{A c}`.
* `AllowedTable.uniformOn A`, `AllowedTable.uniformVec`: the uniform states on the allowed tables
  and on all tables.
* `AllowedTable.routedQuery route`: the table oracle `|x, y⟩|f⟩ ↦ |x, y + f(route x)⟩|f⟩`.
* `AllowedTable.refQuery route A`: the reference oracle `J U J† + (1 - J J†)`.
* `AllowedTable.inputMass v x`: the squared norm of the block of `v` at the query input `x`.
* `AllowedTable.inputTrace ρ x`: the trace of the block of an operator `ρ` at the query input `x`.

## Main statements

* `AllowedTable.embed_isometry_on_allowed`: `J† J P = P`.
* `AllowedTable.embed_uniform`: `J` sends the uniform allowed state to the uniform state.
* `AllowedTable.refQuery_unitary`: the reference oracle is unitary.
* `AllowedTable.refQuery_embed`: `R (1 ⊗ J) (1 ⊗ P) = (1 ⊗ J) U (1 ⊗ P)`.
* `AllowedTable.query_commutator_sq_le`: on embedded allowed tables,
  `‖(U - R) v‖² ≤ ∑ x, ‖v_x‖² · 2 p x / (1 - p x)²` when every input routed to a cell sees a
  forbidden fraction at most `p x < 1` there.
* `AllowedTable.re_trace_conj_le_sum_inputTrace`: a bound `‖Φ w‖² ≤ ∑ x, ‖w_x‖² c x` on vectors
  gives `tr (Φ ρ Φ†) ≤ ∑ x, tr ρ_x · c x` on positive semidefinite operators.
* `AllowedTable.re_trace_conj_commutator_le`: the commutator bound on mixed inputs: for `ρ`
  positive semidefinite, `tr ((U - R) K ρ K† (U - R)†) ≤ ∑ x, tr ρ_x · 2 p x / (1 - p x)²` with
  `K = 1 ⊗ J P`.

## Implementation notes

The commutator estimate holds for any finite additive group `Y`.
For one cell, `AllowedTable.sum_norm_sq_cellCommutator_le` bounds the squared norm
by `AllowedCell.cellCost` times the squared input norm.
The embedding on the remaining cells commutes with the query
(`AllowedTable.cellQuery_mul_embedAway`). The operators are block diagonal
in the query input (`AllowedTable.InputDiagonal`). Vectors are elements of
`EuclideanSpace`, and matrices act on them
through `Matrix.toEuclideanLin` (notation `K •ᵥ v`).
-/

public section

namespace Quantum

open Matrix
open scoped Kronecker

namespace AllowedTable

variable {X Y C : Type}

/-! ## Tensor products over the cells -/

section piKron

variable [Fintype C]

/-- The tensor product over the cells `c : C` of the operators `M c` on one cell: the operator on
tables `C → Y` with entries `∏ c, M c (f c) (g c)`. -/
@[expose] def piKron (M : C → Matrix Y Y ℂ) : Matrix (C → Y) (C → Y) ℂ :=
  of fun f g ↦ ∏ c, M c (f c) (g c)

/-- The entries of a tensor product over the cells. -/
@[simp]
theorem piKron_apply (M : C → Matrix Y Y ℂ) (f g : C → Y) :
    piKron M f g = ∏ c, M c (f c) (g c) :=
  rfl

/-- The tensor product over the cells is multiplicative. -/
theorem piKron_mul [Fintype Y] [DecidableEq C] (M N : C → Matrix Y Y ℂ) :
    piKron M * piKron N = piKron fun c ↦ M c * N c := by
  ext f g
  simp only [Matrix.mul_apply, piKron_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun c b ↦ M c (f c) b * N c b (g c)).symm

/-- The adjoint of a tensor product over the cells is the tensor product of the adjoints. -/
theorem conjTranspose_piKron (M : C → Matrix Y Y ℂ) :
    (piKron M)ᴴ = piKron fun c ↦ (M c)ᴴ := by
  ext f g
  simp [star_prod]

/-- The tensor product of diagonal operators is diagonal. -/
theorem piKron_diagonal [DecidableEq Y] (d : C → Y → ℂ) :
    piKron (fun c ↦ diagonal (d c)) = diagonal fun f ↦ ∏ c, d c (f c) := by
  ext f g
  simp only [piKron_apply, diagonal_apply]
  by_cases h : f = g
  · subst h
    simp
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp h
    simp only [h, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

/-- The tensor product of identities is the identity. -/
theorem piKron_one [DecidableEq Y] : piKron (fun _ : C ↦ (1 : Matrix Y Y ℂ)) = 1 := by
  have h := piKron_diagonal (fun (_ : C) (_ : Y) ↦ (1 : ℂ))
  simpa [diagonal_one] using h

/-- The tensor product over the cells sends a product vector to the product of the images. -/
theorem piKron_mulVec_prod [Fintype Y] [DecidableEq C] (M : C → Matrix Y Y ℂ) (v : C → Y → ℂ) :
    piKron M *ᵥ (fun f ↦ ∏ c, v c (f c)) = fun f ↦ ∏ c, (M c *ᵥ v c) (f c) := by
  ext f
  simp only [mulVec, dotProduct, piKron_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun c b ↦ M c (f c) b * v c b).symm

/-- The entries of a tensor product acting on the cell `c` alone. -/
theorem piKron_update_one_apply [DecidableEq Y] [DecidableEq C] (N : Matrix Y Y ℂ) (c : C)
    (f g : C → Y) :
    piKron (Function.update (fun _ ↦ (1 : Matrix Y Y ℂ)) c N) f g =
      if g = Function.update f c (g c) then N (f c) (g c) else 0 := by
  rw [piKron_apply, Fintype.prod_eq_mul_prod_compl c]
  have hrest : ∏ i ∈ {c}ᶜ, Function.update (fun _ ↦ (1 : Matrix Y Y ℂ)) c N i (f i) (g i) =
      if ∀ i ∈ ({c}ᶜ : Finset C), f i = g i then 1 else 0 := by
    refine (Finset.prod_congr (g := fun i ↦ if f i = g i then (1 : ℂ) else 0) rfl
      fun i hi ↦ ?_).trans ?_
    · simp [Function.update_of_ne (show i ≠ c by simpa using hi), Matrix.one_apply]
    · convert Finset.prod_boole
  simp only [hrest, Function.update_self, Function.eq_update_iff, true_and, Finset.mem_compl,
    Finset.mem_singleton]
  by_cases h : ∀ i, i ≠ c → f i = g i
  · have h' : ∀ i, i ≠ c → g i = f i := fun i hi ↦ (h i hi).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), mul_one]
  · have h' : ¬ ∀ i, i ≠ c → g i = f i := fun h' ↦ h fun i hi ↦ (h' i hi).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      mul_zero]

end piKron

/-! ## One cell -/

section cell

variable [DecidableEq Y]

/-- The real amplitude of the uniform unit vector on the allowed set `A`: `1 / √|A|` on `A` and `0`
off it. -/
@[expose] noncomputable def cellAmp (A : Finset Y) (a : Y) : ℝ :=
  if a ∈ A then (Real.sqrt A.card)⁻¹ else 0

/-- The uniform unit vector `e_A` on the allowed set `A` of answers of one cell. For
`A = Finset.univ` it is the uniform vector `u` on all answers. -/
@[expose] noncomputable def cellUniform (A : Finset Y) : Y → ℂ :=
  fun a ↦ (cellAmp A a : ℂ)

/-- The orthogonal projection of one cell onto the span of its allowed answers. -/
@[expose] def cellProj (A : Finset Y) : Matrix Y Y ℂ :=
  diagonal fun a ↦ if a ∈ A then 1 else 0

/-- The amplitudes of the uniform allowed vector are nonnegative. -/
theorem cellAmp_nonneg (A : Finset Y) (a : Y) : 0 ≤ cellAmp A a := by
  unfold cellAmp
  split_ifs <;> positivity

/-- The uniform allowed vector vanishes at a forbidden answer. -/
theorem cellAmp_of_notMem {A : Finset Y} {a : Y} (ha : a ∉ A) : cellAmp A a = 0 := by
  simp [cellAmp, ha]

/-- The uniform allowed vector is real. -/
@[simp]
theorem star_cellUniform (A : Finset Y) : star (cellUniform A) = cellUniform A := by
  funext a
  simp [cellUniform]

/-- The allowed projection is self-adjoint. -/
theorem conjTranspose_cellProj (A : Finset Y) : (cellProj A)ᴴ = cellProj A := by
  rw [cellProj, diagonal_conjTranspose]
  congr 1
  funext a
  by_cases ha : a ∈ A <;> simp [ha]

/-- With no allowed answer, the uniform allowed vector is zero. -/
theorem cellUniform_empty : cellUniform (∅ : Finset Y) = 0 := by
  funext a
  simp [cellUniform, cellAmp]

/-- With no allowed answer, the allowed projection is zero. -/
theorem cellProj_empty : cellProj (∅ : Finset Y) = 0 := by
  simp [cellProj]

variable [Fintype Y]

/-- The allowed-answer embedding of one cell, `J = P_A + |u - e_A⟩⟨e_A|`. On the allowed span it
is `AllowedCell.embed`: it sends `e_A` to `u` and fixes the allowed vectors orthogonal to `e_A`.
It vanishes on forbidden answers, so it is a partial isometry with initial space the allowed span
(`AllowedTable.conjTranspose_cellEmbed_mul_cellEmbed`). -/
@[expose] noncomputable def cellEmbed (A : Finset Y) : Matrix Y Y ℂ :=
  cellProj A + vecMulVec (cellUniform Finset.univ - cellUniform A) (cellUniform A)

/-- The squared amplitudes of the uniform allowed vector sum to one. -/
theorem sum_cellAmp_sq {A : Finset Y} (hA : A.Nonempty) : ∑ a, cellAmp A a ^ 2 = 1 := by
  have hk : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  simp only [cellAmp, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hk.le]
  field_simp

/-- The sum of the amplitudes of the uniform allowed vector is `√|A|`. -/
theorem sum_cellAmp (A : Finset Y) : ∑ a, cellAmp A a = Real.sqrt A.card := by
  simp only [cellAmp, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α := ℝ) A.card).eq_or_lt with h | h
  · rw [← h]
    simp
  · field_simp
    rw [Real.sq_sqrt h.le]

/-- The allowed projection fixes the uniform allowed vector. -/
theorem cellProj_mulVec_cellUniform (A : Finset Y) :
    cellProj A *ᵥ cellUniform A = cellUniform A := by
  funext a
  rw [cellProj, mulVec_diagonal]
  by_cases ha : a ∈ A <;> simp [ha, cellUniform, cellAmp]

/-- The allowed projection fixes the uniform allowed vector, acting on the right. -/
theorem cellUniform_vecMul_cellProj (A : Finset Y) :
    cellUniform A ᵥ* cellProj A = cellUniform A := by
  funext a
  rw [cellProj, vecMul_diagonal]
  by_cases ha : a ∈ A <;> simp [ha, cellUniform, cellAmp]

/-- The uniform allowed vector is a unit vector. -/
theorem cellUniform_dotProduct_self {A : Finset Y} (hA : A.Nonempty) :
    cellUniform A ⬝ᵥ cellUniform A = 1 := by
  simp only [dotProduct, cellUniform]
  exact_mod_cast (show ∑ a, cellAmp A a * cellAmp A a = 1 by simpa [sq] using sum_cellAmp_sq hA)

/-- The overlap `⟪e_A, u⟫ = √(|A| / |Y|)` of the uniform allowed vector with the uniform vector. -/
theorem cellUniform_dotProduct_univ (A : Finset Y) :
    cellUniform A ⬝ᵥ cellUniform Finset.univ =
      (Real.sqrt (A.card / Fintype.card Y) : ℂ) := by
  have h : ∀ a, cellAmp A a * cellAmp Finset.univ a =
      cellAmp A a * (Real.sqrt (Fintype.card Y))⁻¹ := fun a ↦ by simp [cellAmp]
  simp only [dotProduct, cellUniform, ← Complex.ofReal_mul, h, ← Complex.ofReal_sum,
    ← Finset.sum_mul, sum_cellAmp]
  rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]

/-- The allowed projection of the uniform vector is its overlap times the uniform allowed vector. -/
theorem cellProj_mulVec_univ (A : Finset Y) :
    cellProj A *ᵥ cellUniform Finset.univ =
      (cellUniform A ⬝ᵥ cellUniform Finset.univ) • cellUniform A := by
  rw [cellUniform_dotProduct_univ]
  funext a
  rw [cellProj, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ A
  · have hk : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
    simp only [ha, ite_true, one_mul, cellUniform, cellAmp, Finset.mem_univ, Finset.card_univ,
      ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_div hk.le]
    field_simp
  · simp [ha, cellUniform, cellAmp]

/-- The allowed projection is idempotent. -/
theorem cellProj_mul_self (A : Finset Y) : cellProj A * cellProj A = cellProj A := by
  rw [cellProj, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases ha : a ∈ A <;> simp [ha]

/-- A diagonal operator acts in the same way on the left and on the right. -/
theorem vecMul_cellProj (A : Finset Y) (v : Y → ℂ) : v ᵥ* cellProj A = cellProj A *ᵥ v := by
  funext a
  rw [cellProj, vecMul_diagonal, mulVec_diagonal, mul_comm]

/-- The adjoint of the allowed-answer embedding, `P_A + |e_A⟩⟨u - e_A|`. -/
theorem conjTranspose_cellEmbed (A : Finset Y) :
    (cellEmbed A)ᴴ =
      cellProj A + vecMulVec (cellUniform A) (cellUniform Finset.univ - cellUniform A) := by
  rw [cellEmbed, conjTranspose_add, conjTranspose_cellProj, conjTranspose_vecMulVec, star_sub,
    star_cellUniform, star_cellUniform]

/-- The allowed-answer embedding is a partial isometry whose initial space is the allowed span:
`J† J = P_A`. -/
theorem conjTranspose_cellEmbed_mul_cellEmbed (A : Finset Y) :
    (cellEmbed A)ᴴ * cellEmbed A = cellProj A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [cellEmbed, cellUniform_empty, cellProj_empty]
  have hY : (Finset.univ : Finset Y).Nonempty := Finset.univ_nonempty_iff.mpr ⟨hA.choose⟩
  set e := cellUniform A
  set u := cellUniform (Finset.univ : Finset Y)
  set σ := e ⬝ᵥ u with hσ
  have hPu : cellProj A *ᵥ u = σ • e := cellProj_mulVec_univ A
  have hPe : cellProj A *ᵥ e = e := cellProj_mulVec_cellUniform A
  have hee : e ⬝ᵥ e = 1 := cellUniform_dotProduct_self hA
  have huu : u ⬝ᵥ u = 1 := cellUniform_dotProduct_self hY
  have hue : u ⬝ᵥ e = σ := dotProduct_comm _ _
  rw [conjTranspose_cellEmbed, cellEmbed, add_mul, mul_add, mul_add, cellProj_mul_self,
    mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMul_cellProj, mulVec_sub, hPu, hPe,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, hee, huu, hue, ← hσ]
  simp only [vecMulVec_sub, sub_vecMulVec, smul_vecMulVec, vecMulVec_smul]
  module

/-- The allowed-answer embedding vanishes on forbidden answers: `J P_A = J`. -/
theorem cellEmbed_mul_cellProj (A : Finset Y) : cellEmbed A * cellProj A = cellEmbed A := by
  rw [cellEmbed, add_mul, cellProj_mul_self, vecMulVec_mul, vecMul_cellProj,
    cellProj_mulVec_cellUniform]

/-- The allowed-answer embedding sends the uniform allowed vector to the uniform vector. -/
theorem cellEmbed_mulVec_cellUniform {A : Finset Y} (hA : A.Nonempty) :
    cellEmbed A *ᵥ cellUniform A = cellUniform Finset.univ := by
  rw [cellEmbed, add_mulVec, cellProj_mulVec_cellUniform, vecMulVec_mulVec,
    cellUniform_dotProduct_self hA]
  simp

/-- The amplitude of the uniform vector on all answers is `1 / √|Y|`. -/
@[simp]
theorem cellAmp_univ (a : Y) : cellAmp Finset.univ a = (Real.sqrt (Fintype.card Y))⁻¹ := by
  simp [cellAmp]

/-- The entries of the allowed-answer embedding. -/
theorem cellEmbed_apply (A : Finset Y) (a b : Y) :
    cellEmbed A a b = (if a = b then (if a ∈ A then 1 else 0) else 0) +
      ((cellAmp Finset.univ a - cellAmp A a : ℝ) : ℂ) * (cellAmp A b : ℂ) := by
  simp [cellEmbed, cellProj, diagonal_apply, vecMulVec_apply, cellUniform]

/-- Against a vector vanishing at `a`, row `a` of the embedding is its rank-one part: the defect
`u a - e_A a` times the `e_A`-coefficient. -/
theorem sum_cellEmbed_mul (A : Finset Y) (a : Y) (v : Y → ℂ) (hv : v a = 0) :
    ∑ b, cellEmbed A a b * v b =
      ((cellAmp Finset.univ a - cellAmp A a : ℝ) : ℂ) * ∑ b, (cellAmp A b : ℂ) * v b := by
  simp only [cellEmbed_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, hv, mul_zero, Finset.mul_sum, mul_assoc,
    ite_self, zero_add]

/-- The squared defect `‖u - e_A‖² = 2 - 2 √(|A| / |Y|)`. -/
theorem sum_cellDefect_sq {A : Finset Y} (hA : A.Nonempty) :
    ∑ a, (cellAmp Finset.univ a - cellAmp A a) ^ 2 =
      2 - 2 * Real.sqrt (A.card / Fintype.card Y) := by
  have hN : (0 : ℝ) < Fintype.card Y :=
    by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hA.choose⟩
  have hexp : ∀ a, (cellAmp Finset.univ a - cellAmp A a) ^ 2 =
      (Real.sqrt (Fintype.card Y))⁻¹ ^ 2 - 2 * (Real.sqrt (Fintype.card Y))⁻¹ * cellAmp A a +
        cellAmp A a ^ 2 := fun a ↦ by rw [cellAmp_univ]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cellAmp,
    sum_cellAmp_sq hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_div (Nat.cast_nonneg _), inv_pow, Real.sq_sqrt hN.le]
  field_simp
  ring

end cell

/-! ## Allowed tables -/

section table

variable [Fintype C] [DecidableEq Y]

/-- The uniform superposition of the allowed tables, `⊗_c e_{A c}`. -/
@[expose] noncomputable def uniformOn (A : C → Finset Y) : (C → Y) → ℂ :=
  fun f ↦ ∏ c, cellUniform (A c) (f c)

/-- The projection onto the allowed tables: those with `f c ∈ A c` in every cell. -/
@[expose] def allowedProj (A : C → Finset Y) : Matrix (C → Y) (C → Y) ℂ :=
  diagonal fun f ↦ if ∀ c, f c ∈ A c then 1 else 0

/-- The allowed projection is the tensor product of the cell projections. -/
theorem piKron_cellProj (A : C → Finset Y) : piKron (fun c ↦ cellProj (A c)) = allowedProj A := by
  simp only [cellProj]
  rw [piKron_diagonal, allowedProj]
  congr 1
  funext f
  rw [Finset.prod_boole]
  simp

/-- The allowed projection is self-adjoint. -/
theorem conjTranspose_allowedProj (A : C → Finset Y) : (allowedProj A)ᴴ = allowedProj A := by
  rw [← piKron_cellProj, conjTranspose_piKron]
  simp only [conjTranspose_cellProj]

variable [Fintype Y] [DecidableEq C]

/-- The uniform superposition of all tables `C → Y`. -/
@[expose] noncomputable def uniformVec : (C → Y) → ℂ :=
  fun _ ↦ ((Real.sqrt (Fintype.card (C → Y)))⁻¹ : ℝ)

/-- The allowed-table embedding `J = ⊗_c J_c`, the tensor product over the cells of the
allowed-answer embeddings `AllowedTable.cellEmbed (A c)`. -/
@[expose] noncomputable def embed (A : C → Finset Y) : Matrix (C → Y) (C → Y) ℂ :=
  piKron fun c ↦ cellEmbed (A c)

variable (A : C → Finset Y)

/-- The allowed projection is idempotent. -/
theorem allowedProj_mul_self : allowedProj A * allowedProj A = allowedProj A := by
  rw [← piKron_cellProj, piKron_mul]
  simp only [cellProj_mul_self]

/-- The allowed-table embedding is a partial isometry with initial space the allowed tables. -/
theorem conjTranspose_embed_mul_embed : (embed A)ᴴ * embed A = allowedProj A := by
  rw [embed, conjTranspose_piKron, piKron_mul, ← piKron_cellProj]
  simp only [conjTranspose_cellEmbed_mul_cellEmbed]

/-- The allowed-table embedding vanishes off the allowed tables. -/
theorem embed_mul_allowedProj : embed A * allowedProj A = embed A := by
  rw [embed, ← piKron_cellProj, piKron_mul]
  simp only [cellEmbed_mul_cellProj]

/-- The allowed-table embedding is an isometry on the allowed tables. -/
theorem embed_isometry_on_allowed :
    (embed A)ᴴ * embed A * allowedProj A = allowedProj A := by
  rw [conjTranspose_embed_mul_embed, allowedProj_mul_self]

/-- `J J† J = J`. -/
theorem embed_mul_conjTranspose_mul_embed : embed A * (embed A)ᴴ * embed A = embed A := by
  rw [Matrix.mul_assoc, conjTranspose_embed_mul_embed, embed_mul_allowedProj]

/-- The uniform superposition of all tables is the product of the uniform cell vectors. -/
theorem uniformOn_univ : uniformOn (fun _ : C ↦ (Finset.univ : Finset Y)) = uniformVec := by
  funext f
  simp only [uniformOn, cellUniform, cellAmp, Finset.mem_univ, ite_true, Finset.card_univ,
    uniformVec, Fintype.card_fun, Nat.cast_pow, Finset.prod_const, ← Complex.ofReal_pow, inv_pow]
  congr 2
  have hN : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  rw [show (Fintype.card Y : ℝ) ^ Fintype.card C = (Real.sqrt (Fintype.card Y) ^ Fintype.card C) ^ 2
    by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hN], Real.sqrt_sq (by positivity)]

/-- The allowed-table embedding sends the uniform superposition of the allowed tables to the
uniform superposition of all tables. -/
theorem embed_uniform (hA : ∀ c, (A c).Nonempty) : embed A *ᵥ uniformOn A = uniformVec := by
  rw [embed, show uniformOn A = fun f ↦ ∏ c, cellUniform (A c) (f c) from rfl, piKron_mulVec_prod,
    ← uniformOn_univ]
  simp only [cellEmbed_mulVec_cellUniform (hA _)]
  rfl

end table

/-! ## Table oracles and operators on the table register -/

section tableOracle

variable {T : Type} [DecidableEq X] [DecidableEq Y]

/-- The adjoint of an operator on the table register. -/
theorem conjTranspose_one_kronecker (M : Matrix T T ℂ) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M)ᴴ = (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ Mᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

variable [Fintype X] [Fintype Y] [Fintype T]

/-- An operator on the table register is a tensor product with the identity on `X × Y`; products
of such operators multiply on the table register. -/
theorem one_kronecker_mul_one_kronecker (M N : Matrix T T ℂ) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ N) =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (M * N) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

variable [DecidableEq T] [AddCommGroup Y]

/-- The table oracle permutes the basis: its action reads the vector at the preimage. -/
theorem tableOracle_mulVec (read : T → X → Y) (w : (X × Y) × T → ℂ) (p : (X × Y) × T) :
    (tableOracle read *ᵥ w) p = w ((tableOracleEquiv read).symm p) := by
  simp only [tableOracle_apply, mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((tableOracleEquiv read).symm p)]
  · simp
  · intro q _ hq
    split_ifs with h
    · exact absurd (by rw [h, Equiv.symm_apply_apply]) hq
    · rfl
  · simp

/-- An operator on the table register commutes with the table oracle when it only connects tables
on which `read` agrees. -/
theorem tableOracle_mul_one_kronecker_comm (read : T → X → Y) (D : Matrix T T ℂ)
    (hD : ∀ t t', D t t' ≠ 0 → read t = read t') :
    tableOracle read * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ D) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ D) * tableOracle read := by
  ext ⟨m, t⟩ ⟨m', t'⟩
  rw [tableOracle, basisMatrix_equiv_mul_apply, mul_basisMatrix_apply]
  simp only [tableOracleEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kronecker_apply]
  by_cases h : D t t' = 0
  · simp [h]
  · rw [hD t t' h]
    simp only [Matrix.one_apply, Equiv.symm_apply_eq]

end tableOracle

/-! ## The routed table oracle and its reference -/

section query

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

section algebra

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The reference construction `J U J† + (1 - J J†)` is an isometry whenever `J` is a partial
isometry (`J† J = P`, `J P = J`) and `U` is an isometry commuting with `P`. -/
theorem conjTranspose_ref_mul_ref (J U P : Matrix n n ℂ) (hJ : Jᴴ * J = P) (hJP : J * P = J)
    (hU : Uᴴ * U = 1) (hUP : U * P = P * U) :
    (J * U * Jᴴ + (1 - J * Jᴴ))ᴴ * (J * U * Jᴴ + (1 - J * Jᴴ)) = 1 := by
  have hPh : Pᴴ = P := by rw [← hJ, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPJ : P * Jᴴ = Jᴴ := by
    rw [← hPh, ← conjTranspose_mul, hJP]
  have key : (J * U * Jᴴ + (1 - J * Jᴴ))ᴴ * (J * U * Jᴴ + (1 - J * Jᴴ)) =
      J * (Uᴴ * ((Jᴴ * J) * U)) * Jᴴ + J * Uᴴ * (Jᴴ - (Jᴴ * J) * Jᴴ) +
        (J - J * (Jᴴ * J)) * U * Jᴴ + (1 - 2 • (J * Jᴴ) + J * (Jᴴ * J) * Jᴴ) := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one]
    noncomm_ring
  rw [key, hJ, ← hUP, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hJP, hPJ]
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  module

/-- The reference construction agrees with `J U` on the range of `P`: `(J U J† + (1 - J J†)) J P =
J U P`. -/
theorem ref_mul_mul (J U P : Matrix n n ℂ) (hJ : Jᴴ * J = P) (hJP : J * P = J)
    (hPP : P * P = P) :
    (J * U * Jᴴ + (1 - J * Jᴴ)) * J * P = J * U * P := by
  have key : (J * U * Jᴴ + (1 - J * Jᴴ)) * J * P =
      J * U * ((Jᴴ * J) * P) + (J * P - J * ((Jᴴ * J) * P)) := by
    noncomm_ring
  rw [key, hJ, hPP, hJP, sub_self, add_zero]

end algebra

/-- The table-register embedding `1 ⊗ J` is a partial isometry with initial space `1 ⊗ P`. -/
theorem conjTranspose_one_kronecker_embed_mul (A : C → Finset Y) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A)ᴴ * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A := by
  rw [conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker, conjTranspose_embed_mul_embed]

/-- The table-register embedding vanishes off the allowed tables: `(1 ⊗ J) (1 ⊗ P) = 1 ⊗ J`. -/
theorem one_kronecker_embed_mul_allowedProj (A : C → Finset Y) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A := by
  rw [one_kronecker_mul_one_kronecker, embed_mul_allowedProj]

variable [AddCommGroup Y]

/-- A route to cell `c` returns `f c`. A constant route to `y` returns `y`. -/
@[expose] def routedRead (route : X → C ⊕ Y) (f : C → Y) (x : X) : Y :=
  Sum.elim f id (route x)

/-- The routed table oracle `|x, y⟩|f⟩ ↦ |x, y + routedRead route f x⟩|f⟩` on the query register
`X × Y` and the table register `C → Y`. -/
@[expose] noncomputable def routedQuery (route : X → C ⊕ Y) :
    Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  tableOracle (routedRead route)

/-- The reference oracle `J U J† + (1 - J J†)`, with `U` the routed table oracle and `J` the
allowed-table embedding acting on the table register. On embedded allowed tables it is the routed
oracle run on the allowed tables and embedded afterwards (`AllowedTable.refQuery_embed`); on the
complement of the range of `J` it is the identity. -/
@[expose] noncomputable def refQuery (route : X → C ⊕ Y) (A : C → Finset Y) :
    Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) * routedQuery route *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A)ᴴ +
    (1 - ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A)ᴴ)

variable (route : X → C ⊕ Y) (A : C → Finset Y)

/-- The routed table oracle is an isometry. -/
theorem conjTranspose_routedQuery_mul_self : (routedQuery route)ᴴ * routedQuery route = 1 :=
  conjTranspose_tableOracle_mul_self _

/-- The routed table oracle commutes with the allowed projection on the table register. -/
theorem routedQuery_mul_allowedProj :
    routedQuery route * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) * routedQuery route := by
  refine tableOracle_mul_one_kronecker_comm _ _ fun t t' h ↦ ?_
  by_contra hne
  exact h (by simp [allowedProj, show t ≠ t' from fun h' ↦ hne (h' ▸ rfl)])

/-- The reference oracle is an isometry, hence unitary. -/
theorem refQuery_unitary : (refQuery route A)ᴴ * refQuery route A = 1 :=
  conjTranspose_ref_mul_ref _ _ _ (conjTranspose_one_kronecker_embed_mul A)
    (one_kronecker_embed_mul_allowedProj A) (conjTranspose_routedQuery_mul_self route)
    (routedQuery_mul_allowedProj route A)

/-- The reference oracle is unitary. -/
theorem refQuery_mem_unitaryGroup : refQuery route A ∈ unitaryGroup ((X × Y) × (C → Y)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact refQuery_unitary route A

/-- On embedded allowed tables, the reference oracle is the routed oracle followed by the
embedding: `Ref J P = J U P`. -/
theorem refQuery_embed :
    refQuery route A * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) * routedQuery route *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) :=
  ref_mul_mul _ _ _ (conjTranspose_one_kronecker_embed_mul A)
    (one_kronecker_embed_mul_allowedProj A)
    (by rw [one_kronecker_mul_one_kronecker, allowedProj_mul_self])

end query

/-! ## The commutator of one cell -/

section cellCommutator

variable [Fintype Y] [AddCommGroup Y]

/-- Translating the argument does not change a sum over a group. -/
theorem sum_add_right_eq {M : Type*} [AddCommMonoid M] (g : Y → M) (b : Y) :
    ∑ y, g (y + b) = ∑ y, g y :=
  Equiv.sum_comp (Equiv.addRight b) g

/-- Translating the argument does not change a sum over a group. -/
theorem sum_sub_right_eq {M : Type*} [AddCommMonoid M] (g : Y → M) (b : Y) :
    ∑ y, g (y - b) = ∑ y, g y :=
  Equiv.sum_comp (Equiv.subRight b) g

variable [DecidableEq Y]

/-- The coefficients `T` and `S` along the allowed uniform vector have common mean `m` before and
after translation. Their centred squared norms sum to at most `1 + (|Y| - |A|) / |A|` times
the squared norm of `w`. -/
theorem sum_norm_sq_sub_mean_le {A : Finset Y} (hA : A.Nonempty) (w : Y → Y → ℂ)
    (T S : Y → ℂ) (hT : ∀ y, T y = ∑ b, (cellAmp A b : ℂ) * w y b)
    (hS : ∀ y, S y = ∑ b, (cellAmp A b : ℂ) * w (y - b) b)
    (m : ℂ) (hm : m = (∑ y, T y) / Fintype.card Y) :
    ∑ y, ‖T y - m‖ ^ 2 + ∑ y, ‖S y - m‖ ^ 2 ≤
      (1 + ((Fintype.card Y : ℝ) - A.card) / A.card) * ∑ y, ∑ b, ‖w y b‖ ^ 2 := by
  have hNpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨hA.choose⟩
  have hN : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hk : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hST : ∑ y, S y = ∑ y, T y := by
    simp only [hS, hT]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun y b ↦ (cellAmp A b : ℂ) * w y b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_sub_right_eq (fun y ↦ w y b)]
  set α : Y → ℂ := fun y ↦ T y - m with hα_def
  set β : Y → ℂ := fun y ↦ S y - m with hβ_def
  have hαsum : ∑ y, α y = 0 := by
    simp only [hα_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    field_simp
    ring
  have hβsum : ∑ y, β y = 0 := by
    simp only [hβ_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm,
      hST]
    field_simp
    ring
  have hT' : ∀ y, T y = α y + m := fun y ↦ by simp [hα_def]
  have hS' : ∀ y, S y = β y + m := fun y ↦ by simp [hβ_def]
  have he : ∀ b, (cellAmp A b) ^ 2 = if b ∈ A then (A.card : ℝ)⁻¹ else 0 := fun b ↦ by
    by_cases hb : b ∈ A <;> simp [cellAmp, hb, Real.sq_sqrt hk.le]
  -- the two components and the vector itself
  let Z : EuclideanSpace ℂ (Y × Y) := WithLp.toLp 2 fun q ↦ w q.1 q.2
  let P₁ : EuclideanSpace ℂ (Y × Y) := WithLp.toLp 2 fun q ↦ (cellAmp A q.2 : ℂ) * α q.1
  let P₂ : EuclideanSpace ℂ (Y × Y) := WithLp.toLp 2 fun q ↦ (cellAmp A q.2 : ℂ) * β (q.1 + q.2)
  let a : EuclideanSpace ℂ Y := WithLp.toLp 2 α
  let b : EuclideanSpace ℂ Y := WithLp.toLp 2 β
  have hnorm_a : ‖a‖ ^ 2 = ∑ y, ‖α y‖ ^ 2 := EuclideanSpace.norm_sq_eq a
  have hnorm_b : ‖b‖ ^ 2 = ∑ y, ‖β y‖ ^ 2 := EuclideanSpace.norm_sq_eq b
  have hZ : ‖Z‖ ^ 2 = ∑ y, ∑ b, ‖w y b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hamp : ∑ c, cellAmp A c ^ 2 = 1 := sum_cellAmp_sq hA
  have hP₁ : ‖P₁‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hnorm_a]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [P₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.sum_mul, hamp, one_mul]
  have hP₂ : ‖P₂‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, hnorm_b]
    simp only [P₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum, sum_add_right_eq (fun y ↦ ‖β y‖ ^ 2), ← Finset.sum_mul, hamp, one_mul]
  have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hα0 : ∑ y, star (α y) = 0 := by rw [← star_sum, hαsum, star_zero]
  have hβ0 : ∑ y, star (β y) = 0 := by rw [← star_sum, hβsum, star_zero]
  have h₁ : inner ℂ P₁ Z = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ P₁ Z = ∑ y, T y * star (α y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [P₁, Z, hT, Finset.sum_mul, Pi.star_apply, star_mul', Complex.star_def,
            Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
      _ = ∑ y, ((‖α y‖ ^ 2 : ℝ) : ℂ) + (∑ y, star (α y)) * m := by
          simp only [hT', add_mul, Finset.sum_add_distrib, hsq, Finset.sum_mul, mul_comm m]
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [hα0, zero_mul, add_zero, hnorm_a, Complex.ofReal_sum]
  have h₂ : inner ℂ P₂ Z = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ P₂ Z = ∑ y, S y * star (β y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
            Finset.sum_comm]
          simp only [hS, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          conv_lhs => rw [← sum_sub_right_eq _ c]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [P₂, Z, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
            sub_add_cancel]
          ring
      _ = ∑ y, ((‖β y‖ ^ 2 : ℝ) : ℂ) + (∑ y, star (β y)) * m := by
          simp only [hS', add_mul, Finset.sum_add_distrib, hsq, Finset.sum_mul, mul_comm m]
      _ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [hβ0, zero_mul, add_zero, hnorm_b, Complex.ofReal_sum]
  have hP₁' : ‖P₁‖ = ‖a‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hP₁
  have hP₂' : ‖P₂‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hP₂
  -- the overlap of the two components
  let γ : Y → ℂ := fun c ↦ ∑ y, β (y + c) * star (α y)
  have hγ : ∀ c, ‖γ c‖ ≤ ‖a‖ * ‖b‖ := fun c ↦ by
    let s : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y ↦ β (y + c)
    have hs : ‖s‖ = ‖b‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, hnorm_b]
      exact sum_add_right_eq (fun y ↦ ‖β y‖ ^ 2) c
    have h := norm_inner_le_norm (𝕜 := ℂ) a s
    rwa [EuclideanSpace.inner_eq_star_dotProduct, hs] at h
  have hγsum : ∑ c, γ c = 0 := by
    have hshift : ∀ x, ∑ i, β (x + i) = 0 := fun x ↦ by
      rw [← hβsum]
      exact Equiv.sum_comp (Equiv.addLeft x) β
    simp only [γ]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hshift, zero_mul, Finset.sum_const_zero]
  have hinner : inner ℂ P₁ P₂ = ((A.card : ℝ)⁻¹ : ℂ) * ∑ c ∈ A, γ c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ A)) fun c hc ↦ ?_, add_zero]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp only [γ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hc2 : ((cellAmp A c : ℂ)) * (cellAmp A c : ℂ) = ((A.card : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, he]
        simp only [hc, ite_true, Complex.ofReal_inv, Complex.ofReal_natCast]
      simp only [P₁, P₂, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hc2]
      ring
    · have hc' : c ∉ A := (Finset.mem_filter.mp hc).2
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [P₁, P₂, cellAmp_of_notMem hc']
  have hcompl : ∑ c ∈ A, γ c = -∑ c ∈ Aᶜ, γ c := by
    rw [eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl, hγsum]
  have h₁₂ : ‖inner ℂ P₁ P₂‖ ≤ (((Fintype.card Y : ℝ) - A.card) / A.card) * (‖P₁‖ * ‖P₂‖) := by
    rw [hinner, hcompl, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, hP₁', hP₂', div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk.le)
    calc ‖∑ c ∈ Aᶜ, γ c‖ ≤ ∑ c ∈ Aᶜ, ‖γ c‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ Aᶜ, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun c _ ↦ hγ c
      _ = ((Fintype.card Y : ℝ) - A.card) * (‖a‖ * ‖b‖) := by
        rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_le_univ A)]
  have ht : 0 ≤ ((Fintype.card Y : ℝ) - A.card) / A.card :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Finset.card_le_univ A)) hk.le
  have hre₁ : RCLike.re (inner ℂ P₁ Z) = ‖P₁‖ ^ 2 := by
    rw [h₁, hP₁]
    rfl
  have hre₂ : RCLike.re (inner ℂ P₂ Z) = ‖P₂‖ ^ 2 := by
    rw [h₂, hP₂]
    rfl
  have key := AllowedCell.two_projections Z P₁ P₂ _ ht hre₁ hre₂ h₁₂
  rwa [hP₁, hP₂, hnorm_a, hnorm_b, hZ] at key

/-- The commutator estimate for one cell. For a vector `w(y, b)` on the response register `y` and
one cell `b`, the vector `∑_b J(a, b) (w(y - a, b) - w(y - b, b))` (the commutator of the
embedding `J` of the cell with the oracle adding the cell's value into the response register) has
squared norm at most `AllowedCell.cellCost |A| |Y|` times that of `w`. -/
theorem sum_norm_sq_cellCommutator_le {A : Finset Y} (hA : A.Nonempty) (w : Y → Y → ℂ) :
    ∑ y, ∑ a, ‖∑ b, cellEmbed A a b * (w (y - a) b - w (y - b) b)‖ ^ 2 ≤
      AllowedCell.cellCost A.card (Fintype.card Y) * ∑ y, ∑ b, ‖w y b‖ ^ 2 := by
  set T : Y → ℂ := fun y ↦ ∑ b, (cellAmp A b : ℂ) * w y b with hT
  set S : Y → ℂ := fun y ↦ ∑ b, (cellAmp A b : ℂ) * w (y - b) b with hS
  set m : ℂ := (∑ y, T y) / Fintype.card Y with hm
  set d : Y → ℝ := fun a ↦ cellAmp Finset.univ a - cellAmp A a with hd
  have hmeans := sum_norm_sq_sub_mean_le hA w T S (fun _ ↦ rfl) (fun _ ↦ rfl) m hm
  have hrow : ∀ y a, ∑ b, cellEmbed A a b * (w (y - a) b - w (y - b) b) =
      (d a : ℂ) * ((T (y - a) - m) - (S y - m)) := fun y a ↦ by
    rw [sum_cellEmbed_mul A a _ (by simp)]
    simp only [hd, hT, hS, mul_sub, Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  have hpt : ∀ y a, ‖(d a : ℂ) * ((T (y - a) - m) - (S y - m))‖ ^ 2 ≤
      d a ^ 2 * (2 * ‖T (y - a) - m‖ ^ 2 + 2 * ‖S y - m‖ ^ 2) := fun y a ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T (y - a) - m) (S y - m)) 2
    nlinarith only [h, sq_nonneg (‖T (y - a) - m‖ - ‖S y - m‖)]
  have hsum : ∑ y, ∑ a, d a ^ 2 * (2 * ‖T (y - a) - m‖ ^ 2 + 2 * ‖S y - m‖ ^ 2) =
      2 * (∑ a, d a ^ 2) * (∑ y, ‖T y - m‖ ^ 2 + ∑ y, ‖S y - m‖ ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun y a ↦ d a ^ 2 * (2 * ‖T (y - a) - m‖ ^ 2))]
    simp only [← Finset.mul_sum, sum_sub_right_eq (fun y ↦ ‖T y - m‖ ^ 2)]
    rw [Finset.sum_comm (f := fun y a ↦ d a ^ 2 * (2 * ‖S y - m‖ ^ 2))]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hd2 : ∑ a, d a ^ 2 = 2 - 2 * Real.sqrt (A.card / Fintype.card Y) := sum_cellDefect_sq hA
  have hd0 : 0 ≤ ∑ a, d a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  calc ∑ y, ∑ a, ‖∑ b, cellEmbed A a b * (w (y - a) b - w (y - b) b)‖ ^ 2
      ≤ ∑ y, ∑ a, d a ^ 2 * (2 * ‖T (y - a) - m‖ ^ 2 + 2 * ‖S y - m‖ ^ 2) := by
        simp only [hrow]
        exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ hpt y a
    _ = 2 * (∑ a, d a ^ 2) * (∑ y, ‖T y - m‖ ^ 2 + ∑ y, ‖S y - m‖ ^ 2) := hsum
    _ ≤ 2 * (∑ a, d a ^ 2) *
          ((1 + ((Fintype.card Y : ℝ) - A.card) / A.card) * ∑ y, ∑ b, ‖w y b‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmeans (by positivity)
    _ = AllowedCell.cellCost A.card (Fintype.card Y) * ∑ y, ∑ b, ‖w y b‖ ^ 2 := by
        rw [hd2, AllowedCell.cellCost]
        ring

end cellCommutator

/-! ## Input blocks -/

section blocks

variable {T : Type}

/-- An operator on `(X × Y) × T` is block diagonal in the query input when it never connects two
different inputs `x`. -/
@[expose] def InputDiagonal (M : Matrix ((X × Y) × T) ((X × Y) × T) ℂ) : Prop :=
  ∀ p q, p.1.1 ≠ q.1.1 → M p q = 0

/-- The block of a vector at the query input `x`: its entries at input `x`, and zero elsewhere. -/
@[expose]
noncomputable def restrictInput [DecidableEq X] (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X) :
    EuclideanSpace ℂ ((X × Y) × T) :=
  WithLp.toLp 2 fun p ↦ if p.1.1 = x then v.ofLp p else 0

/-- The squared norm of the block of `v` at the query input `x`. -/
@[expose]
noncomputable def inputMass [Fintype Y] [Fintype T] (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X) :
    ℝ :=
  ∑ y, ∑ t, ‖v.ofLp ((x, y), t)‖ ^ 2

/-- The entries of the block of `v` at `x`. -/
@[simp]
theorem ofLp_restrictInput [DecidableEq X] (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X)
    (p : (X × Y) × T) :
    (restrictInput v x).ofLp p = if p.1.1 = x then v.ofLp p else 0 :=
  rfl

/-- The mass of a query input is nonnegative. -/
theorem inputMass_nonneg [Fintype Y] [Fintype T] (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X) :
    0 ≤ inputMass v x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared norm is the total mass over the query inputs. -/
theorem norm_sq_eq_sum_inputMass [Fintype X] [Fintype Y] [Fintype T]
    (v : EuclideanSpace ℂ ((X × Y) × T)) :
    ‖v‖ ^ 2 = ∑ x, inputMass v x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- The mass of a block of `v` at the query input `x'`. -/
theorem inputMass_restrictInput [DecidableEq X] [Fintype Y] [Fintype T]
    (v : EuclideanSpace ℂ ((X × Y) × T)) (x x' : X) :
    inputMass (restrictInput v x) x' = if x' = x then inputMass v x else 0 := by
  by_cases h : x' = x
  · subst h
    simp [inputMass]
  · simp [inputMass, h]

/-- The squared norm of the block at `x` is the mass at `x`. -/
theorem norm_sq_restrictInput [Fintype X] [DecidableEq X] [Fintype Y] [Fintype T]
    (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X) :
    ‖restrictInput v x‖ ^ 2 = inputMass v x := by
  rw [norm_sq_eq_sum_inputMass]
  simp [inputMass_restrictInput]

/-- A block-diagonal operator acts on each block separately. -/
theorem InputDiagonal.applyVec_restrictInput [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] {M : Matrix ((X × Y) × T) ((X × Y) × T) ℂ}
    (hM : InputDiagonal M) (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X) :
    M •ᵥ restrictInput v x = restrictInput (M •ᵥ v) x := by
  ext p
  simp only [ofLp_applyVec, ofLp_restrictInput, mulVec, dotProduct]
  by_cases hp : p.1.1 = x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1.1 = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
    · simp [hq, hM p q (by rw [hp]; exact Ne.symm hq)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q.1.1 = x
    · simp [hM p q (by rw [hq]; exact hp)]
    · simp [hq]

/-- The identity is block diagonal in the query input. -/
theorem inputDiagonal_one [DecidableEq X] [DecidableEq Y] [DecidableEq T] :
    InputDiagonal (1 : Matrix ((X × Y) × T) ((X × Y) × T) ℂ) :=
  fun p q h ↦ one_apply_ne (fun hpq ↦ h (by rw [hpq]))

/-- Products of block-diagonal operators are block diagonal. -/
theorem InputDiagonal.mul [Fintype X] [Fintype Y] [Fintype T]
    {M N : Matrix ((X × Y) × T) ((X × Y) × T) ℂ} (hM : InputDiagonal M)
    (hN : InputDiagonal N) : InputDiagonal (M * N) := fun p q h ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : p.1.1 = r.1.1
  · rw [hN r q (hr ▸ h), mul_zero]
  · rw [hM p r hr, zero_mul]

/-- Sums of block-diagonal operators are block diagonal. -/
theorem InputDiagonal.add {M N : Matrix ((X × Y) × T) ((X × Y) × T) ℂ} (hM : InputDiagonal M)
    (hN : InputDiagonal N) : InputDiagonal (M + N) := fun p q h ↦ by
  rw [Matrix.add_apply, hM p q h, hN p q h, add_zero]

/-- Differences of block-diagonal operators are block diagonal. -/
theorem InputDiagonal.sub {M N : Matrix ((X × Y) × T) ((X × Y) × T) ℂ} (hM : InputDiagonal M)
    (hN : InputDiagonal N) : InputDiagonal (M - N) := fun p q h ↦ by
  rw [Matrix.sub_apply, hM p q h, hN p q h, sub_zero]

/-- The adjoint of a block-diagonal operator is block diagonal. -/
theorem InputDiagonal.conjTranspose {M : Matrix ((X × Y) × T) ((X × Y) × T) ℂ}
    (hM : InputDiagonal M) : InputDiagonal Mᴴ := fun p q h ↦ by
  rw [conjTranspose_apply, hM q p (Ne.symm h), star_zero]

/-- An operator on the table register alone is block diagonal in the query input. -/
theorem inputDiagonal_one_kronecker [DecidableEq X] [DecidableEq Y] (K : Matrix T T ℂ) :
    InputDiagonal ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ K) := fun p q h ↦ by
  rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, kronecker_apply,
    one_apply_ne (fun hpq ↦ h (by rw [hpq])), zero_mul]

/-- A table oracle never changes the query input. -/
theorem inputDiagonal_tableOracle [DecidableEq X] [DecidableEq Y] [DecidableEq T] [AddCommGroup Y]
    (read : T → X → Y) :
    InputDiagonal (tableOracle read) := fun p q h ↦ by
  rw [tableOracle_apply]
  exact ite_eq_right_iff.mpr fun hpq ↦ absurd (by rw [hpq]; rfl) h

/-- On the block at `x`, a table oracle only uses the answers at `x`. -/
theorem tableOracle_applyVec_restrictInput [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [AddCommGroup Y] {read read' : T → X → Y} {x : X}
    (h : ∀ t, read t x = read' t x) (v : EuclideanSpace ℂ ((X × Y) × T)) :
    tableOracle read •ᵥ restrictInput v x = tableOracle read' •ᵥ restrictInput v x := by
  ext ⟨⟨x', y⟩, t⟩
  simp only [ofLp_applyVec, tableOracle_mulVec, ofLp_restrictInput]
  simp only [tableOracleEquiv, Equiv.coe_fn_symm_mk, oracleEquiv_symm_apply]
  by_cases hx : x' = x
  · subst hx
    simp [h]
  · simp [hx]

end blocks

/-! ## The commutator on the table register -/

section tableCommutator

/-- Cutting a table at the cell `c` into its value there and the rest. -/
theorem funSplitAt_symm_apply_self [DecidableEq C] (c : C) (a : Y) (r : {j // j ≠ c} → Y) :
    (Equiv.funSplitAt c Y).symm (a, r) c = a := by
  simp [Equiv.funSplitAt_symm_apply]

/-- Changing the cell `c` of a table cut at `c` changes only the value there. -/
@[simp]
theorem update_funSplitAt_symm [DecidableEq C] (c : C) (a b : Y) (r : {j // j ≠ c} → Y) :
    Function.update ((Equiv.funSplitAt c Y).symm (a, r)) c b =
      (Equiv.funSplitAt c Y).symm (b, r) := by
  funext j
  by_cases h : j = c
  · subst h
    simp
  · simp [h, Equiv.funSplitAt_symm_apply]

/-- A sum over `(X × Y) × (C → Y)` as a sum over the input, the table outside `c`, the response
and the value of the cell `c`. -/
theorem sum_table_split [Fintype X] [Fintype Y] [Fintype C] [DecidableEq C] (c : C)
    (G : (X × Y) × (C → Y) → ℝ) :
    ∑ p, G p = ∑ x, ∑ r : {j // j ≠ c} → Y, ∑ y, ∑ a,
      G ((x, y), (Equiv.funSplitAt c Y).symm (a, r)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ y, ∑ f, G ((x, y), f) =
      ∑ r : {j // j ≠ c} → Y, ∑ a, G ((x, y), (Equiv.funSplitAt c Y).symm (a, r)) :=
    fun y ↦ by
      rw [← Equiv.sum_comp (Equiv.funSplitAt c Y).symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h]
  exact Finset.sum_comm

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

/-- An operator on the cell `c` alone, tensored with the identity on `X × Y`, acts on the cell
`c` of the table. -/
theorem one_kronecker_piKron_update_mulVec (N : Matrix Y Y ℂ) (c : C)
    (w : (X × Y) × (C → Y) → ℂ) (m : X × Y) (f : C → Y) :
    (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
        piKron (Function.update (fun _ ↦ (1 : Matrix Y Y ℂ)) c N)) *ᵥ w) (m, f) =
      ∑ b, N (f c) b * w (m, Function.update f c b) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, piKron_update_one_apply]
  set F : (C → Y) → ℂ := fun g ↦ N (f c) (g c) * w (m, g)
  have hinj : Function.Injective (Function.update f c) := Function.update_injective f c
  have hmem : ∀ g, g ∈ Finset.univ.image (Function.update f c) ↔ g = Function.update f c (g c) :=
    fun g ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ by simp, fun h ↦ ⟨g c, h.symm⟩⟩
  calc ∑ g, (if g = Function.update f c (g c) then N (f c) (g c) * w (m, g) else 0)
      = ∑ g, if g ∈ Finset.univ.image (Function.update f c) then F g else 0 := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp only [hmem, F]
    _ = ∑ g ∈ Finset.univ.image (Function.update f c), F g := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ b, F (Function.update f c b) := Finset.sum_image fun b _ b' _ h ↦ hinj h
    _ = ∑ b, N (f c) b * w (m, Function.update f c b) := by simp [F]

/-- The allowed-answer embedding of the cell `c` alone, acting on the table register. -/
@[expose] noncomputable def cellEmbedAt (A : Finset Y) (c : C) :
    Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
    piKron (Function.update (fun _ ↦ (1 : Matrix Y Y ℂ)) c (cellEmbed A))

/-- The allowed-table embedding on every cell except `c`, acting on the table register. -/
@[expose] noncomputable def embedAway (A : C → Finset Y) (c : C) :
    Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
    piKron (Function.update (fun c' ↦ cellEmbed (A c')) c (1 : Matrix Y Y ℂ))

/-- The allowed projection on every cell except `c`, acting on the table register. -/
@[expose]
def projAway (A : C → Finset Y) (c : C) : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ
    piKron (Function.update (fun c' ↦ cellProj (A c')) c (1 : Matrix Y Y ℂ))

section away

variable (A : C → Finset Y) (c : C)

/-- The allowed-table embedding factors as the embedding of the cell `c` after the embedding of
the other cells. -/
theorem one_kronecker_embed_eq :
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A = cellEmbedAt (A c) c * embedAway A c := by
  rw [cellEmbedAt, embedAway, one_kronecker_mul_one_kronecker, piKron_mul, embed]
  congr 2
  funext c'
  by_cases h : c' = c
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The embedding of the cells other than `c` is a partial isometry onto its projection. -/
theorem conjTranspose_embedAway_mul_self :
    (embedAway A c : Matrix ((X × Y) × (C → Y)) _ ℂ)ᴴ * embedAway A c = projAway A c := by
  rw [embedAway, projAway, conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker,
    conjTranspose_piKron, piKron_mul]
  congr 2
  funext c'
  by_cases h : c' = c
  · subst h
    simp
  · simp [Function.update_of_ne h, conjTranspose_cellEmbed_mul_cellEmbed]

/-- The allowed tables are allowed outside the cell `c`. -/
theorem projAway_mul_allowedProj :
    projAway A c * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A := by
  rw [projAway, one_kronecker_mul_one_kronecker, ← piKron_cellProj, piKron_mul]
  congr 2
  funext c'
  by_cases h : c' = c
  · subst h
    simp
  · simp [Function.update_of_ne h, cellProj_mul_self]

end away

variable [AddCommGroup Y]

/-- The table oracle that reads the cell `c` at every input:
`|x, y⟩|f⟩ ↦ |x, y + f c⟩|f⟩`. -/
@[expose] noncomputable def cellQuery (c : C) : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
  tableOracle fun (f : C → Y) (_ : X) ↦ f c

/-- The entries of the commutator of the cell oracle with the embedding of its cell. -/
theorem cellCommutator_mulVec (A : Finset Y) (c : C) (w : (X × Y) × (C → Y) → ℂ) (x : X) (y : Y)
    (f : C → Y) :
    ((cellQuery c * cellEmbedAt A c - cellEmbedAt A c * cellQuery c) *ᵥ w) ((x, y), f) =
      ∑ b, cellEmbed A (f c) b *
        (w ((x, y - f c), Function.update f c b) - w ((x, y - b), Function.update f c b)) := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply, cellQuery, tableOracle_mulVec]
  simp only [tableOracleEquiv, Equiv.coe_fn_symm_mk, oracleEquiv_symm_apply, cellEmbedAt,
    one_kronecker_piKron_update_mulVec, tableOracle_mulVec, Function.update_self, mul_sub,
    Finset.sum_sub_distrib]

/-- The commutator of the cell oracle with the embedding of its cell, on the full table register:
squared norm at most `AllowedCell.cellCost |A| |Y|` times that of the input. -/
theorem norm_sq_cellCommutator_le {A : Finset Y} (hA : A.Nonempty) (c : C)
    (z : EuclideanSpace ℂ ((X × Y) × (C → Y))) :
    ‖(cellQuery c * cellEmbedAt A c - cellEmbedAt A c * cellQuery c) •ᵥ z‖ ^ 2 ≤
      AllowedCell.cellCost A.card (Fintype.card Y) * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_table_split c,
    sum_table_split c (fun p ↦ ‖z.ofLp p‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [ofLp_applyVec, cellCommutator_mulVec, funSplitAt_symm_apply_self,
    update_funSplitAt_symm]
  exact sum_norm_sq_cellCommutator_le hA fun y b ↦
    z.ofLp ((x, y), (Equiv.funSplitAt c Y).symm (b, r))

variable (A : C → Finset Y) (c : C)

/-- The embedding of the cells other than `c` commutes with the oracle reading the cell `c`. -/
theorem cellQuery_mul_embedAway :
    cellQuery c * embedAway A c =
      embedAway A c * (cellQuery c : Matrix ((X × Y) × (C → Y)) _ ℂ) := by
  refine tableOracle_mul_one_kronecker_comm _ _ fun f g h ↦ ?_
  funext _
  by_contra hfg
  refine h (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
  simp [hfg]

/-- The commutator of the oracle reading the cell `c` with the allowed-table embedding, on a
vector of allowed tables: squared norm at most `AllowedCell.cellCost |A c| |Y|` times that of the
vector. -/
theorem norm_sq_commutator_cellQuery_le (hA : (A c).Nonempty)
    (z : EuclideanSpace ℂ ((X × Y) × (C → Y)))
    (hz : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) •ᵥ z = z) :
    ‖(cellQuery c * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) -
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) * cellQuery c) •ᵥ z‖ ^ 2 ≤
      AllowedCell.cellCost (A c).card (Fintype.card Y) * ‖z‖ ^ 2 := by
  have hfac : cellQuery (X := X) (Y := Y) c * (cellEmbedAt (A c) c * embedAway A c) -
      cellEmbedAt (A c) c * embedAway A c * cellQuery c =
      (cellQuery c * cellEmbedAt (A c) c - cellEmbedAt (A c) c * cellQuery c) * embedAway A c := by
    rw [Matrix.mul_assoc (cellEmbedAt (A c) c), ← cellQuery_mul_embedAway, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hiso : ‖embedAway A c •ᵥ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_applyVec, conjTranspose_embedAway_mul_self, ← hz, ← mul_applyVec,
      projAway_mul_allowedProj, hz, re_inner_self]
  rw [one_kronecker_embed_eq A c, hfac, mul_applyVec, ← hiso]
  exact norm_sq_cellCommutator_le hA c _

end tableCommutator

/-! ## The routed oracle against its reference -/

section main

/-- The routed table oracle never changes the query input. -/
theorem inputDiagonal_routedQuery [DecidableEq X] [DecidableEq Y] [Fintype C] [AddCommGroup Y]
    (route : X → C ⊕ Y) : InputDiagonal (routedQuery (C := C) route) :=
  inputDiagonal_tableOracle _

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  [AddCommGroup Y] (route : X → C ⊕ Y) (A : C → Finset Y)

/-- The reference oracle never changes the query input. -/
theorem inputDiagonal_refQuery : InputDiagonal (refQuery route A) := by
  have hJ := inputDiagonal_one_kronecker (X := X) (Y := Y) (embed A)
  exact ((hJ.mul (inputDiagonal_routedQuery route)).mul hJ.conjTranspose).add
    (inputDiagonal_one.sub (hJ.mul hJ.conjTranspose))

/-- On embedded allowed tables, the difference of the routed oracle and its reference is the
commutator of the routed oracle with the embedding. -/
theorem routedQuery_sub_refQuery_applyVec (w : EuclideanSpace ℂ ((X × Y) × (C → Y))) :
    (routedQuery route - refQuery route A) •ᵥ
        (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) •ᵥ
          (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) •ᵥ w)) =
      (routedQuery route * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) -
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A) * routedQuery route) •ᵥ
        (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) •ᵥ w) := by
  rw [← mul_applyVec, ← mul_applyVec, ← mul_applyVec, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.sub_mul, refQuery_embed, Matrix.mul_assoc (routedQuery route)]

/-- Suppose each routed cell has forbidden fraction at most `p x < 1`. On embedded allowed tables,
the squared distance between the two query outputs is at most `∑ x, ‖v_x‖² · 2 p x / (1 - p x)
^ 2`. Each term uses the mass of input `x`. Constant routes contribute zero. -/
theorem query_commutator_sq_le (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    (v : EuclideanSpace ℂ ((X × Y) × (C → Y)))
    (hv : v ∈ LinearMap.range
      (toEuclideanLin ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)))) :
    ‖(routedQuery route - refQuery route A) •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x * (2 * p x / (1 - p x) ^ 2) := by
  obtain ⟨w₀, rfl⟩ := hv
  set J : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ embed A with hJ
  set P : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A with hP
  set U := routedQuery (C := C) route with hU
  set w := P •ᵥ w₀ with hw_def
  have hv : toEuclideanLin ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) w₀ =
      J •ᵥ w := by
    rw [← one_kronecker_mul_one_kronecker, mul_applyVec]
  have hw : P •ᵥ w = w := by
    rw [hw_def, ← mul_applyVec, hP, one_kronecker_mul_one_kronecker, allowedProj_mul_self]
  have hJd : InputDiagonal J := inputDiagonal_one_kronecker _
  have hPd : InputDiagonal P := inputDiagonal_one_kronecker _
  have hUd : InputDiagonal U := inputDiagonal_routedQuery route
  have hKd : InputDiagonal (U * J - J * U) := (hUd.mul hJd).sub (hJd.mul hUd)
  rw [hv, routedQuery_sub_refQuery_applyVec, ← hw_def, norm_sq_eq_sum_inputMass]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  set r := restrictInput w x with hr
  have hrP : P •ᵥ r = r := by rw [hr, hPd.applyVec_restrictInput, hw]
  have hmass : inputMass (J •ᵥ w) x = ‖r‖ ^ 2 := by
    rw [← norm_sq_restrictInput, ← hJd.applyVec_restrictInput, norm_sq_applyVec,
      conjTranspose_one_kronecker_embed_mul, hrP, re_inner_self]
  have hcomm : inputMass ((U * J - J * U) •ᵥ w) x =
      ‖(tableOracle (fun f (_ : X) ↦ routedRead route f x) * J -
        J * tableOracle (fun f (_ : X) ↦ routedRead route f x)) •ᵥ r‖ ^ 2 := by
    have hJr : J •ᵥ r = restrictInput (J •ᵥ w) x := hJd.applyVec_restrictInput w x
    rw [← norm_sq_restrictInput, ← hKd.applyVec_restrictInput, sub_applyVec, sub_applyVec,
      mul_applyVec, mul_applyVec, mul_applyVec, mul_applyVec, hU, routedQuery,
      tableOracle_applyVec_restrictInput (read' := fun f (_ : X) ↦ routedRead route f x)
        (fun _ ↦ rfl),
      hJr, tableOracle_applyVec_restrictInput (read' := fun f (_ : X) ↦ routedRead route f x)
        (fun _ ↦ rfl)]
  rw [hcomm, hmass]
  have hcost0 : 0 ≤ 2 * p x / (1 - p x) ^ 2 := by
    have := hp0 x
    positivity
  rcases hx : route x with c | y₀
  · -- an input routed to the cell `c`
    have hread : (fun f (_ : X) ↦ routedRead route f x) = fun (f : C → Y) (_ : X) ↦ f c := by
      funext f _
      simp [routedRead, hx]
    rw [hread]
    rcases isEmpty_or_nonempty Y with hY | hY
    · have h0 : ∀ z : EuclideanSpace ℂ ((X × Y) × (C → Y)), ‖z‖ ^ 2 = 0 := fun z ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_of_isEmpty _
      rw [h0, h0, zero_mul]
    · have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
      have hforb : (Fintype.card Y : ℝ) - (A c).card ≤ p x * Fintype.card Y := by
        have h := hA x c hx
        rwa [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)] at h
      have hk : (0 : ℝ) < (A c).card := by
        by_contra hk
        have hk0 : ((A c).card : ℝ) = 0 := le_antisymm (not_lt.mp hk) (Nat.cast_nonneg _)
        rw [hk0, sub_zero] at hforb
        nlinarith [hp x]
      have hAne : (A c).Nonempty := Finset.card_pos.mp (by exact_mod_cast hk)
      calc _ ≤ AllowedCell.cellCost (A c).card (Fintype.card Y) * ‖r‖ ^ 2 :=
            norm_sq_commutator_cellQuery_le A c hAne r hrP
        _ ≤ 2 * p x / (1 - p x) ^ 2 * ‖r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (AllowedCell.cellCost_le _ _ _ hk (by exact_mod_cast Finset.card_le_univ _) (hp0 x)
                (hp x) hforb) (sq_nonneg _)
        _ = ‖r‖ ^ 2 * (2 * p x / (1 - p x) ^ 2) := mul_comm _ _
  · -- an input routed to the constant `y₀`: the oracle commutes with the embedding
    have hread : (fun f (_ : X) ↦ routedRead route f x) = fun (_ : C → Y) (_ : X) ↦ y₀ := by
      funext f _
      simp [routedRead, hx]
    rw [hread, tableOracle_mul_one_kronecker_comm _ _ fun _ _ _ ↦ rfl, sub_self, map_zero,
      LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) hcost0

end main

/-! ## Mixed inputs

The bounds above are stated for vectors. A positive semidefinite operator `ρ` is a sum of
rank-one operators `|w⟩⟨w|`. A bound `‖Φ w‖² ≤ ∑ x, ‖w_x‖² c x` on every vector gives
`tr (Φ ρ Φ†) ≤ ∑ x, tr ρ_x · c x`, where `tr ρ_x` is the trace of the block of `ρ` at the query
input `x` (`AllowedTable.inputTrace`). -/

section mixed

open scoped ComplexOrder

variable {T : Type}

/-- The trace of the block of an operator `ρ` on `(X × Y) × T` at the query input `x`: the real
part of the sum of its diagonal entries at input `x`. -/
@[expose]
noncomputable def inputTrace [Fintype Y] [Fintype T] (ρ : Matrix ((X × Y) × T) ((X × Y) × T) ℂ)
    (x : X) : ℝ :=
  ∑ y, ∑ t, (ρ ((x, y), t) ((x, y), t)).re

/-- The block traces add up to the trace. -/
theorem sum_inputTrace [Fintype X] [Fintype Y] [Fintype T]
    (ρ : Matrix ((X × Y) × T) ((X × Y) × T) ℂ) : ∑ x, inputTrace ρ x = ρ.trace.re := by
  simp only [inputTrace, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Fintype.sum_prod_type]

/-- The block traces of a positive semidefinite operator are nonnegative. -/
theorem inputTrace_nonneg [Fintype Y] [Fintype T] {ρ : Matrix ((X × Y) × T) ((X × Y) × T) ℂ}
    (hρ : ρ.PosSemidef) (x : X) : 0 ≤ inputTrace ρ x :=
  Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun t _ ↦
    Complex.nonneg_iff.mp (hρ.diag_nonneg (i := ((x, y), t))) |>.1

/-- The product of a complex number with its conjugate is its squared norm. -/
private theorem mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Vector bounds lift to mixed inputs.** If an operator `Φ` satisfies
`‖Φ w‖² ≤ ∑ x, ‖w_x‖² c x` on every vector `w` of `(X × Y) × T`, then on every positive
semidefinite operator `ρ`, `tr (Φ ρ Φ†) ≤ ∑ x, tr ρ_x · c x`. -/
theorem re_trace_conj_le_sum_inputTrace [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] {p : Type} [Fintype p] (Φ : Matrix p ((X × Y) × T) ℂ)
    (c : X → ℝ)
    (hΦ : ∀ w : EuclideanSpace ℂ ((X × Y) × T), ‖Φ •ᵥ w‖ ^ 2 ≤ ∑ x, inputMass w x * c x)
    {ρ : Matrix ((X × Y) × T) ((X × Y) × T) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj Φ ρ).trace.re ≤ ∑ x, inputTrace ρ x * c x := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have hterm : ∀ i, (MatrixMap.conj Φ (vecMulVec (v i) (star (v i)))).trace.re =
      ‖Φ •ᵥ WithLp.toLp 2 (v i)‖ ^ 2 := fun i ↦ by
    rw [MatrixMap.conj_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
      EuclideanSpace.norm_sq_eq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [diag_apply, vecMulVec_apply, Pi.star_apply, mul_star_self_eq, Complex.ofReal_re]
    rfl
  have hblock : ∀ x, inputTrace (∑ i, vecMulVec (v i) (star (v i))) x =
      ∑ i, inputMass (WithLp.toLp 2 (v i)) x := fun x ↦ by
    simp only [inputTrace, inputMass, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
      mul_star_self_eq, Complex.re_sum, Complex.ofReal_re]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  simp only [map_sum, Matrix.trace_sum, Complex.re_sum, hterm, hblock, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hΦ _

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  (A : C → Finset Y)

/-- The allowed projection on the table register is an orthogonal projection. -/
theorem isStarProjection_one_kronecker_allowedProj :
    IsStarProjection ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A) where
  isIdempotentElem := by
    rw [IsIdempotentElem, one_kronecker_mul_one_kronecker, allowedProj_mul_self]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_one_kronecker,
      conjTranspose_allowedProj]

/-- The embedded allowed projection `1 ⊗ J P` is a partial isometry with initial space the
allowed tables. -/
theorem conjTranspose_mul_self_one_kronecker_embed_mul_allowedProj :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A))ᴴ *
        ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ allowedProj A := by
  rw [conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker, conjTranspose_mul,
    conjTranspose_allowedProj, Matrix.mul_assoc, ← Matrix.mul_assoc (embed A)ᴴ,
    conjTranspose_embed_mul_embed, allowedProj_mul_self, allowedProj_mul_self]

/-- Embedding the allowed tables does not increase the mass of any query input. -/
theorem inputMass_applyVec_one_kronecker_embed_le (w : EuclideanSpace ℂ ((X × Y) × (C → Y)))
    (x : X) :
    inputMass (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) •ᵥ w) x ≤
      inputMass w x := by
  have hK := inputDiagonal_one_kronecker (X := X) (Y := Y) (embed A * allowedProj A)
  rw [← norm_sq_restrictInput, ← hK.applyVec_restrictInput, norm_sq_applyVec,
    conjTranspose_mul_self_one_kronecker_embed_mul_allowedProj,
    ← norm_sq_applyVec_of_isStarProjection (isStarProjection_one_kronecker_allowedProj A),
    ← norm_sq_restrictInput]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_applyVec_le_of_isStarProjection (isStarProjection_one_kronecker_allowedProj A) _) 2

/-- **The allowed-table commutator bound on mixed inputs.** Under the hypotheses of
`AllowedTable.query_commutator_sq_le`, for every positive semidefinite operator `ρ` on the query
and table registers, the difference `U - R` of the routed oracle and its reference, applied to
the embedded allowed part `(1 ⊗ J P) ρ (1 ⊗ J P)†` of `ρ`, has trace at most
`∑ x, tr ρ_x · 2 p x / (1 - p x) ^ 2`. The input `(1 ⊗ J P) ρ (1 ⊗ J P)†` is
`(conj (J P)).amplifyLeft (X × Y) ρ` (`MatrixMap.amplifyLeft_conj`). -/
theorem re_trace_conj_commutator_le [AddCommGroup Y] (route : X → C ⊕ Y) (p : X → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    {ρ : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (routedQuery route - refQuery route A)
        (MatrixMap.conj ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) ρ)).trace.re
      ≤ ∑ x, inputTrace ρ x * (2 * p x / (1 - p x) ^ 2) := by
  rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  refine re_trace_conj_le_sum_inputTrace _ _ (fun w ↦ ?_) hρ
  rw [mul_applyVec]
  refine (query_commutator_sq_le route A p hp0 hp hA _ ⟨w, rfl⟩).trans
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (inputMass_applyVec_one_kronecker_embed_le A w x) ?_)
  have := hp0 x
  have := hp x
  positivity

end mixed

end AllowedTable

end Quantum
