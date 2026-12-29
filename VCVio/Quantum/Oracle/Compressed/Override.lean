/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.AllowedTable
public import VCVio.Quantum.Oracle.Compressed.TensorRight
public import QuantumFoundations.Pure.Tensor
public import VCVio.Quantum.VC.Compressed
import Mathlib.Data.ZMod.Defs

/-!
# Hidden overrides against the allowed-table reference

For input `x` and hidden value `g`, `AllowedTable.overrideRead` returns `ans g x` when
`hit g x` holds. Otherwise it reads through the routed table. The hidden register starts
in a uniform superposition. We compare the real oracle on the embedded allowed table with
the reference operator `refQuery ⊗ 1`. The latter acts as the identity on the hidden register
for every input. We bound the squared distance between the two output vectors.

## Main definitions

* `AllowedTable.overrideQuery route hit ans`: the real oracle, block diagonal in the hidden
  register.
* `AllowedTable.uniformState G`: the uniform superposition of the hidden register.
* `AllowedTable.tensorColumn u`: the operator `w ↦ w ⊗ u` that adjoins the vector `u`.

## Main statements

* `AllowedTable.override_sq_le`: if a uniform `g` overrides `x` with probability at most `δ x`,
  the squared distance is at most `∑ x, ‖v_x‖² (4 δ x + 2 p x / (1 - p x)²)`. An overridden input
  costs at most `4 ‖v_x‖²` because both oracles are isometries. A non-overridden input costs the
  commutator bound `AllowedTable.query_commutator_sq_le`.
* `AllowedTable.re_trace_conj_override_le`: the same bound on mixed inputs, for the operator
  `(1 ⊗ J P) ρ (1 ⊗ J P)† ⊗ |u⟩⟨u|` with `ρ` positive semidefinite and `tr ρ_x` in place of
  `‖v_x‖²`.
* `AllowedTable.re_trace_conj_override_amplifyLeft_le` and
  `AllowedTable.ofReal_re_trace_conj_override_amplifyLeft_le`: the mixed bound in the register
  order `(X × Y) × ((C → Y) × G)` of a runtime with an added hidden register, on the image of `ρ`
  under `tensorRight (C → Y) σ_G ∘ conj (J P)`, and its charge `κ · tr ρ` for a uniform cost
  bound `κ`: the per-call hypothesis of a rank comparison.
* `AllowedTable.submatrix_overrideQuery_prodAssoc`: in that register order the real query is the
  table oracle of `overrideRead` on the joint register `(C → Y) × G`.

A private toy instance over `ZMod 4` with one forbidden answer closes the file.
-/

public section

namespace Quantum

open Matrix
open scoped Kronecker

namespace AllowedTable

/-! ## Block-diagonal operators on product vectors -/

section blockDiagonal

variable {n G : Type}

/-- A Kronecker product with the identity of the control register is block diagonal with
constant blocks. -/
theorem kronecker_one_eq_blockDiagonal [DecidableEq G] (M : Matrix n n ℂ) :
    M ⊗ₖ (1 : Matrix G G ℂ) = blockDiagonal fun _ ↦ M := by
  ext ⟨i, g⟩ ⟨j, g'⟩
  by_cases h : g = g'
  · subst h
    simp
  · simp [blockDiagonal_apply, h]

variable [Fintype n] [DecidableEq n] [Fintype G] [DecidableEq G]

/-- On a product vector, the squared output norm is the sum of the squared block norms weighted by
the squared control amplitudes. -/
theorem norm_sq_blockDiagonal_applyVec_tensorVec (D : G → Matrix n n ℂ)
    (v : EuclideanSpace ℂ n) (u : EuclideanSpace ℂ G) :
    ‖blockDiagonal D •ᵥ (v ⊗ᵥ u)‖ ^ 2 = ∑ g, ‖u.ofLp g‖ ^ 2 * ‖D g •ᵥ v‖ ^ 2 := by
  have hentry : ∀ i g, (blockDiagonal D •ᵥ (v ⊗ᵥ u)).ofLp (i, g) =
      (D g •ᵥ v).ofLp i * u.ofLp g := fun i g ↦ by
    simp only [ofLp_applyVec, mulVec, dotProduct, ofLp_tensorVec_apply, blockDiagonal_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single g (fun g' _ hg' ↦ by
      simp [Ne.symm hg']) (by simp), Finset.sum_mul]
    simp [mul_assoc]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hentry, norm_mul, mul_pow, mul_comm]

end blockDiagonal

/-! ## The uniform superposition -/

section uniform

/-- The uniform superposition of the hidden register. -/
@[expose] noncomputable def uniformState (G : Type) [Fintype G] : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ)

variable {G : Type} [Fintype G]

/-- Each amplitude of the uniform superposition has squared modulus `1 / |G|`. -/
theorem norm_sq_ofLp_uniformState (g : G) :
    ‖(uniformState G).ofLp g‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ := by
  simp [uniformState, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The density matrix of the uniform superposition of `G` (`Quantum.uniformState`) is the
rank-one operator of the uniform vector `AllowedTable.uniformState G`. -/
theorem matrix_uniformState_eq_vecMulVec [Nonempty G] :
    (Quantum.uniformState G).matrix =
      vecMulVec (AllowedTable.uniformState G).ofLp (star (AllowedTable.uniformState G).ofLp) := by
  ext g g'
  simp [matrix_uniformState, uniformColumnOn, AllowedTable.uniformState, Quantum.cellAmp,
    Matrix.mul_apply, vecMulVec_apply]

end uniform

/-! ## The real oracle with hidden overrides -/

section override

variable {X Y C G : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]

/-- The answer at input `x` when the hidden register holds `g`: the hidden answer `ans g x` if `g`
overrides `x`, and the routed answer read off the table `f` otherwise. -/
@[expose] def overrideRead (route : X → C ⊕ Y) (hit : G → X → Bool) (ans : G → X → Y) (g : G)
    (f : C → Y) (x : X) : Y :=
  if hit g x then ans g x else routedRead route f x

/-- The real query with hidden overrides: controlled in the computational basis of the hidden
register `G`, it is the table oracle of `AllowedTable.overrideRead route hit ans g` on the block
of `g`. -/
@[expose]
noncomputable def overrideQuery (route : X → C ⊕ Y) (hit : G → X → Bool) (ans : G → X → Y) :
    Matrix (((X × Y) × (C → Y)) × G) (((X × Y) × (C → Y)) × G) ℂ :=
  blockDiagonal fun g ↦ tableOracle (overrideRead route hit ans g)

variable (route : X → C ⊕ Y) (A : C → Finset Y) (hit : G → X → Bool) (ans : G → X → Y)

/-- **The override bound.** Run the real oracle with hidden overrides on an embedded allowed
table and a uniformly distributed hidden register, and compare it with the reference oracle.
If a uniform hidden value overrides the input `x` with probability at most `δ x`, and every input
routed to a cell sees at most a fraction `p x < 1` of forbidden answers in it, the squared
distance is at most `∑ x, ‖v_x‖² (4 δ x + 2 p x / (1 - p x) ^ 2)`, where `‖v_x‖²` is the mass of
the query input `x`. -/
theorem override_sq_le (p δ : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    (hδ : ∀ x, ((Finset.univ.filter fun g ↦ hit g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    (v : EuclideanSpace ℂ ((X × Y) × (C → Y)))
    (hv : v ∈ LinearMap.range
      (toEuclideanLin ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)))) :
    ‖(overrideQuery route hit ans - refQuery route A ⊗ₖ (1 : Matrix G G ℂ)) •ᵥ
        (v ⊗ᵥ uniformState G)‖ ^ 2 ≤
      ∑ x, inputMass v x * (4 * δ x + 2 * p x / (1 - p x) ^ 2) := by
  set R := refQuery route A
  set cost : X → ℝ := fun x ↦ 2 * p x / (1 - p x) ^ 2 with hcost
  have hcost0 : ∀ x, 0 ≤ cost x := fun x ↦ by
    have := hp0 x
    simp only [hcost]
    positivity
  set K : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)
  have hKd : InputDiagonal K := inputDiagonal_one_kronecker _
  have hRd : InputDiagonal R := inputDiagonal_refQuery route A
  -- the bound for one hidden value and one input
  have hblock : ∀ g x, ‖(tableOracle (overrideRead route hit ans g) - R) •ᵥ restrictInput v x‖ ^ 2
      ≤ inputMass v x * ((if hit g x then 4 else 0) + cost x) := fun g x ↦ by
    by_cases hgx : hit g x = true
    · have hQ := norm_applyVec_of_isometry
        (conjTranspose_tableOracle_mul_self (overrideRead route hit ans g)) (restrictInput v x)
      have hR := norm_applyVec_of_isometry (refQuery_unitary route A) (restrictInput v x)
      have hle := norm_sub_le (tableOracle (overrideRead route hit ans g) •ᵥ restrictInput v x)
        (R •ᵥ restrictInput v x)
      rw [hQ, hR, ← sub_applyVec] at hle
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [← norm_sq_restrictInput]
      simp only [hgx, ↓reduceIte]
      nlinarith [hcost0 x, sq_nonneg ‖restrictInput v x‖]
    · rw [Bool.not_eq_true] at hgx
      simp only [hgx, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [sub_applyVec,
        tableOracle_applyVec_restrictInput (read' := routedRead route) (fun f ↦ by
          simp [overrideRead, hgx]), ← sub_applyVec]
      obtain ⟨w, rfl⟩ := hv
      have hr : restrictInput (toEuclideanLin K w) x ∈ LinearMap.range (toEuclideanLin K) :=
        ⟨restrictInput w x, hKd.applyVec_restrictInput w x⟩
      refine (query_commutator_sq_le route A p hp0 hp hA _ hr).trans (le_of_eq ?_)
      simp [inputMass_restrictInput, hcost]
  -- sum over the inputs for one hidden value
  have hrow : ∀ g, ‖(tableOracle (overrideRead route hit ans g) - R) •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x * ((if hit g x then 4 else 0) + cost x) := fun g ↦ by
    have hd : InputDiagonal (tableOracle (overrideRead route hit ans g) - R) :=
      (inputDiagonal_tableOracle _).sub hRd
    rw [norm_sq_eq_sum_inputMass]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← norm_sq_restrictInput, ← hd.applyVec_restrictInput]
    exact hblock g x
  have hM : overrideQuery route hit ans - R ⊗ₖ (1 : Matrix G G ℂ) =
      blockDiagonal fun g ↦ tableOracle (overrideRead route hit ans g) - R := by
    rw [kronecker_one_eq_blockDiagonal, overrideQuery, ← blockDiagonal_sub]
    rfl
  rw [hM, norm_sq_blockDiagonal_applyVec_tensorVec]
  simp only [norm_sq_ofLp_uniformState]
  calc ∑ g, (Fintype.card G : ℝ)⁻¹ * ‖(tableOracle (overrideRead route hit ans g) - R) •ᵥ v‖ ^ 2
      ≤ ∑ g, (Fintype.card G : ℝ)⁻¹ *
          ∑ x, inputMass v x * ((if hit g x then 4 else 0) + cost x) :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hrow g) (by positivity)
    _ = ∑ x, inputMass v x *
          (4 * (((Finset.univ.filter fun g ↦ hit g x = true).card : ℝ) / Fintype.card G) +
            (Fintype.card G : ℝ) / Fintype.card G * cost x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ x, inputMass v x * (4 * δ x + cost x) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (inputMass_nonneg v x)
        have hG : (Fintype.card G : ℝ) / Fintype.card G ≤ 1 := div_self_le_one _
        nlinarith [hδ x, hcost0 x]

end override

/-! ## Mixed inputs

`AllowedTable.override_sq_le` bounds the override difference on a product vector `v ⊗ u`, with
`v` an embedded allowed table and `u` the uniform superposition of the hidden register. Every
positive semidefinite `ρ` on the query and table registers is a sum of rank-one operators, so the
bound lifts to the operator `(1 ⊗ J P) ρ (1 ⊗ J P)† ⊗ |u⟩⟨u|`: this is the per-call bound of a
rank weight (a rank comparison) for the intertwining map
`tensorRight (C → Y) |u⟩⟨u| ∘ conj (J P)`, whose source run is the run on the allowed tables. -/

section column

variable {n G : Type} [DecidableEq n]

/-- The operator `w ↦ w ⊗ u` from a register `n` to `n × G`, which adjoins the vector `u` of a
second register. -/
@[expose] def tensorColumn (u : G → ℂ) : Matrix (n × G) n ℂ :=
  of fun q j ↦ if q.1 = j then u q.2 else 0

/-- The column operator adjoins its vector: `tensorColumn u w = w ⊗ u`. -/
theorem tensorColumn_applyVec [Fintype n] (u : EuclideanSpace ℂ G) (w : EuclideanSpace ℂ n) :
    tensorColumn u.ofLp •ᵥ w = w ⊗ᵥ u := by
  ext ⟨i, g⟩
  simp [mulVec, dotProduct, tensorColumn, mul_comm]

/-- Conjugation by the column operator tensors with the rank-one operator of its vector:
`conj (tensorColumn u) M = M ⊗ |u⟩⟨u|`. -/
theorem conj_tensorColumn [Fintype n] (u : G → ℂ) (M : Matrix n n ℂ) :
    MatrixMap.conj (tensorColumn u) M = M ⊗ₖ vecMulVec u (star u) := by
  ext ⟨i, g⟩ ⟨i', g'⟩
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, tensorColumn, of_apply,
    kronecker_apply, vecMulVec_apply, Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

end column

section mixed

open scoped ComplexOrder

variable {X Y C G : Type}

/-- The trace is invariant under a relabelling of the basis. -/
private theorem trace_submatrix_equiv {m m' : Type} [Fintype m] [Fintype m'] (e : m' ≃ m)
    (M : Matrix m m ℂ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

/-- Grouped with the table register, the hidden register turns the real query with hidden
overrides into one table oracle on the joint register `(C → Y) × G`, which reads the table and
the hidden value together. -/
theorem submatrix_overrideQuery_prodAssoc [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
    [Fintype C] [DecidableEq G] (route : X → C ⊕ Y) (hit : G → X → Bool) (ans : G → X → Y) :
    (overrideQuery route hit ans).submatrix (Equiv.prodAssoc (X × Y) (C → Y) G).symm
        (Equiv.prodAssoc (X × Y) (C → Y) G).symm =
      tableOracle fun (t : (C → Y) × G) (x : X) ↦ overrideRead route hit ans t.2 t.1 x := by
  ext ⟨⟨x, y⟩, f, g⟩ ⟨⟨x', y'⟩, f', g'⟩
  by_cases hg : g = g'
  · subst hg
    simp [overrideQuery, tableOracle_apply]
  · simp [overrideQuery, tableOracle_apply, blockDiagonal_apply_ne _ _ _ hg, hg]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype C]
  [DecidableEq C] [Fintype G] [DecidableEq G]
  (route : X → C ⊕ Y) (A : C → Finset Y) (hit : G → X → Bool) (ans : G → X → Y)

/-- **The override bound on mixed inputs.** Under the hypotheses of `AllowedTable.override_sq_le`,
for every positive semidefinite operator `ρ` on the query and table registers, the difference
between the real query with hidden overrides and the reference query, applied to the embedded
allowed part of `ρ` beside the uniform hidden register, has trace at most
`∑ x, tr ρ_x (4 δ x + 2 p x / (1 - p x) ^ 2)`. -/
theorem re_trace_conj_override_le [Nonempty G] (p δ : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    (hδ : ∀ x, ((Finset.univ.filter fun g ↦ hit g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    {ρ : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (overrideQuery route hit ans - refQuery route A ⊗ₖ (1 : Matrix G G ℂ))
        (MatrixMap.conj ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) ρ ⊗ₖ
          (Quantum.uniformState G).matrix)).trace.re ≤
      ∑ x, inputTrace ρ x * (4 * δ x + 2 * p x / (1 - p x) ^ 2) := by
  set u := AllowedTable.uniformState G
  set K : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)
  rw [matrix_uniformState_eq_vecMulVec, ← conj_tensorColumn, ← LinearMap.comp_apply,
    ← MatrixMap.conj_mul, ← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  refine re_trace_conj_le_sum_inputTrace _ _ (fun w ↦ ?_) hρ
  rw [mul_applyVec, mul_applyVec, tensorColumn_applyVec]
  refine (override_sq_le route A hit ans p δ hp0 hp hA hδ _ ⟨w, rfl⟩).trans
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (inputMass_applyVec_one_kronecker_embed_le A w x) ?_)
  have hδ0 : 0 ≤ δ x := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hδ x)
  have := hp0 x
  have := hp x
  positivity

/-- **The override bound in the register order of a runtime with an added register.** The same
bound as `AllowedTable.re_trace_conj_override_le`, with the hidden register grouped with the table
register as in `Quantum.QuantumRuntime.addRegister`: the input is the image of `ρ` under the left
amplification of `tensorRight (C → Y) σ_G ∘ conj (J P)`, with `σ_G` the uniform superposition of
`G`, and the difference is reassociated to `(X × Y) × ((C → Y) × G)`. Its real query is a table
oracle on the joint register (`AllowedTable.submatrix_overrideQuery_prodAssoc`). -/
theorem re_trace_conj_override_amplifyLeft_le [Nonempty G] (p δ : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    (hδ : ∀ x, ((Finset.univ.filter fun g ↦ hit g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    {ρ : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj
        ((overrideQuery route hit ans - refQuery route A ⊗ₖ (1 : Matrix G G ℂ)).submatrix
          (Equiv.prodAssoc (X × Y) (C → Y) G).symm (Equiv.prodAssoc (X × Y) (C → Y) G).symm)
        (MatrixMap.amplifyLeft (MatrixMap.tensorRight (C → Y) (Quantum.uniformState G).matrix ∘ₗ
          MatrixMap.conj (embed A * allowedProj A)) (X × Y) ρ)).trace.re ≤
      ∑ x, inputTrace ρ x * (4 * δ x + 2 * p x / (1 - p x) ^ 2) := by
  rw [MatrixMap.amplifyLeft_comp, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_tensorRight_apply, MatrixMap.conj_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, trace_submatrix_equiv, ← MatrixMap.conj_apply]
  exact re_trace_conj_override_le route A hit ans p δ hp0 hp hA hδ hρ

/-- Suppose `4 δ x + 2 p x / (1 - p x) ^ 2 ≤ κ` for every input. For a positive semidefinite
source `ρ`, the override difference costs at most `κ · tr ρ` in the amplified register order. -/
theorem ofReal_re_trace_conj_override_amplifyLeft_le [Nonempty G] (p δ : X → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x < 1)
    (hA : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y)
    (hδ : ∀ x, ((Finset.univ.filter fun g ↦ hit g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    (κ : ℝ) (hκ : ∀ x, 4 * δ x + 2 * p x / (1 - p x) ^ 2 ≤ κ)
    {ρ : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal
        (MatrixMap.conj ((overrideQuery route hit ans - refQuery route A ⊗ₖ
            (1 : Matrix G G ℂ)).submatrix
          (Equiv.prodAssoc (X × Y) (C → Y) G).symm (Equiv.prodAssoc (X × Y) (C → Y) G).symm)
          (MatrixMap.amplifyLeft (MatrixMap.tensorRight (C → Y) (Quantum.uniformState G).matrix ∘ₗ
            MatrixMap.conj (embed A * allowedProj A)) (X × Y) ρ)).trace.re ≤
      ENNReal.ofReal κ * ENNReal.ofReal ρ.trace.re := by
  have hle := re_trace_conj_override_amplifyLeft_le route A hit ans p δ hp0 hp hA hδ hρ
  rcases le_or_gt 0 κ with hκ0 | hκ0
  · rw [← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    rw [← sum_inputTrace, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ by
      rw [mul_comm κ]
      exact mul_le_mul_of_nonneg_left (hκ x) (inputTrace_nonneg hρ x)
  · -- a negative charge bounds no cost, so there is no input and the trace is not positive
    have hX : IsEmpty X := ⟨fun x ↦ by
      have hδ0 : 0 ≤ δ x := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hδ x)
      have := hp0 x
      have := hp x
      have hcost : 0 ≤ 4 * δ x + 2 * p x / (1 - p x) ^ 2 := by positivity
      linarith [hκ x]⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hle
    rw [ENNReal.ofReal_eq_zero.mpr hle]
    exact zero_le

end mixed

/-! ## A toy instance

Inputs and answers in `ZMod 4`, one cell, every input routed to it, and the single forbidden
answer `0`, so a forbidden fraction `p = 1/4` and a commutator cost `2 p / (1 - p) ^ 2 = 8/9`;
the hidden register is `Bool`, overriding every input exactly when it is `true`. -/

section toy

/-- The toy routing: every input of `ZMod 4` reads the single cell. -/
private def toyRoute : ZMod 4 → Unit ⊕ ZMod 4 := fun _ ↦ .inl ()

/-- The toy allowed set: every answer except `0`. -/
private def toyAllowed : Unit → Finset (ZMod 4) := fun _ ↦ Finset.univ.erase 0

example : (refQuery toyRoute toyAllowed)ᴴ * refQuery toyRoute toyAllowed = 1 :=
  refQuery_unitary _ _

/-- The toy cell has exactly one forbidden answer. -/
private theorem toyAllowed_compl_card (c : Unit) : (toyAllowed c)ᶜ.card = 1 := by
  cases c
  decide

example (v : EuclideanSpace ℂ ((ZMod 4 × ZMod 4) × (Unit → ZMod 4)))
    (hv : v ∈ LinearMap.range (toEuclideanLin
      ((1 : Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ) ⊗ₖ
        (embed toyAllowed * allowedProj toyAllowed)))) :
    ‖(routedQuery toyRoute - refQuery toyRoute toyAllowed) •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x * (8 / 9) := by
  refine (query_commutator_sq_le toyRoute toyAllowed (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ c _ ↦ ?_) v hv).trans_eq ?_
  · rw [toyAllowed_compl_card, ZMod.card]
    norm_num
  · norm_num

example (v : EuclideanSpace ℂ ((ZMod 4 × ZMod 4) × (Unit → ZMod 4)))
    (hv : v ∈ LinearMap.range (toEuclideanLin
      ((1 : Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℂ) ⊗ₖ
        (embed toyAllowed * allowedProj toyAllowed)))) :
    ‖(overrideQuery toyRoute (fun (g : Bool) _ ↦ g) (fun _ _ ↦ 0) -
          refQuery toyRoute toyAllowed ⊗ₖ (1 : Matrix Bool Bool ℂ)) •ᵥ
        (v ⊗ᵥ uniformState Bool)‖ ^ 2 ≤
      ∑ x, inputMass v x * (26 / 9) := by
  refine (override_sq_le toyRoute toyAllowed _ _ (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ c _ ↦ ?_) (fun _ ↦ ?_) v hv).trans_eq ?_
  · rw [toyAllowed_compl_card, ZMod.card]
    norm_num
  · rw [show (Finset.univ.filter fun g : Bool ↦ g = true).card = 1 by decide]
    norm_num
  · norm_num

end toy

end AllowedTable

end Quantum
