/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.PhaseBatch
public import VCVio.Quantum.Oracle.Compressed.Parallel
import all VCVio.Quantum.Foundations.TraceComparison

/-!
# Response Fourier transform for compressed oracle batches

All slots share a single database. In the response Fourier basis each
tuple of query controls selects a product of single-cell phase operators.
-/

public section
open Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.PhaseBatch
noncomputable section

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

local notation "D" => Database X Y
local notation "C" => X × AddChar Y ℂ
local notation "B" => X × Y

/-- Change the response basis simultaneously at every slot. -/
@[expose] def responses (I X Y : Type) [Fintype I] [DecidableEq X] [Fintype Y] [AddCommGroup Y] :
    Matrix (I → X × AddChar Y ℂ) (I → X × Y) ℂ :=
  Matrix.of fun p q => ∏ i, ((1 : Matrix X X ℂ) ⊗ₖ fourierMatrix Y) (p i) (q i)

theorem responses_isometry : (responses I X Y)ᴴ * responses I X Y = 1 := by
  let H := (1 : Matrix X X ℂ) ⊗ₖ fourierMatrix Y
  have h : Hᴴ * H = 1 := by
    rw [show H = _ from rfl, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, conjTranspose_fourierMatrix_mul, Matrix.one_mul, one_kronecker_one]
  ext p q
  simp only [responses, Matrix.mul_apply, conjTranspose_apply, of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [sum_prod_apply (fun i c => star (H c (p i)) * H c (q i))]
  change (∏ i, (Hᴴ * H) (p i) (q i)) = _
  rw [h]
  exact congrArg (fun M => M p q) (piKron_one (ι := I) (Z := X × Y))

/-- Transform all responses, leaving the database untouched. -/
@[expose]
def transform (I X Y : Type) [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] :=
  responses I X Y ⊗ₖ (1 : Matrix (Database X Y) (Database X Y) ℂ)

theorem transform_isometry : (transform I X Y)ᴴ * transform I X Y = 1 := by
  rw [transform, conjTranspose_kronecker, ← mul_kronecker_mul, responses_isometry,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one]

/-- A slot together with the database, followed by all other slots. -/
abbrev layout (i : I) (A M : Type) [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] : ((I → A) × M) ≃ (A × M) × ({j // j ≠ i} → A) :=
  (Subsystem.piWithMemory i (QReg.of A) (QReg.of M)).equiv

private theorem factor (i : I) :
    transform I X Y =
      ((queryFourier X Y) ⊗ₖ responses {j // j ≠ i} X Y).submatrix
        (layout i C D) (layout i B D) := by
  ext ⟨p,d⟩ ⟨q,e⟩
  let f := fun j => ((1 : Matrix X X ℂ) ⊗ₖ fourierMatrix Y) (p j) (q j)
  change (∏ j, f j) * (1 : Matrix D D ℂ) d e =
    f i * (1 : Matrix D D ℂ) d e * ∏ j : {j // j ≠ i}, f j
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_subtype (p := (· ≠ i)) _ (by simp) f]
  ring

/-- One additive oracle slot with all other registers retained. -/
@[expose] def slot (i : I) (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] :=
  ((compressedOracle X Y) ⊗ₖ
    (1 : Matrix ({j // j ≠ i} → X × Y) ({j // j ≠ i} → X × Y) ℂ)).submatrix
      (layout i (X × Y) (Database X Y)) (layout i (X × Y) (Database X Y))

private def phase (i : I) (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] :=
  ((phaseOracle X Y) ⊗ₖ (1 : Matrix ({j // j ≠ i} → X × AddChar Y ℂ)
    ({j // j ≠ i} → X × AddChar Y ℂ) ℂ)).submatrix
      (layout i (X × AddChar Y ℂ) (Database X Y)) (layout i (X × AddChar Y ℂ) (Database X Y))

private theorem intertwine (i : I) :
    transform I X Y * slot i X Y = phase i X Y * transform I X Y := by
  rw [factor i, slot, phase, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    phaseOracle, Matrix.mul_assoc _ _ (queryFourier X Y), conjTranspose_queryFourier_mul,
    Matrix.mul_one]

private theorem phase_apply (i : I) (p q : I → C) (d e : D) :
    phase i X Y (p,d) (q,e) = if p = q then phaseSlot (p i) d e else 0 := by
  change phaseOracle X Y (p i,d) (q i,e) *
    (1 : Matrix ({j // j ≠ i} → C) ({j // j ≠ i} → C) ℂ)
      (fun j => p j) (fun j => q j) = _
  by_cases he : p = q
  · subst q; simp [phaseSlot_apply]
  rw [ite_eq_right he]
  by_cases hi : p i = q i
  · have h : (fun j : {j // j ≠ i} => p j) ≠ fun j : {j // j ≠ i} => q j := by
      intro a
      apply he
      funext j
      by_cases hj : j = i
      · rwa [hj]
      exact congrFun a ⟨j,hj⟩
    rw [one_apply_ne h, mul_zero]
  · rw [show p i = ((p i).1, (p i).2) from rfl,
      show q i = ((q i).1, (q i).2) from rfl, phaseOracle_apply]
    simp [hi]

private theorem phase_fibre (i : I) (p : I → C) (ψ : (I → C) × D → ℂ) :
    (fun d => (phase i X Y *ᵥ ψ) (p,d)) = phaseSlot (p i) *ᵥ fun d => ψ (p,d) := by
  ext d
  simp [mulVec, dotProduct, Fintype.sum_prod_type, phase_apply]

/-- Matrix of the ordered sequence of additive queries. -/
@[expose] def sequence (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] : List I → Matrix ((I → X × Y) × Database X Y)
      ((I → X × Y) × Database X Y) ℂ
  | [] => 1
  | i :: l => sequence X Y l * slot i X Y

/-- One grouped phase action on each response Fourier block. -/
theorem sequence_fibre (l : List I) (p : I → C) (v : (I → B) × D → ℂ) :
    (fun d => (transform I X Y *ᵥ (sequence X Y l *ᵥ v)) (p,d)) =
      action (batchCharacter (l.reverse.map p)) *ᵥ fun d => (transform I X Y *ᵥ v) (p,d) := by
  unfold action
  rw [← prod_phaseSlot]
  induction l generalizing v with
  | nil => simp [sequence]
  | cons i l ih =>
    rw [sequence, ← mulVec_mulVec, ih, List.reverse_cons, List.map_append,
      List.map_append, List.map_singleton, List.map_singleton, List.prod_append,
      List.prod_singleton, ← mulVec_mulVec, mulVec_mulVec v,
      intertwine, ← mulVec_mulVec, phase_fibre]

private theorem conj_reindex {A M : Type} [Fintype A] [Fintype M] (e : A ≃ M)
    (U : Matrix M M ℂ) (ρ : Matrix A A ℂ) :
    (MatrixMap.conj U (ρ.submatrix e.symm e.symm)).submatrix e e =
      MatrixMap.conj (U.submatrix e e) ρ := by
  have eq : ρ = (ρ.submatrix e.symm e.symm).submatrix e e := by ext; simp
  conv => rhs; rw [eq]
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]

private theorem slot_branch (i : I) (ρ : Matrix ((I → B) × D) ((I → B) × D) ℂ) :
    (((compressedRuntime X Y).step ()).lift
      (Subsystem.piWithMemory i (QReg.of B) (QReg.of D))).branch () ρ =
      MatrixMap.conj (slot i X Y) ρ := by
  rw [SubInstrument.lift_branch_apply, compressedRuntime_step, branch_compressedQuery_apply,
    MatrixMap.amplify_conj]
  exact conj_reindex (layout i B D) _ ρ

/-- The additive sequence is the Kraus matrix of the actual runtime batch. -/
theorem branch_batch (k : ℕ)
    (ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ) :
    ((compressedRuntime X Y).batch.step ((),k)).branch () ρ =
      MatrixMap.conj (sequence X Y (List.finRange k)) ρ := by
  let slotOp := fun i : Fin k => ((compressedRuntime X Y).step ()).lift
    (Subsystem.piWithMemory i (QReg.of B) (QReg.of D))
  suffices ∀ (l : List (Fin k)) (σ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ),
      (SubInstrument.sequenceUnit slotOp l).branch () σ =
        MatrixMap.conj (sequence X Y l) σ from this _ ρ
  intro l
  induction l with
  | nil => intro σ; simp [sequence, SubInstrument.pure]
  | cons i l ih =>
    intro σ
    rw [SubInstrument.sequenceUnit_cons, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      LinearMap.comp_apply, ih, sequence, MatrixMap.conj_mul, LinearMap.comp_apply]
    exact congrArg _ (slot_branch i σ)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- The number of active addresses of the grouped character is at most the number of slots. -/
theorem active_card_le (s : Finset X) (slots : List (X × AddChar Y ℂ)) :
    (active s (batchCharacter slots)).card ≤ slots.length := by
  classical
  have sub : active s (batchCharacter slots) ⊆ (slots.map Prod.fst).toFinset := by
    intro x hx
    by_contra h
    apply (Finset.mem_filter.mp hx).2
    unfold batchCharacter
    have zero : (slots.map fun a => if a.1 = x then a.2 else 0) =
        slots.map fun _ => (0 : AddChar Y ℂ) := by
      apply List.map_congr_left
      intro a ha
      exact ite_eq_right fun e => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,e⟩))
    simp [zero]
  exact (Finset.card_le_card sub).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map ..))

/-- A diagonal database statistic is unchanged by transforming the responses. -/
theorem transform_weight (w : D → ℝ) (v : (I → B) × D → ℂ) :
    ∑ j, w j.2 * ‖(transform I X Y *ᵥ v) j‖ ^ 2 = ∑ j, w j.2 * ‖v j‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h (p : I → C) : (transform I X Y *ᵥ v) (p,d) =
      (responses I X Y *ᵥ fun q => v (q,d)) p := by
    simp only [transform, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
    change (∑ q, ∑ e, responses I X Y p q * (1 : Matrix D D ℂ) d e * v (q,e)) = _
    simp [Matrix.one_apply]
  simp_rw [h]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    responses_isometry]

/-- Number of distinct eligible addresses with a nonzero net character in the Fourier block. -/
@[expose] def activeCount {k : ℕ} (s : Finset X) (p : Fin k → C) : ℕ :=
  (active s (batchCharacter ((List.finRange k).reverse.map p))).card

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem activeCount_le {k : ℕ} (s : Finset X) (p : Fin k → C) : activeCount s p ≤ k :=
  (active_card_le s _).trans_eq (by simp)

/-- Weight the response Fourier blocks by the square root of their active count. -/
@[expose] def activeFactor (s : Finset X) (k : ℕ) :
    Matrix ((Fin k → C) × D) ((Fin k → B) × D) ℂ :=
  diagonal (fun j => (√(activeCount s j.1) : ℂ)) * transform (Fin k) X Y

theorem activeFactor_norm {k : ℕ} (s : Finset X) (v : (Fin k → B) × D → ℂ) :
    ∑ j, ‖(activeFactor s k *ᵥ v) j‖ ^ 2 =
      ∑ p, (activeCount s p : ℝ) * ∑ db, ‖(transform (Fin k) X Y *ᵥ v) (p, db)‖ ^ 2 := by
  rw [Fintype.sum_prod_type, activeFactor, ← mulVec_mulVec]
  simp only [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum]

/-- Trace-weighted active count, without measuring the response registers. -/
@[expose] def activeWeight {k : ℕ} (s : Finset X)
    (ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ) : ℝ :=
  (MatrixMap.conj (activeFactor s k) ρ).trace.re

/-- Forgetting cancellations and repeated addresses costs at most one charge per lane. -/
theorem activeWeight_le {k : ℕ} (s : Finset X)
    {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (pos : ρ.PosSemidef) :
    activeWeight s ρ ≤ k * ρ.trace.re := by
  obtain ⟨ket, eq⟩ := MatrixMap.exists_eq_sum_vecMulVec pos
  unfold activeWeight
  conv_rhs => rw [show ρ = MatrixMap.conj 1 ρ by rw [MatrixMap.conj_one]; rfl]
  rw [eq, map_sum, map_sum, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [MatrixMap.conj_apply, Matrix.trace_mul_vecMulVec_mul_conjTranspose_re, one_mulVec]
  rw [activeFactor_norm, ← sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    transform_isometry (ket i), Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (activeCount_le s p)) (by positivity)

end
end Quantum.PhaseBatch
