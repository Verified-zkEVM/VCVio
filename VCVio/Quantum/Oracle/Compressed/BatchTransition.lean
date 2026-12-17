/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchFourier
public import VCVio.Quantum.Oracle.Compressed.TargetDatabase
public import VCVio.Quantum.Comp.Potential
import all VCVio.Quantum.Foundations.TraceComparison
import all VCVio.Quantum.Oracle.Compressed.TargetDatabase

/-!
# Leakage from product good projectors in a parallel query

Group Fourier characters before bounding the transition. Distinct cells
can be projected between factors without changing the final good amplitude.
The resulting losses add in squared norm.
-/

public section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace Quantum.PhaseBatch
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] (T : X → Option (Finset Y))

local notation "D" => Database X Y
local notation "G" => goodProjector T

/-- Cells with a designated target set. -/
@[expose] def targeted : Finset X := Finset.univ.filter fun x => (T x).isSome

/-- Serial one-cell transition coefficient at target density ε. -/
@[expose] def transitionRate (ε : ℝ) := (√2 + 2 * √ε) ^ 2 * ε / (1 - ε)

omit [AddCommGroup Y] in
private theorem split_mass (ψ : D → ℂ) :
    mass ((1 - G) *ᵥ ψ) + mass (G *ᵥ ψ) = mass ψ := by
  have P := isStarProjection_goodProjector T
  let ρ := vecMulVec ψ (star ψ)
  have eq (K : Matrix D D ℂ) (h : IsStarProjection K) :
      mass (K *ᵥ ψ) = (K * ρ).trace.re := by
    rw [← MatrixMap.trace_conj_eq_trace_mul h, MatrixMap.conj_apply]
    exact (Matrix.trace_mul_vecMulVec_mul_conjTranspose_re K ψ).symm
  rw [eq _ P.one_sub, eq _ P, ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]
  simpa only [Matrix.one_mul, one_mulVec] using
    (eq 1 (IsStarProjection.one _)).symm

private theorem insert_projection (χ : X → AddChar Y ℂ) (x : X) :
    G * action χ * G =
      G * action (Pi.single x (χ x)) * G * action (Function.update χ x 0) * G := by
  simp only [goodProjector, action, piKron_mul]
  congr 1
  funext j
  have h := (isStarProjection_goodCell (T j)).isIdempotentElem.eq
  by_cases hj : j = x
  · subst j
    simp only [Pi.single_eq_same, Function.update_self, phaseCell_zero, Matrix.mul_one,
      Matrix.mul_assoc, h]
  · simp only [Pi.single_eq_of_ne hj, Function.update_of_ne hj, phaseCell_zero, Matrix.mul_one, h]

private theorem single_le {ε : ℝ} (he : 0 ≤ ε) (hε : ε < 1)
    (density : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    (x : X) (χ : AddChar Y ℂ) (ψ : D → ℂ) :
    mass ((1 - G) *ᵥ (action (Pi.single x χ) *ᵥ (G *ᵥ ψ))) ≤
      transitionRate ε * mass ψ := by
  let M := fun j => goodCell (T j)
  have cut : action (Pi.single x χ) = piKron (Pi.mulSingle x (phaseCell Y χ)) := by
    unfold action
    congr 1
    funext j
    by_cases e : j = x
    · subst j; simp
    · simp [Pi.single_eq_of_ne e, Pi.mulSingle_eq_of_ne e]
  rw [cut, mulVec_mulVec, mulVec_mulVec, goodProjector,
    one_sub_piKron_mul_piKron_mulSingle_mul_piKron
      (M := M) (fun j => (isStarProjection_goodCell (T j)).isIdempotentElem.eq)]
  refine (sum_norm_mulVec_sq_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_piKron_update_le (fun j => isStarProjection_goodCell (T j)) x _) 2).trans ?_
  cases h : T x with
  | none =>
    simp only [M, h, goodCell_none, sub_self, Matrix.zero_mul, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    unfold transitionRate
    have : 0 < 1 - ε := sub_pos.mpr hε
    positivity
  | some t =>
    have ht := density x t h
    have lt := (div_lt_one (by positivity : (0 : ℝ) < Fintype.card Y)).mp (ht.trans_lt hε)
    simp only [M, h, goodCell_some]
    exact (l2_opNorm_one_sub_cellGoodProjector_mul_phaseCell_mul_le χ t lt).trans
      (transitionBound_mono (by positivity) ht hε)

/-- The squared transition charge counts only targeted cells whose grouped
character is nonzero. Entanglement between database cells is unrestricted. -/
theorem transition_action_le {ε : ℝ} (he : 0 ≤ ε) (hε : ε < 1)
    (density : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    (ψ : D → ℂ) (χ : X → AddChar Y ℂ) :
    mass ((1 - G) *ᵥ (action χ *ᵥ (G *ᵥ ψ))) ≤
      (active (targeted T) χ).card * (transitionRate ε * mass ψ) := by
  have hc : 0 ≤ transitionRate ε := by
    have := sub_pos.mpr hε
    unfold transitionRate
    positivity
  have nn (v : D → ℂ) : 0 ≤ mass v := by unfold mass; positivity
  generalize hn : (active (targeted T) χ).card = n
  induction n generalizing χ with
  | zero =>
    have empty := Finset.card_eq_zero.mp hn
    have eq : G * action χ * G = action χ * G := by
      simp only [goodProjector, action, piKron_mul]
      congr 1
      funext j
      cases hj : T j with
      | none => simp
      | some t =>
        have hz : χ j = 0 := by
          by_contra h
          have mem : j ∈ active (targeted T) χ := by simp [active, targeted, hj, h]
          simp [empty] at mem
        rw [hz, phaseCell_zero, Matrix.mul_one, Matrix.one_mul]
        exact (isStarProjection_goodCell _).isIdempotentElem.eq
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
      eq, sub_self, zero_mulVec]
    simp [mass]
  | succ n ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp
      (show 0 < (active (targeted T) χ).card by omega)
    let η := Function.update χ x 0
    have card : (active (targeted T) η).card = n := by
      have e : active (targeted T) η = (active (targeted T) χ).erase x := by
        ext j
        by_cases h : j = x <;> simp [active, η, h, Function.update_of_ne]
      rw [e, Finset.card_erase_of_mem hx, hn, Nat.add_sub_cancel]
    let v := action η *ᵥ (G *ᵥ ψ)
    let u := action (Pi.single x (χ x)) *ᵥ (G *ᵥ v)
    let w := action χ *ᵥ (G *ᵥ ψ)
    have eq : G *ᵥ w = G *ᵥ u := by
      unfold w u v η
      simp only [mulVec_mulVec, ← Matrix.mul_assoc]
      exact congrArg (fun K : Matrix D D ℂ => K *ᵥ ψ) (insert_projection T χ x)
    have hv : mass v = mass (G *ᵥ ψ) := mass_action _ _
    have hw : mass w = mass (G *ᵥ ψ) := mass_action _ _
    have hu : mass u = mass (G *ᵥ v) := mass_action _ _
    have dec : mass v ≤ mass ψ := by
      rw [hv]
      exact (le_add_of_nonneg_left (nn _)).trans_eq (split_mass T ψ)
    have step : mass ((1 - G) *ᵥ u) ≤ transitionRate ε * mass ψ :=
      (single_le T he hε density x (χ x) v).trans (mul_le_mul_of_nonneg_left dec hc)
    have tail : mass ((1 - G) *ᵥ v) ≤ (n : ℝ) * (transitionRate ε * mass ψ) := ih η card
    have split := split_mass T w
    rw [eq] at split
    change mass ((1 - G) *ᵥ w) ≤ _
    rw [Nat.cast_succ]
    linarith only [split, split_mass T u, split_mass T v, hv, hw, hu, step, tail]

local notation "B" => X × Y
local notation "C" => X × AddChar Y ℂ

private theorem transform_db {k : ℕ} (K : Matrix D D ℂ)
    (v : (Fin k → B) × D → ℂ) (p : Fin k → C) :
    (fun d => (transform (Fin k) X Y *ᵥ
        (((1 : Matrix (Fin k → B) (Fin k → B) ℂ) ⊗ₖ K) *ᵥ v)) (p,d)) =
      K *ᵥ fun d => (transform (Fin k) X Y *ᵥ v) (p,d) := by
  have eq : transform (Fin k) X Y * ((1 : Matrix (Fin k → B) (Fin k → B) ℂ) ⊗ₖ K) =
      ((1 : Matrix (Fin k → C) (Fin k → C) ℂ) ⊗ₖ K) * transform (Fin k) X Y := by
    rw [transform, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  funext d
  rw [mulVec_mulVec, eq, ← mulVec_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

private theorem vector_le {ε : ℝ} (he : 0 ≤ ε) (hε : ε < 1)
    (density : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    (k : ℕ) (v : (Fin k → B) × D → ℂ) :
    let I := (1 : Matrix (Fin k → B) (Fin k → B) ℂ)
    let U := sequence X Y (List.finRange k)
    (∑ j, ‖(((I ⊗ₖ (1 - G)) * U * (I ⊗ₖ G)) *ᵥ v) j‖ ^ 2) ≤
      transitionRate ε * ∑ j, ‖(activeFactor (targeted T) k *ᵥ v) j‖ ^ 2 := by
  intro I U
  rw [← sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self transform_isometry,
    Fintype.sum_prod_type, activeFactor_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let z := fun d => (transform (Fin k) X Y *ᵥ v) (p,d)
  let χ := batchCharacter ((List.finRange k).reverse.map p)
  have eq : (fun d => (transform (Fin k) X Y *ᵥ
      (((I ⊗ₖ (1 - G)) * U * (I ⊗ₖ G)) *ᵥ v)) (p,d)) =
        (1 - G) *ᵥ (action χ *ᵥ (G *ᵥ z)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (transform_db _ _ _).trans (congrArg ((1 - G) *ᵥ ·)
      ((sequence_fibre _ _ _).trans (congrArg (action χ *ᵥ ·) (transform_db _ _ _))))
  simp_rw [fun d => congrFun eq d]
  rw [mul_left_comm]
  exact transition_action_le T he hε density z χ

open QuantumRuntime

/-- Outgoing bad mass of the projected compressed batch on any positive input. -/
theorem transition_active_le {ε : ℝ} (he : 0 ≤ ε) (hε : ε < 1)
    (density : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    {k : ℕ} {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (hp : ρ.PosSemidef) :
    potential (1 - G) (((compressedRuntime X Y).batch.step ((), k)).branch ()
      ((MatrixMap.conj G).amplifyLeft (Fin k → B) ρ)) ≤
        ENNReal.ofReal (transitionRate ε * activeWeight (targeted T) ρ) := by
  erw [potential, branch_batch, MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj,
    ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨ket, eq⟩ := MatrixMap.exists_eq_sum_vecMulVec hp
  unfold activeWeight
  rw [eq, map_sum, map_sum, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [MatrixMap.conj_apply, Matrix.trace_mul_vecMulVec_mul_conjTranspose_re]
  exact vector_le T he hε density k (ket i)

/-- A spectator register and arbitrary input layout preserve the width bound. -/
theorem transition_queryStep_le {ε : ℝ} (he : 0 ≤ ε) (hε : ε < 1)
    (density : ∀ x t, T x = some t → (t.card : ℝ) / Fintype.card Y ≤ ε)
    {k : ℕ} {A : QReg} (E : QReg) (ports : A ≃ (Fin k → B) × E)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    potential (1 - G) (((compressedRuntime X Y).batch.queryStep ((), k) E ports).branch ()
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ G) ρ)) ≤
        ENNReal.ofReal (transitionRate ε) * (k * ENNReal.ofReal ρ.trace.re) := by
  have hc : 0 ≤ transitionRate ε := by
    have := sub_pos.mpr hε
    unfold transitionRate
    positivity
  erw [potential_queryStep (compressedRuntime X Y).batch (1 - G) ((), k) E ports (),
    ← MatrixMap.amplifyLeft_conj, callInput_amplifyLeft]
  have pos := posSemidef_callInput ports hp
  refine (transition_active_le T he hε density pos).trans ?_
  have h := activeWeight_le (targeted T) pos
  rw [trace_callInput] at h
  rw [ENNReal.ofReal_mul hc]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal h).trans_eq ?_) _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end
end Quantum.PhaseBatch
