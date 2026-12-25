/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Commutation
public import VCVio.Quantum.VC.Merkle.Offline
public import VCVio.Quantum.Oracle.Compressed.CollisionRuntime
public import VCVio.Quantum.VC.Proof.Online

/-!
# Collision weight in the shared extraction experiment

Control the collision projector after a coherent adversary with an extraction port.
The shared version of the collision calculation charges the ordinary query budget.
-/

public section

open Quantum Matrix Quantum.EmulatedOracle
open scoped Kronecker ComplexOrder ENNReal

namespace SharedMerkle.Localized

universe v w

section algebra

private theorem diagonalIdle_bounds {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S] (U : Matrix (A × S) (A × S) ℂ)
    (hunit : Uᴴ * U = 1) (f g : S → ℝ) (q : S → ℂ)
    (hfg : ∀ s, g s ≤ f s)
    (hp : (1 ⊗ₖ diagonal (fun s ↦ (g s : ℂ))) * U =
      U * (1 ⊗ₖ diagonal (fun s ↦ (g s : ℂ))))
    (hq : (1 ⊗ₖ diagonal q) * U = U * (1 ⊗ₖ diagonal q)) :
    (chargedDrop U (1 ⊗ₖ diagonal (fun s ↦ (f s : ℂ)))
      (1 ⊗ₖ diagonal (fun s ↦ (g s : ℂ))) 0).PosSemidef ∧
      (1 ⊗ₖ diagonal q) * U - U * (1 ⊗ₖ diagonal q) = 0 := by
  refine ⟨?_, sub_eq_zero.mpr hq⟩
  rw [chargedDrop, zero_smul, add_zero, conjTranspose_mul_mul_eq_of_commute hunit hp]
  simp only [← diagonal_one, diagonal_kronecker_diagonal, diagonal_sub, one_mul]
  apply PosSemidef.diagonal
  intro a
  simpa only [Pi.zero_apply, ← Complex.ofReal_sub, Complex.zero_le_real] using
    sub_nonneg.mpr (hfg a.2)

private theorem diagonal_basis_zero {S : Type*} [Fintype S] [DecidableEq S]
    (s : S) (f : S → ℂ) (hf : f s = 0) :
    diagonal f * (SubState.basis s).matrix = 0 := by
  rw [SubState.matrix_basis]
  ext a b
  rw [diagonal_mul, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, hf, zero_mul]
    rfl
  · simp

private theorem initial_zero_of_gram {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (K Q P : Matrix S S ℂ) (hgram : Kᴴ * K = P)
    (s : S) (hq : Q * (SubState.basis s).matrix = 0)
    (hp : P * (SubState.basis s).matrix = 0) (ρ : Matrix A A ℂ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) (ρ ⊗ₖ (SubState.basis s).matrix) = 0 ∧
      QuantumRuntime.potential K (ρ ⊗ₖ (SubState.basis s).matrix) = 0 := by
  constructor
  · rw [MatrixMap.conj_apply, ← mul_kronecker_mul, hq, kronecker_zero, Matrix.zero_mul]
  · rw [QuantumRuntime.potential_eq, hgram, ← mul_kronecker_mul, hp,
      kronecker_zero, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end algebra

section single

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- The event that the shared table contains two distinct keys with equal answers. -/
noncomputable def sharedCollisionProjector : Matrix (Database X Y) (Database X Y) ℂ :=
  labelProjector Database.collisionLabel true

private noncomputable def singleFactor (t n : ℕ) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D ↦ (Real.sqrt (collisionPotential t n (0 + D.size)) : ℂ)

omit [DecidableEq Y] in
private theorem clean_of_size_le_one {D : Database X Y} (h : D.size ≤ 1) :
    D.CollisionFree := by
  intro x x' y hx hx'
  rw [Database.size] at h
  exact Finset.card_le_one.mp h x (by simp [hx]) x' (by simp [hx'])

variable [DecidableEq X] [Fintype Y]

private theorem singleFactor_gram (t n : ℕ) :
    (singleFactor (X := X) (Y := Y) t n)ᴴ * singleFactor t n =
      populationMatrix t n 0 := by
  rw [singleFactor, diagonal_conjTranspose, diagonal_mul_diagonal, populationMatrix]
  congr 1
  funext D
  change star (Real.sqrt (collisionPotential t n (0 + D.size)) : ℂ) *
    (Real.sqrt (collisionPotential t n (0 + D.size)) : ℂ) =
      (collisionPotential t n (0 + D.size) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (collisionPotential_nonneg _ _ _)]

private theorem collision_conj_zero {A : QReg} {t : ℕ} (ht : t ≤ 1)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (hρ : QuerySupportedOn (fun m : A × Database X Y ↦ m.2.size) (Set.Iic t) ρ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ sharedCollisionProjector) ρ = 0 := by
  have hm : ((1 : Matrix A A ℂ) ⊗ₖ sharedCollisionProjector) * ρ = 0 := by
    rw [sharedCollisionProjector, labelProjector, ← diagonal_one, diagonal_kronecker_diagonal]
    ext a b
    rw [diagonal_mul]
    by_cases h : ρ a b = 0
    · simp [h]
    · have ha : a.2.size ≤ t := (hρ a b h).1
      have hl := (Database.collisionLabel_eq_false a.2).mpr (clean_of_size_le_one (ha.trans ht))
      simp [hl]
  rw [MatrixMap.conj_apply, hm, Matrix.zero_mul]

end single

section extractionAlgebra

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] {Dm : Fin k → Type} [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Cm] [DecidableEq Cm]
  [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (ME : SharedMultiExtractor k Cm Dm (Database X Y)) (code : TpDCode k Dm Z)

/-- Extraction preserves every event determined by the compressed database. -/
private theorem sharedExtractUnitary_commute_diagonal (f : (Database X Y) → ℂ) :
    ((1 : Matrix (SharedTpIC k Cm × Z) (SharedTpIC k Cm × Z) ℂ) ⊗ₖ diagonal f) *
        sharedExtractUnitary ME code =
      sharedExtractUnitary ME code * ((1 : Matrix (SharedTpIC k Cm × Z) (SharedTpIC k Cm × Z) ℂ) ⊗ₖ
        diagonal f) := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases h : sharedExtractUnitary ME code a b = 0
  · simp [h]
  · have hD : a.2 = b.2 := by
      rw [sharedExtractUnitary_apply] at h
      split_ifs at h with he
      · exact he.2.2
      · exact False.elim (h rfl)
    simp only [one_mul, hD]
    ring

variable [AddCommGroup Y]

/-- The ordinary port uses the single-table collision inequalities at zero offset.
The extraction port preserves the table and has zero charge. -/
private theorem withExtract_collision_port_bounds {t n : ℕ} (hn : n < t) (p : Unit ⊕ Unit) :
    let U : Matrix ((sharedExtIn X Y k Cm Z p) × (Database X Y))
      ((sharedExtIn X Y k Cm Z p) × (Database X Y)) ℂ :=
        ((sharedCompressedVCOracle X Y).withExtract ME code).U p
    let P := fun j ↦ (1 : Matrix (sharedExtIn X Y k Cm Z p) (sharedExtIn X Y k Cm Z p) ℂ) ⊗ₖ
      populationMatrix (X := X) (Y := Y) t j 0
    let Q := (1 : Matrix (sharedExtIn X Y k Cm Z p) (sharedExtIn X Y k Cm Z p) ℂ) ⊗ₖ
      sharedCollisionProjector (X := X) (Y := Y)
    let Δ := chargedDrop U (P n) (P (n + 1))
      (if p.isLeft then (t : ℝ) / 2 else 0)
    Δ.PosSemidef ∧ (collisionRate t n (Fintype.card Y) • Δ -
      (Q * U - U * Q)ᴴ * (Q * U - U * Q)).PosSemidef := by
  classical
  rcases p with i | u
  · cases i
    exact ⟨posSemidef_compressedPopulationDrop (X := X) (Y := Y) hn 0,
      posSemidef_compressedPopulationLeak hn 0 (Database.collisionLabel : Database X Y → Bool)
        (fun _ _ h ↦ by simpa only [Bool.false_or, Nat.zero_add] using
          Database.card_collisionFlipSet_le h false)⟩
  · cases u
    let U := sharedExtractUnitary ME code
    let P := fun j ↦ (1 : Matrix (SharedTpIC k Cm × Z) (SharedTpIC k Cm × Z) ℂ) ⊗ₖ
      populationMatrix (X := X) (Y := Y) t j 0
    let Q := (1 : Matrix (SharedTpIC k Cm × Z) (SharedTpIC k Cm × Z) ℂ) ⊗ₖ
      sharedCollisionProjector (X := X) (Y := Y)
    have hc (f : (Database X Y) → ℂ) :=
      sharedExtractUnitary_commute_diagonal ME code f
    have hi := diagonalIdle_bounds U
      (mem_unitaryGroup_iff'.mp (sharedExtractUnitary_mem_unitaryGroup ME code))
      (fun D : Database X Y ↦ collisionPotential t n (0 + D.size))
      (fun D ↦ collisionPotential t (n + 1) (0 + D.size))
      (fun d ↦ if Database.collisionLabel d = true then 1 else 0)
      (fun D ↦ collisionPotential_idle hn (0 + D.size)) (hc _) (hc _)
    dsimp only
    change (chargedDrop U (P n) (P (n + 1)) 0).PosSemidef ∧
      (collisionRate t n (Fintype.card Y) • chargedDrop U (P n) (P (n + 1)) 0 -
        (Q * U - U * Q)ᴴ * (Q * U - U * Q)).PosSemidef
    rw [show Q * U - U * Q = 0 from hi.2, conjTranspose_zero, Matrix.zero_mul, sub_zero]
    exact ⟨hi.1, hi.1.smul (collisionRate_nonneg t n (by positivity))⟩

/-- Empty databases have zero collision weight and zero ivRoots charged population. -/
private theorem compressedWithExtract_initial_zero (t : ℕ) {A : QReg} (ρ : SubState A) :
    let E := (sharedCompressedVCOracle X Y).withExtract ME code
    let Q := sharedCollisionProjector (X := X) (Y := Y)
    let K := singleFactor (X := X) (Y := Y) t 0
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) (ρ.matrix ⊗ₖ E.init.matrix) = 0 ∧
      QuantumRuntime.potential K (ρ.matrix ⊗ₖ E.init.matrix) = 0 := by
  classical
  let D : Database X Y := Database.empty
  have hz := diagonal_basis_zero D
  have hq := hz (fun D ↦ if Database.collisionLabel D = true then 1 else 0)
    (by simp [D])
  have hp := hz (fun D ↦ (collisionPotential t 0 (0 + D.size) : ℂ))
    (by simp [D, collisionPotential_zero])
  dsimp only
  change MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ sharedCollisionProjector)
      (ρ.matrix ⊗ₖ (SubState.basis D).matrix) = 0 ∧
    QuantumRuntime.potential (singleFactor t 0)
      (ρ.matrix ⊗ₖ (SubState.basis D).matrix) = 0
  exact initial_zero_of_gram _ _ _ (singleFactor_gram t 0) D hq hp ρ.matrix

/-- The collision event on ordinary/extraction prefixes has weight at most
`(7t+5)t min(w, t)/(4|Y|)`. All calls count towards `t`, including extraction, while `w`
is the actual ordinary mass. Arbitrary coherent programs and substates are allowed. -/
theorem collisionEvent_sharedWithExtract_le {L : LocalSig} (I : L.Interp)
    {W : QReg → Type*} {A : QReg}
    (x : QuantumComp L (cohSpec (sharedExtIn X Y k Cm Z)) W A)
    {t : ℕ} (hx : x.IsQueryBound (fun _ ↦ t)) (ρ : SubState A) :
    let E := (sharedCompressedVCOracle X Y).withExtract ME code
    let σ := ρ.matrix ⊗ₖ E.init.matrix
    let w := E.totalMass I x σ (.inl ())
    E.coherent.toRuntime.eventWeight I
        (sharedCollisionProjector (X := X) (Y := Y)) x σ ≤
      ENNReal.ofReal ((7 * t + 5) * t / (4 * (Fintype.card Y : ℝ))) * min w t := by
  classical
  let E := (sharedCompressedVCOracle X Y).withExtract ME code
  let Q := sharedCollisionProjector (X := X) (Y := Y)
  let K := singleFactor (X := X) (Y := Y) t
  have hQ := isStarProjection_labelProjector (α := ℂ)
    (fun D : Database X Y ↦ Database.collisionLabel D) true
  have hi := compressedWithExtract_initial_zero ME code t ρ
  refine (E.eventWeight_le_collision_of_port_bounds I Sum.isLeft Q
    hQ.isSelfAdjoint hQ.isIdempotentElem K (Fintype.card Y) (by positivity) ?_ x hx
    (ρ.prod E.init).posSemidef (ρ.prod E.init).trace_re_le_one hi.1 hi.2).trans_eq ?_
  · intro n hn p
    have h := withExtract_collision_port_bounds ME code hn p
    dsimp only at h
    rw [← singleFactor_gram, ← singleFactor_gram] at h
    exact h
  · simp [selectedTotalMass, Fintype.sum_sum_type]
    rfl

/-- At most one call from the empty table leaves no collision weight.
This also handles a coherent superposition of extraction and ordinary calls. -/
theorem collisionEvent_sharedWithExtract_zero {L : LocalSig} (I : L.Interp)
    {W : QReg → Type*} {A : QReg}
    (x : QuantumComp L (cohSpec (sharedExtIn X Y k Cm Z)) W A)
    {t : ℕ} (hx : x.IsQueryBound (fun _ ↦ t)) (ht : t ≤ 1) (ρ : SubState A) :
    let E := (sharedCompressedVCOracle X Y).withExtract ME code
    E.coherent.toRuntime.eventWeight I
      (sharedCollisionProjector (X := X) (Y := Y)) x (ρ.matrix ⊗ₖ E.init.matrix) = 0 := by
  let E := (sharedCompressedVCOracle X Y).withExtract ME code
  have h0 : QuerySupportedOn (fun m : A × (Database X Y) ↦ m.2.size) (Set.Iic 0)
      (ρ.matrix ⊗ₖ E.init.matrix) := by
    intro m m' hm
    change (ρ.matrix ⊗ₖ
      (SubState.basis (Database.empty : Database X Y)).matrix)
      m m' ≠ 0 at hm
    rw [SubState.matrix_basis, kroneckerMap_apply] at hm
    have h := right_ne_zero_of_mul hm
    rw [Matrix.single_apply] at h
    split_ifs at h with he
    · constructor
      · change m.2.size ≤ 0
        rw [← he.1]
        simp
      · change m'.2.size ≤ 0
        rw [← he.2]
        simp
    · exact absurd rfl h
  dsimp only [QuantumRuntime.eventWeight]
  apply tsum_eq_zero_iff.mpr
  intro p
  have hs := E.querySupportedOn_run_of_grade (fun d ↦ d.size)
    (fun j a b s r h ↦ SharedBound.port_size ME code j b a r s h)
    I x hx _ h0 p
  rw [Nat.zero_add] at hs
  have hz := collision_conj_zero (A := p.1) (X := X) (Y := Y) ht hs
  erw [hz, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end extractionAlgebra

private theorem sharper_at_two {t : ℕ} (ht : 1 < t) (w : ℝ≥0∞) :
    (7 * (t : ℝ≥0∞) + 5) * t * min w t / 4 ≤
      24 * (t : ℝ≥0∞) * min w t * (t - 1 : ℕ) := by
  have h : 7 * (t : ℝ≥0∞) + 5 ≤ 24 * ((t - 1 : ℕ) : ℝ≥0∞) * 4 := by
    exact_mod_cast (show 7 * t + 5 ≤ 24 * (t - 1) * 4 by omega)
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  calc
    _ ≤ 24 * ((t - 1 : ℕ) : ℝ≥0∞) * 4 * t * min w t := by gcongr
    _ = _ := by ring

section Bound

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm]
  [Fintype Z] [DecidableEq Z] [AddGroup Z] {Dm : Fin k → Type}
  (ME : SharedMultiExtractor k Cm Dm (Database X Y)) (code : TpDCode k Dm Z)

open scoped Classical in
/-- A bound on the bad-table weight of the actual shared coherent prefix.
The ordinary interface is charged its mass, while the call bound counts both interfaces. -/
theorem shared_collision_le (t : ℕ) (w : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (cohSpec (sharedExtIn X Y k Cm Z)) W A)
    (ρ : SubState A) (hx : x.IsQueryBound (fun _ ↦ t))
    (hw : ((sharedCompressedVCOracle X Y).withExtract ME code).totalMass .instruments x
      (ρ.matrix ⊗ₖ (sharedCompressedVCOracle X Y).init.matrix) (.inl ()) ≤ w) :
    ((sharedCompressedVCOracle X Y).withExtract ME code).coherent.toRuntime.eventWeight
      .instruments (diagonal fun D : Database X Y ↦ if D.CollisionFree then (0 : ℂ) else 1)
      x (ρ.matrix ⊗ₖ (sharedCompressedVCOracle X Y).init.matrix) ≤
      SaltedMerkle.merkleOfflineBadError (Fintype.card Y) t w := by
  let E := (sharedCompressedVCOracle X Y).withExtract ME code
  have hQ : (diagonal fun D : Database X Y ↦ if D.CollisionFree then (0 : ℂ) else 1) =
      sharedCollisionProjector := by
    rw [sharedCollisionProjector, labelProjector]
    congr 1
    funext D
    by_cases h : D.CollisionFree <;> simp [Database.collisionLabel, h]
  erw [hQ]
  have hproj := isStarProjection_labelProjector (α := ℂ)
    (fun D : Database X Y ↦ Database.collisionLabel D) true
  have hcap := (QuantumRuntime.eventWeight_le_trace .instruments E.coherent.toRuntime
    hproj.isSelfAdjoint hproj.isIdempotentElem x (ρ.prod E.init).posSemidef).trans
      (ENNReal.ofReal_le_one.mpr (ρ.prod E.init).trace_re_le_one)
  refine le_min hcap ?_
  by_cases ht : t ≤ 1
  · exact (collisionEvent_sharedWithExtract_zero ME code .instruments x hx ht ρ).le.trans
      bot_le
  have hmin := sharper_at_two (lt_of_not_ge ht) w
  have hbranch :
      (7 * (t : ℝ≥0∞) + 5) * t * min w t / (4 * Fintype.card Y) ≤
        24 * (t : ℝ≥0∞) * min w t * (t - 1 : ℕ) / Fintype.card Y := by
    simp only [div_eq_mul_inv] at hmin ⊢
    rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
    gcongr
  rw [min_eq_right hbranch]
  have hc := collisionEvent_sharedWithExtract_le ME code .instruments x hx ρ
  refine hc.trans ?_
  have hn : (0 : ℝ) < Fintype.card Y := by positivity
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  norm_num only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_mul (by positivity)]
  norm_num only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hw' : E.totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inl ()) ≤ w := hw
  exact (mul_le_mul_right (min_le_min hw' (le_rfl : (t : ℝ≥0∞) ≤ t)) _).trans_eq
    (by simp only [div_eq_mul_inv]; ring)

end Bound
end SharedMerkle.Localized
