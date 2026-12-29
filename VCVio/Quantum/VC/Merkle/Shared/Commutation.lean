/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Stability
public import VCVio.Quantum.VC.Compressed

/-!
# Commutation with the shared extraction port

Reindex a single database for ordinary queries and checked reads. Bound each defect on a
size cutoff using the instability of the tuple label. The block and trace arguments adapt
`Quantum.VC.Proof.Commutativity` to the unindexed extraction port.
-/

public section

section

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe v w
namespace Quantum.SharedBound

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (ME : SharedMultiExtractor k Cm Dm (Database X Y))
  (code : TpDCode k Dm Z)

theorem port_size (p : Unit ⊕ Unit)
    (a a' : sharedExtIn X Y k Cm Z p) (d d' : Database X Y)
    (h : ((sharedCompressedVCOracle X Y).withExtract ME code).U p (a', d') (a, d) ≠ 0) :
    d'.size ≤ d.size + 1 := by
  rcases p with j | u
  · exact size_le_of_compressedOracle_apply_ne_zero h
  · obtain ⟨tic', z'⟩ := a'
    obtain ⟨tic, z⟩ := a
    change sharedExtractUnitary ME code ((tic', z'), d') ((tic, z), d) ≠ 0 at h
    rw [sharedExtractUnitary_apply] at h
    split_ifs at h with hc
    · rw [hc.2.2]
      exact Nat.le_succ _
    · exact absurd rfl h

omit [AddCommGroup Y] in
theorem read_eq (x : X) (a : Option Y) :
    sharedReadProjector X Y x a = checkedReadProjector x a := by
  symm
  ext D D'
  rw [checkedReadProjector_apply, sharedReadProjector, Matrix.mul_apply]
  simp only [mul_diagonal]
  symm
  simpa only [compressAll, mul_left_comm, mul_assoc] using
    sum_mul_piKron_mul_piKron (fun _ : X ↦ cellCompress Y)
      (fun _ : X ↦ cellCompress Y) x (fun z ↦ if z = a then 1 else 0) D D'

theorem step_size
    (p : (sharedMixedExtSpec X Y k Cm Z).Port) (r : (sharedMixedExtSpec X Y k Cm Z).Result p)
    (t : ℕ) (σ : Matrix ((sharedMixedExtSpec X Y k Cm Z).In p × (Database X Y))
      ((sharedMixedExtSpec X Y k Cm Z).In p × (Database X Y)) ℂ)
    (hσ : QuerySupportedOn (fun m ↦ m.2.size) (Set.Iic t) σ) :
    QuerySupportedOn (fun m ↦ m.2.size) (Set.Iic (t + 1))
      (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).step p |>.branch r <| σ) := by
  cases p with
  | inl p =>
    let oracle := (sharedCompressedVCOracle X Y).withExtract ME code
    exact oracle.coherent.querySupportedOn_toRuntime_step
      (fun d ↦ d.size)
      (fun j b b' d d' h ↦ EmulatedOracle.coherent_U_grade oracle (fun d ↦ Database.size d)
        (fun p b b' d d' h ↦ port_size ME code p b b' d d' h)
        j b b' d d' h) p r t σ hσ
  | inr c =>
    change QuerySupportedOn _ _ (((sharedCompressedVCOracle X Y).classicalRead.step c).branch r σ)
    erw [ProjectiveClassicalAnswers.step_branch]
    refine hσ.conj ?_
    intro m' m h hm
    have hr : sharedReadProjector X Y c r m'.2 m.2 ≠ 0 := right_ne_zero_of_mul h
    erw [read_eq (X := X) (Y := Y) c r] at hr
    exact (size_le_of_checkedReadProjector_ne_zero c r hr).trans (Nat.add_le_add_right hm 1)

/-- Mixed prefixes count every call toward one population bound. -/
theorem outcome_size {A B : QReg}
    {α : Type w} (x : QuantumComp₂ LocalSig.instruments.{v} (sharedMixedExtSpec X Y k Cm Z) A B α)
    {t : ℕ} (hx : x.IsTotalQueryBound t) (ρ : SubState A) (a : α) :
    QuerySupportedOn (fun m : B × (Database X Y) ↦ m.2.size) (Set.Iic t)
      (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).jointPost₂
        .instruments x ρ a).matrix := by
  let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
  have h0 : QuerySupportedOn (fun m : A × (Database X Y) ↦ m.2.size) (Set.Iic 0)
      (ρ.matrix ⊗ₖ R.init.matrix) := by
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
  have h := QuerySupportedOn.run_of_total_step R (fun d ↦ d.size)
    (step_size ME code) .instruments hx h0 ⟨B, rfl, a⟩
  rw [QuantumRuntime.matrix_jointPost₂, QuantumRuntime.branch_run₂]
  simp only [zero_add] at h
  exact h

end Quantum.SharedBound
end

section

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe v w
namespace Quantum.SharedBound

section Blocks
variable {XY Tc Z Env DB : Type} [Fintype XY] [DecidableEq XY] [Fintype Tc] [DecidableEq Tc]
  [Fintype Z] [DecidableEq Z] [Fintype Env] [DecidableEq Env] [Fintype DB] [DecidableEq DB]

/-- Group the ordinary query with the database and separate the tuple key. -/
def ordinarySplit : (((XY × (Tc × Z)) × Env) × DB) ≃ (((XY × DB) × (Z × Env)) × Tc) where
  toFun := fun ⟨⟨⟨xy, tc, z⟩, env⟩, d⟩ => (((xy, d), z, env), tc)
  invFun := fun ⟨⟨⟨xy, d⟩, z, env⟩, tc⟩ => (((xy, tc, z), env), d)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Separate the tuple key for a checked read with a fixed address. -/
def readSplit {E : Type} : (((Tc × Z) × E) × DB) ≃ ((DB × (Z × E)) × Tc) where
  toFun := fun ⟨⟨⟨tc, z⟩, e⟩, d⟩ => ((d, z, e), tc)
  invFun := fun ⟨⟨d, z, e⟩, tc⟩ => (((tc, z), e), d)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [Fintype XY] [DecidableEq XY] [Fintype Tc] [Fintype Z] [Fintype Env]
  [Fintype DB] [DecidableEq DB] in
theorem split_oracle (M : Matrix (XY × DB) (XY × DB) ℂ) :
    onFactor (slotFst₃ XY (Tc × Z) Env DB) M =
      (blockDiagonal fun _ : Tc ↦
        M ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)).submatrix ordinarySplit ordinarySplit := by
  ext ⟨⟨⟨xy, tc, z⟩, env⟩, d⟩ ⟨⟨⟨xy', tc', z'⟩, env'⟩, d'⟩
  simp only [onFactor_apply, slotFst₃, Equiv.coe_fn_mk, submatrix_apply,
    ordinarySplit, Equiv.coe_fn_mk, blockDiagonal_apply, kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : tc = tc' <;> by_cases h₂ : z = z' <;> by_cases h₃ : env = env' <;>
    simp [h₁, h₂, h₃]

omit [Fintype XY] [Fintype Tc] [Fintype Z] [Fintype Env] [Fintype DB] in
theorem split_diagonal (p : DB → ℂ) :
    diagonal (fun m : ((XY × (Tc × Z)) × Env) × DB ↦ p m.2) =
      (blockDiagonal fun _ : Tc ↦
        diagonal (fun a : XY × DB ↦ p a.2)
          ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)).submatrix
        ordinarySplit ordinarySplit := by
  ext ⟨⟨⟨xy, tc, z⟩, env⟩, d⟩ ⟨⟨⟨xy', tc', z'⟩, env'⟩, d'⟩
  simp only [diagonal_apply, submatrix_apply, ordinarySplit, Equiv.coe_fn_mk, blockDiagonal_apply,
    kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : tc = tc' <;> by_cases h₂ : z = z' <;> by_cases h₃ : env = env' <;>
    by_cases h₅ : xy = xy' <;> by_cases h₆ : d = d' <;>
      simp [h₁, h₂, h₃, h₅, h₆]

variable [AddGroup Z]
omit [Fintype XY] [Fintype Tc] [Fintype Z] [Fintype Env] [Fintype DB] in
theorem split_shift (f : Tc → DB → Z)
    {V : Matrix ((Tc × Z) × DB) ((Tc × Z) × DB) ℂ}
    (hV : ∀ tc tc' z z' s s', V ((tc, z), s) ((tc', z'), s') =
      if tc = tc' ∧ z = z' + f tc' s' ∧ s = s' then 1 else 0) :
    onFactor (slotSnd₃ XY (Tc × Z) Env DB) V =
      (blockDiagonal fun c : Tc ↦
        labelControlled (fun a : (XY × DB) × (Z × Env) ↦
            f c a.1.2)
          fun l ↦ (1 : Matrix (XY × DB) (XY × DB) ℂ) ⊗ₖ
            (xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ))).submatrix
              ordinarySplit ordinarySplit := by
  ext ⟨⟨⟨xy, tc, z⟩, env⟩, d⟩ ⟨⟨⟨xy', tc', z'⟩, env'⟩, d'⟩
  simp only [onFactor_apply, slotSnd₃, Equiv.coe_fn_mk, hV, submatrix_apply,
    ordinarySplit, Equiv.coe_fn_mk, blockDiagonal_apply, labelControlled_apply, kroneckerMap_apply,
    Matrix.one_apply, xorShift_apply, Prod.mk.injEq]
  by_cases hdd : d = d'
  · subst d'
    by_cases h₁ : tc = tc' <;> by_cases h₃ : env = env' <;> by_cases h₅ : xy = xy' <;>
      simp [h₁, h₃, h₅]
  · simp [hdd]

omit [Fintype Tc] [Fintype Z] [Fintype DB] [DecidableEq DB] [AddGroup Z] in
theorem readSplit_read {E : Type} [DecidableEq E] (M : Matrix DB DB ℂ) :
    (1 : Matrix ((Tc × Z) × E) ((Tc × Z) × E) ℂ) ⊗ₖ M =
      (blockDiagonal fun _ : Tc => M ⊗ₖ (1 : Matrix (Z × E) (Z × E) ℂ)).submatrix
        readSplit readSplit := by
  ext ⟨⟨⟨tc, z⟩, e⟩, d⟩ ⟨⟨⟨tc', z'⟩, e'⟩, d'⟩
  simp only [Matrix.submatrix_apply, readSplit, Equiv.coe_fn_mk, blockDiagonal_apply,
    kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ht : tc = tc' <;> by_cases hz : z = z' <;> by_cases he : e = e' <;>
    simp [ht, hz, he]

omit [Fintype Tc] [Fintype Z] in
theorem readSplit_extract {X Y E : Type} [Fintype X] [DecidableEq Y] [DecidableEq E]
    (f : Tc → (Database X Y) → Z)
    {V : Matrix ((Tc × Z) × (Database X Y))
      ((Tc × Z) × (Database X Y)) ℂ}
    (hV : ∀ tc tc' z z' d d', V ((tc, z), d) ((tc', z'), d') =
      if tc = tc' ∧ z = z' + f tc' d' ∧ d = d' then 1 else 0) :
    onFactor (slotFst (Tc × Z) E (Database X Y)) V =
      (blockDiagonal fun c : Tc ↦
        labelControlled (fun p : Database X Y × (Z × E) ↦
          f c p.1)
          (fun l ↦ (1 : Matrix (Database X Y) (Database X Y) ℂ) ⊗ₖ
            (xorShift Z l ⊗ₖ (1 : Matrix E E ℂ)))).submatrix readSplit readSplit := by
  ext ⟨⟨⟨tc, z⟩, e⟩, D⟩ ⟨⟨⟨tc', z'⟩, e'⟩, D'⟩
  simp only [onFactor_apply, slotFst, Equiv.coe_fn_mk, hV, Matrix.submatrix_apply,
    readSplit, blockDiagonal_apply, labelControlled_apply, kroneckerMap_apply,
    Matrix.one_apply, xorShift_apply]
  by_cases hdd : D = D'
  · subst D'
    by_cases htc : tc = tc' <;> by_cases he : e = e' <;> simp [htc, he]
  · simp [hdd]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem split_commutator (f : Tc → (Database X Y) → Z)
    {V : Matrix ((Tc × Z) × (Database X Y)) ((Tc × Z) × (Database X Y)) ℂ}
    (hV : ∀ tc tc' z z' s s', V ((tc, z), s) ((tc', z'), s') =
      if tc = tc' ∧ z = z' + f tc' s' ∧ s = s' then 1 else 0) (t : ℕ) :
    (onFactor (slotSnd₃ (X × Y) (Tc × Z) Env (Database X Y)) V *
          onFactor (slotFst₃ (X × Y) (Tc × Z) Env (Database X Y))
            (compressedOracle X Y) -
        onFactor (slotFst₃ (X × Y) (Tc × Z) Env (Database X Y))
            (compressedOracle X Y) *
          onFactor (slotSnd₃ (X × Y) (Tc × Z) Env (Database X Y)) V) *
        diagonal (fun m : (((X × Y) × (Tc × Z)) × Env) × (Database X Y) ↦
          if m.2.size ≤ t then (1 : ℂ) else 0) =
      (blockDiagonal fun c : Tc ↦
          labelControlled (fun a : ((X × Y) × Database X Y) × (Z × Env) ↦
              f c a.1.2)
            (fun l ↦ (1 : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ) ⊗ₖ
              (xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ))) *
            (truncatedOracle X Y (t + 1) ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)) -
          (truncatedOracle X Y (t + 1) ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)) *
            labelControlled (fun a : ((X × Y) × Database X Y) × (Z × Env) ↦
              f c a.1.2)
            (fun l ↦ (1 : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ) ⊗ₖ
              (xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ)))).submatrix ordinarySplit ordinarySplit *
        diagonal (fun m : (((X × Y) × (Tc × Z)) × Env) × (Database X Y) ↦
          if m.2.size ≤ t then (1 : ℂ) else 0) := by
  rw [split_shift f hV, split_oracle,
    split_diagonal fun D : Database X Y ↦ if D.size ≤ t then 1 else 0]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← Pi.sub_apply, ← Pi.sub_apply,
    ← submatrix_sub, submatrix_mul_equiv, submatrix_mul_equiv,
    ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub, ← blockDiagonal_mul,
    ← blockDiagonal_mul]
  refine congrArg (fun F ↦ (blockDiagonal F).submatrix _ _) (funext fun c ↦ ?_)
  have h := commutator_mul_sizeProjector_kronecker_eq t _
    (labelControlled_mul_sizeProjector_kronecker
      (fun D ↦ f c D)
      (fun l ↦ xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ)) t)
  rw [sizeProjector] at h
  rw [Pi.sub_apply]
  exact h

end Blocks

end Quantum.SharedBound
end

section

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe v w
namespace Quantum.SharedBound

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S)
  (code : TpDCode k Dm Z)

theorem comDefect_trace_le_four (Env : QReg)
    (ρ : SubState (SharedComOut k X Y Cm Z Env × E.S)) :
    ENNReal.ofReal (sharedComDefect E ME code Env * ρ.matrix *
      (sharedComDefect E ME code Env)ᴴ).trace.re ≤ 4 * ENNReal.ofReal ρ.matrix.trace.re := by
  classical
  let U := onFactor (slotSnd₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (sharedExtractUnitary ME code)
  let V := onFactor (slotFst₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (E.U ())
  have hU := onFactor_mem_unitaryGroup (slotSnd₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S)
    (sharedExtractUnitary_mem_unitaryGroup ME code)
  have hV := onFactor_mem_unitaryGroup (slotFst₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S)
    (E.unitary ())
  have h := MatrixMap.sum_trace_conj_sub_le_four (fun _ : Unit ↦ U * V) (fun _ : Unit ↦ V * U)
    (by simpa only [Fintype.sum_unique, U, V, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp (mul_mem hU hV)))
    (by simpa only [Fintype.sum_unique, U, V, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp (mul_mem hV hU))) ρ.posSemidef
  simpa only [Fintype.sum_unique, MatrixMap.conj_apply, U, V, sharedComDefect] using h

/-- Summing every retained answer gives a read commutator cap independent of the answer count. -/
theorem readComDefect_trace_le_four (Env : QReg) (c : X)
    (ρ : SubState (SharedReadComOut k Cm Z Env × E.S)) :
    ∑ a, ENNReal.ofReal (sharedReadComDefect E ME code Env c a * ρ.matrix *
      (sharedReadComDefect E ME code Env c a)ᴴ).trace.re ≤ 4 *
        ENNReal.ofReal ρ.matrix.trace.re := by
  classical
  let U := onFactor (slotFst (SharedTpIC k Cm × Z) Env E.S) (sharedExtractUnitary ME code)
  let J := fun a ↦ (1 : Matrix (SharedReadComOut k Cm Z Env) (SharedReadComOut k Cm Z Env) ℂ) ⊗ₖ
    E.classicalRead.A c a
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp
    (onFactor_mem_unitaryGroup (slotFst (SharedTpIC k Cm × Z) Env E.S)
      (sharedExtractUnitary_mem_unitaryGroup ME code))
  have hJ : ∑ a, (J a)ᴴ * J a = 1 := by
    simp only [J, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mul_one,
      E.classicalRead.hermitian, E.classicalRead.orthogonal, ite_true]
    change ∑ a, (kroneckerBilinear (R := ℂ)
      (1 : Matrix (SharedReadComOut k Cm Z Env) (SharedReadComOut k Cm Z Env) ℂ))
      (E.classicalRead.A c a) = 1
    rw [← map_sum, E.classicalRead.complete]
    exact one_kronecker_one
  have hF : ∑ a, (J a * U)ᴴ * (J a * U) = 1 := by
    calc
      _ = Uᴴ * (∑ a, (J a)ᴴ * J a) * U := by
        simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hJ, Matrix.mul_one, hU]
  have hG : ∑ a, (U * J a)ᴴ * (U * J a) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU, Matrix.one_mul] using hJ
  exact MatrixMap.sum_trace_conj_sub_le_four (fun a ↦ J a * U) (fun a ↦ U * J a) hF hG ρ.posSemidef

/-- Both commutation defects are at most four for every total call budget. -/
theorem comBound_four : SharedComBound.{v, w} E ME code (fun _ ↦ 4) := by
  constructor
  · intro t A Env α x ρ _
    exact (tsum_le_tsum fun a ↦ comDefect_trace_le_four E ME code Env
      ((E.mixedExtractRuntime ME code).jointPost₂ .instruments x ρ a)).trans
      (tsum_weighted_trace_le _
        (QuantumRuntime.tsum_jointPost₂_trace_le_one _ _ x ρ) 4)
  · intro t A Env α x ρ c _
    exact (tsum_le_tsum fun a ↦ readComDefect_trace_le_four E ME code Env (c a)
      ((E.mixedExtractRuntime ME code).jointPost₂ .instruments x ρ a)).trans
      (tsum_weighted_trace_le _
        (QuantumRuntime.tsum_jointPost₂_trace_le_one _ _ x ρ) 4)

end Quantum.SharedBound
end

section

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe v w
namespace Quantum.SharedBound

section readBlocks

variable {k : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem controlled_read_defect_apply {ι E : Type*} [Fintype E] [DecidableEq E]
    (π : Database X Y → ι) (U : ι → Matrix E E ℂ) (x : X) (a : Option Y)
    (d d' : Database X Y) (e e' : E) :
    let T := labelControlled (fun p : Database X Y × E ↦ π p.1)
      (fun l ↦ (1 : Matrix (Database X Y) (Database X Y) ℂ) ⊗ₖ U l)
    ((checkedReadProjector x a ⊗ₖ (1 : Matrix E E ℂ)) * T -
      T * (checkedReadProjector x a ⊗ₖ (1 : Matrix E E ℂ))) (d, e) (d', e') =
      checkedReadProjector x a d d' * (U (π d') e e' - U (π d) e e') := by
  dsimp only
  simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, labelControlled_apply,
    kroneckerMap_apply, Matrix.one_apply, mul_comm, sub_mul]

variable [AddCommGroup Y]
private theorem sum_trace_fixedReadDefect_le [UniformAnswerMeasure (X →ₒ Y)]
    {ι E : Type*} [Fintype E] [DecidableEq E] (π : Database X Y → ι)
    (U : ι → Matrix E E ℂ) (hU : ∀ l, U l ∈ unitaryGroup E ℂ) (t : ℕ) (x : X)
    (σ : Matrix (Database X Y × E) (Database X Y × E) ℂ) (hσ : σ.PosSemidef)
    (hpop : QuerySupportedOn (fun i : Database X Y × E ↦ i.1.size) (Set.Iic t) σ) :
    let K : Option Y → Matrix (Database X Y × E) (Database X Y × E) ℂ :=
      fun a i j ↦
      checkedReadProjector x a i.1 j.1 * (U (π j.1) i.2 j.2 - U (π i.1) i.2 j.2)
    ∑ a, (K a * σ * (K a)ᴴ).trace.re ≤
      24 * (Database.instability π (t + 1)).toReal * σ.trace.re := by
  let K : Option Y → Matrix (Database X Y × E) (Database X Y × E) ℂ :=
    fun a i j ↦
    checkedReadProjector x a i.1 j.1 * (U (π j.1) i.2 j.2 - U (π i.1) i.2 j.2)
  let f : Database X Y × E → (X × Database X Y) × E := fun p ↦ ((x, p.1), p.2)
  let J := basisMatrix f
  have hJ : Jᴴ * J = 1 := conjTranspose_basisMatrix_mul_self (by
    intro a b h
    exact Prod.ext (congrArg (fun p : (X × Database X Y) × E ↦ p.1.2) h)
      (congrArg (fun p : (X × Database X Y) × E ↦ p.2) h))
  have hK (a : Option Y) : checkedReadDefect π U a * J = J * K a := by
    ext ⟨⟨y, d⟩, e⟩ ⟨d', e'⟩
    rw [mul_basisMatrix_apply]
    simp only [f, checkedReadDefect_apply, selectedCheckedReadProjector_apply]
    change _ = ∑ p, J ((y, d), e) p * K a p (d', e')
    by_cases hy : y = x
    · subst y
      simp [J, basisMatrix_apply, f, K, Fintype.sum_prod_type, ite_and]
    · simp [J, basisMatrix_apply, f, hy, K]
  have hp : QuerySupportedOn (fun i : (X × Database X Y) × E ↦ i.1.2.size)
      (Set.Iic t) (MatrixMap.conj J σ) := by
    refine hpop.conj ?_
    intro i j hij hj
    have he : i = f j := by
      simpa only [J, basisMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] using hij
    simpa [he, f] using hj
  have h := sum_trace_checkedReadDefect_le π U hU t (MatrixMap.conj J σ)
    (hσ.mul_mul_conjTranspose_same J) hp
  have ht (ρ : Matrix (Database X Y × E) (Database X Y × E) ℂ) :
      (MatrixMap.conj J ρ).trace = ρ.trace := MatrixMap.isTP_conj hJ ρ
  have he (a : Option Y) : MatrixMap.conj (checkedReadDefect π U a) (MatrixMap.conj J σ) =
      MatrixMap.conj J (MatrixMap.conj (K a) σ) := by
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, hK, MatrixMap.conj_mul,
      LinearMap.comp_apply]
  change ∑ a, (MatrixMap.conj (K a) σ).trace.re ≤ _
  change ∑ a, (MatrixMap.conj (checkedReadDefect π U a) (MatrixMap.conj J σ)).trace.re
    ≤ _ at h
  simpa only [he, ht] using h

private theorem trace_conj_blockDiagonal {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq C] (K : C → Matrix B B ℂ) (σ : Matrix (B × C) (B × C) ℂ) :
    (MatrixMap.conj (blockDiagonal K) σ).trace =
      ∑ c, (MatrixMap.conj (K c) (σ.submatrix (fun b ↦ (b, c)) (fun b ↦ (b, c)))).trace := by
  simp only [MatrixMap.trace_conj_apply, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    blockDiagonal_apply, ite_mul, zero_mul, Matrix.submatrix_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

private theorem trace_conj_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (K : Matrix B B ℂ) (σ : Matrix A A ℂ) :
    (MatrixMap.conj (K.submatrix e e) σ).trace =
      (MatrixMap.conj K (σ.submatrix e.symm e.symm)).trace := by
  let τ := σ.submatrix e.symm e.symm
  have hτ : τ.submatrix e e = σ := by ext i j; simp [τ]
  change (MatrixMap.conj (K.submatrix e e) σ).trace = (MatrixMap.conj K τ).trace
  conv_lhs => rw [← hτ]
  rw [MatrixMap.conj_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, MatrixMap.conj_apply]
  exact e.sum_comp (fun b ↦ (K * τ * Kᴴ) b b)

end readBlocks

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (ME : SharedMultiExtractor k Cm Dm (Database X Y))
  (code : TpDCode k Dm Z)
theorem sum_trace_readComDefect_le [UniformAnswerMeasure (X →ₒ Y)]
    (B : ℕ → ℝ≥0∞) (hB : ∀ t, B t ≠ ⊤)
    (hI : ∀ t (c : SharedTpIC k Cm),
      Database.instability (fun D => code.enc ⟨c.1, ME.extract c D⟩) (t + 1) ≤ B t)
    (t : ℕ) (x : X) (Env : QReg)
    (σ : Matrix (SharedReadComOut k Cm Z Env × (sharedCompressedVCOracle X Y).S)
      (SharedReadComOut k Cm Z Env × (sharedCompressedVCOracle X Y).S) ℂ) (hσ : σ.PosSemidef)
    (hpop : QuerySupportedOn (fun p ↦ p.2.size) (Set.Iic t) σ) :
    ∑ a, (sharedReadComDefect (sharedCompressedVCOracle X Y) ME code Env x a * σ *
      (sharedReadComDefect (sharedCompressedVCOracle X Y) ME code Env x a)ᴴ).trace.re ≤
      ((24 * B t)).toReal * σ.trace.re := by
  let S := B t
  have hS : S ≠ ⊤ := hB t
  let e := readSplit (Tc := SharedTpIC k Cm) (Z := Z) (E := Env) (DB := Database X Y)
  let f : SharedTpIC k Cm → (Database X Y) → Z :=
    fun tc d ↦ code.enc ⟨tc.1, ME.extract tc d⟩
  let lab := f
  let U := fun z ↦ xorShift Z z ⊗ₖ (1 : Matrix Env Env ℂ)
  let T := fun c ↦ labelControlled (fun p : Database X Y × (Z × Env) ↦ lab c p.1)
    (fun z ↦ (1 : Matrix (Database X Y) (Database X Y) ℂ) ⊗ₖ U z)
  let K := fun c a ↦
    (checkedReadProjector x a ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)) * T c -
    T c * (checkedReadProjector x a ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ))
  have hC (a : Option Y) : sharedReadComDefect (sharedCompressedVCOracle X Y) ME code Env x a =
      (blockDiagonal fun c ↦ K c a).submatrix e e := by
    unfold sharedReadComDefect
    change ((1 : Matrix ((SharedTpIC k Cm × Z) × Env) ((SharedTpIC k Cm × Z) × Env) ℂ) ⊗ₖ
        sharedReadProjector X Y x a) *
        onFactor (slotFst (SharedTpIC k Cm × Z) Env (Database X Y)) (sharedExtractUnitary ME code) -
      onFactor (slotFst (SharedTpIC k Cm × Z) Env (Database X Y)) (sharedExtractUnitary ME code) *
        ((1 : Matrix ((SharedTpIC k Cm × Z) × Env) ((SharedTpIC k Cm × Z) × Env) ℂ) ⊗ₖ
          sharedReadProjector X Y x a) = _
    rw [read_eq, readSplit_read, readSplit_extract f (sharedExtractUnitary_apply ME code),
      submatrix_mul_equiv, submatrix_mul_equiv,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    ext p q
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, blockDiagonal_apply]
    split_ifs <;> simp_all only [e, K, T, lab, U, Matrix.sub_apply, sub_self]
  let τ := σ.submatrix e.symm e.symm
  let σb := fun c ↦ τ.submatrix (fun b ↦ (b, c)) (fun b ↦ (b, c))
  have hb (c) : ∑ a, (MatrixMap.conj (K c a) (σb c)).trace.re ≤
      24 * S.toReal * (σb c).trace.re := by
    have hpsd : (σb c).PosSemidef := (hσ.submatrix _).submatrix _
    have hp : QuerySupportedOn (fun p : Database X Y × (Z × Env) ↦ p.1.size)
        (Set.Iic t) (σb c) := by
      intro b b' h
      obtain ⟨hl, hr⟩ := hpop (e.symm (b, c)) (e.symm (b', c)) h
      simpa [e, readSplit] using And.intro hl hr
    have he (a : Option Y) : K c a = fun p q : Database X Y × (Z × Env) ↦
        checkedReadProjector x a p.1 q.1 * (U (lab c q.1) p.2 q.2 - U (lab c p.1) p.2 q.2) := by
      ext p q
      exact controlled_read_defect_apply (lab c) U x a p.1 q.1 p.2 q.2
    have h := sum_trace_fixedReadDefect_le (lab c) U
      (fun z ↦ kronecker_mem_unitary (xorShift_mem_unitaryGroup z) (one_mem _))
      t x (σb c) hpsd hp
    have hi := ENNReal.toReal_mono hS (hI t c)
    simp only [he]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num))
      hpsd.trace_re_nonneg)
  have ht : ∑ c, (σb c).trace.re = σ.trace.re := by
    rw [← Complex.re_sum, ← MatrixMap.trace_eq_sum_trace_submatrix]
    exact congrArg Complex.re (e.symm.sum_comp (fun p ↦ σ p p))
  change ∑ a, (MatrixMap.conj (sharedReadComDefect (sharedCompressedVCOracle X Y) ME code Env x a)
    σ).trace.re ≤ _
  have htrace (a : Option Y) :
      (MatrixMap.conj (sharedReadComDefect
        (sharedCompressedVCOracle X Y) ME code Env x a) σ).trace =
        ∑ c, (MatrixMap.conj (K c a) (σb c)).trace := by
    rw [hC]
    exact (trace_conj_submatrix_equiv e _ σ).trans (trace_conj_blockDiagonal _ _)
  simp only [htrace, Complex.re_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ c, 24 * S.toReal * (σb c).trace.re := Finset.sum_le_sum fun c _ ↦ hb c
    _ = 24 * S.toReal * σ.trace.re := by rw [← Finset.mul_sum, ht]
    _ = _ := by simp [ENNReal.toReal_mul, S]

end Quantum.SharedBound
end

section

open Matrix OracleSpec
open scoped Kronecker ENNReal ComplexOrder Matrix.Norms.L2Operator

universe v w
namespace Quantum.SharedBound

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (ME : SharedMultiExtractor k Cm Dm (Database X Y))
  (code : TpDCode k Dm Z)

theorem bounded [UniformAnswerMeasure (X →ₒ Y)]
    (B : ℕ → ℝ≥0∞) (hB : ∀ t, B t ≠ ⊤)
    (hI : ∀ t (c : SharedTpIC k Cm),
      Database.instability (fun D => code.enc ⟨c.1, ME.extract c D⟩) (t + 1) ≤ B t)
    : SharedComBound.{v, w} (sharedCompressedVCOracle X Y) ME code (fun t => 24 * B t) := by
  constructor
  · intro t A Env α x ρ hx
    let S := B t
    have hS : S ≠ ⊤ := hB t
    -- the blocks
    let f : SharedTpIC k Cm → (Database X Y) → Z :=
      fun tc s ↦ code.enc ⟨tc.1, ME.extract tc s⟩
    let lab := f
    let Lb : SharedTpIC k Cm →
        Matrix (((X × Y) × Database X Y) × (Z × Env))
          (((X × Y) × Database X Y) × (Z × Env)) ℂ :=
      fun c ↦ labelControlled (fun a ↦ lab c a.1.2) fun l ↦
        (1 : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ) ⊗ₖ
          (xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ))
    let T := truncatedOracle X Y (t + 1) ⊗ₖ (1 : Matrix (Z × Env) (Z × Env) ℂ)
    let e := ordinarySplit (XY := X × Y) (Tc := SharedTpIC k Cm) (Z := Z) (Env := Env)
      (DB := Database X Y)
    let Psz : Matrix (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S)
        (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S) ℂ :=
      diagonal fun m ↦ if m.2.size ≤ t then 1 else 0
    -- on the range of `Psz`, the defect is block diagonal
    have hC : sharedComDefect (sharedCompressedVCOracle X Y) ME code Env * Psz =
        ((blockDiagonal fun c ↦ Lb c * T - T * Lb c).submatrix e e :
          Matrix (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S)
            (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S) ℂ) * Psz :=
      split_commutator f (sharedExtractUnitary_apply ME code) t
    -- each block, by Corollary 5.6 with the constant `24`
    have hb : ∀ c, ‖Lb c * T - T * Lb c‖ ^ 2 ≤ 24 * S.toReal := fun c ↦ by
      have h := l2_opNorm_commutator_purifiedMeasurement_sq_le_twentyFour_mul (lab c) (t + 1)
        (U := fun l ↦ xorShift Z l ⊗ₖ (1 : Matrix Env Env ℂ))
        fun l ↦ kronecker_mem_unitary (xorShift_mem_unitaryGroup l) (one_mem _)
      have h' := ENNReal.toReal_mono hS (hI t c)
      exact h.trans (by gcongr)
    -- one outcome
    let σf : α → Matrix (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S)
        (SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S) ℂ := fun a ↦
      (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).jointPost₂
        .instruments x ρ a).matrix
    have hleaf : ∀ a, ENNReal.ofReal (sharedComDefect (sharedCompressedVCOracle X Y) ME code Env *
        σf a * (sharedComDefect (sharedCompressedVCOracle X Y) ME code Env)ᴴ).trace.re
        ≤ ENNReal.ofReal (24 * S.toReal) * ENNReal.ofReal (σf a).trace.re := fun a ↦ by
      have hsupp : QuerySupportedOn
          (fun m : SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S ↦ m.2.size)
          (Set.Iic t) (σf a) :=
        outcome_size ME code x hx ρ a
      have hσ : MatrixMap.conj Psz (σf a) = σf a :=
        QuerySupportedOn.conj_diagonal_eq_self (fun m hm ↦ by simp [Set.mem_Iic.mp hm]) hsupp
      have hpsd : (σf a).PosSemidef := SubState.posSemidef _
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (Matrix.re_trace_mul_mul_conjTranspose_le_of_blockDiagonal
          (N := SharedComOut k X Y Cm Z Env × (sharedCompressedVCOracle X Y).S) e _
            (by positivity) hb hC hσ
          hpsd)
    calc sharedComError (sharedCompressedVCOracle X Y) ME code x ρ
        ≤ ∑' a, ENNReal.ofReal (24 * S.toReal) * ENNReal.ofReal (σf a).trace.re :=
          tsum_le_tsum hleaf
      _ = ENNReal.ofReal (24 * S.toReal) * ∑' a, ENNReal.ofReal (σf a).trace.re :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (24 * S.toReal) * 1 := by
          gcongr
          exact QuantumRuntime.tsum_jointPost₂_trace_le_one _ _ x ρ
      _ = 24 * B t := by
        rw [mul_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hS]
        norm_num [S]
  · intro t A Env α x ρ c hx
    let σf : α → Matrix (SharedReadComOut k Cm Z Env × (sharedCompressedVCOracle X Y).S)
        (SharedReadComOut k Cm Z Env × (sharedCompressedVCOracle X Y).S) ℂ := fun l ↦
      (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).jointPost₂
        .instruments x ρ l).matrix
    have hfinite : 24 * B t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (hB t)
    have hleaf (l : α) :
        (∑ a, ENNReal.ofReal (sharedReadComDefect
          (sharedCompressedVCOracle X Y) ME code Env (c l) a *
          (σf l) * (sharedReadComDefect
            (sharedCompressedVCOracle X Y) ME code Env (c l) a)ᴴ).trace.re)
        ≤ (24 * B t) * ENNReal.ofReal (σf l).trace.re := by
      have hpsd : (σf l).PosSemidef := SubState.posSemidef _
      have h := sum_trace_readComDefect_le ME code B hB hI t (c l) Env (σf l) hpsd
        (outcome_size ME code x hx ρ l)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
        (hpsd.mul_mul_conjTranspose_same
          (sharedReadComDefect
            (sharedCompressedVCOracle X Y) ME code Env (c l) a)).trace_re_nonneg)]
      calc
        _ ≤ ENNReal.ofReal (((24 * B t)).toReal * (σf l).trace.re) :=
          ENNReal.ofReal_le_ofReal h
        _ = _ := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfinite]
    calc
      sharedReadComError (sharedCompressedVCOracle X Y) ME code x ρ c
          ≤ ∑' l, (24 * B t) * ENNReal.ofReal (σf l).trace.re :=
        tsum_le_tsum hleaf
      _ = (24 * B t) * ∑' l, ENNReal.ofReal (σf l).trace.re :=
        ENNReal.tsum_mul_left
      _ ≤ (24 * B t) * 1 := by
        gcongr
        exact QuantumRuntime.tsum_jointPost₂_trace_le_one _ _ x ρ
      _ = (24 * B t) := mul_one _

theorem capped [UniformAnswerMeasure (X →ₒ Y)]
    (B : ℕ → ℝ≥0∞) (hB : ∀ t, B t ≠ ⊤)
    (hI : ∀ t (c : SharedTpIC k Cm),
      Database.instability (fun D => code.enc ⟨c.1, ME.extract c D⟩) (t + 1) ≤ B t)
    : SharedComBound.{v, w} (sharedCompressedVCOracle X Y) ME code
        (fun t => min 4 (24 * B t)) := by
  have hb := bounded.{v, w} ME code B hB hI
  have hf := comBound_four.{v, w} (sharedCompressedVCOracle X Y) ME code
  constructor
  · intro t A Env α x ρ hx
    exact le_min (hf.1 t x ρ hx) (hb.1 t x ρ hx)
  · intro t A Env α x ρ c hx
    exact le_min (hf.2 t x ρ c hx) (hb.2 t x ρ c hx)

end Quantum.SharedBound
end

section

/-! Commutation with a shared, shape-dependent extraction port. The key reindexing
uses the strategy of VCVio's SaltedMerkle.instability_online_keys_le (Apache 2.0). -/
open Quantum Matrix OracleSpec MerkleTreeHashing
open scoped ENNReal Kronecker Matrix.Norms.L2Operator

universe v w
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax kc n : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (role : Fin k → LeafRole)

/-- Bound ordinary and checked commutation at the stated shared Merkle error. -/
theorem localized_commutation [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)
    (hkc : Cap rule kc) :
    SharedComBound.{v, w} (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code
      (sharedMerkleErrors (Fintype.card Y) kc dmax).com := by
  let : UniformAnswerMeasure (X →ₒ Y) := UniformAnswerMeasure.ofFiniteNonempty _
  exact SharedBound.capped _ code
    (fun t => min 1 ((kc + 2 * t : ℝ≥0∞) / Fintype.card Y))
    (fun _ => ne_top_of_le_ne_top (by norm_num) (min_le_left _ _))
    (fun t tic => encoded_instability enc rule role code tic hkc t)

variable [UniformAnswerMeasure (X →ₒ Y)]

theorem allocated (t : ℕ) (hn : n ≤ t) :
    n * kc + 2 * (t - n) ≤ max kc 2 * t := by
  calc _ ≤ n * max kc 2 + max kc 2 * (t - n) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
            (Nat.mul_le_mul_right _ (le_max_right _ _))
       _ = _ := by rw [Nat.mul_comm n, ← Nat.mul_add, Nat.add_sub_of_le hn]

omit [Fintype X] in
/-- Step with any occupied-key set, including the empty set. -/
theorem key_rate [Finite X] (hkc : Cap rule kc)
    (keys : Finset (SharedTpIC k (RoundCm Msg Y plainLen))) (t : ℕ) (hn : keys.card ≤ t) :
    Database.instability
      (fun D => fun q : keys => (multiExtract enc role (localizeIV enc rule)).extract q.1 D)
      (t - keys.card + 1) ≤ min 1 (((max kc 2 * t : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  let tics : Fin keys.card → SharedTpIC k (RoundCm Msg Y plainLen) :=
    fun a => (keys.equivFin.symm a).1
  have hc := Database.instability_le_of_eq_imp
    (fun D => fun q : keys => (multiExtract enc role (localizeIV enc rule)).extract q.1 D)
    (joint enc rule role tics) (fun D D' h => ?_) (t - keys.card + 1)
  · refine hc.trans ((instability enc rule role tics hkc _).trans ?_)
    have hr := allocated (kc := kc) t hn
    gcongr
  · funext q
    obtain ⟨a, rfl⟩ := keys.equivFin.symm.surjective q
    exact congrFun h a

/-- Simultaneous controls for a fixed set of keys. A necessary local estimate for P5. -/
theorem joint_commutator {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (hkc : Cap rule kc) (keys : Finset (SharedTpIC k (RoundCm Msg Y plainLen)))
    (t : ℕ) (hn : keys.card ≤ t)
    (W : (∀ q : keys, TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) q.1.1) →
      Matrix (((X × Y) × Database X Y) × Aux) (((X × Y) × Database X Y) × Aux) ℂ)
    (hW : ∀ l a b, W l a b ≠ 0 → ∀ q : keys,
      (multiExtract enc role (localizeIV enc rule)).extract q.1 a.1.2 =
      (multiExtract enc role (localizeIV enc rule)).extract q.1 b.1.2)
    (hU : ∀ l, W l ∈ unitaryGroup _ ℂ)
    (hA : ∀ l, W l * (truncatedOracle X Y (t - keys.card + 1) ⊗ₖ (1 : Matrix Aux Aux ℂ)) =
      (truncatedOracle X Y (t - keys.card + 1) ⊗ₖ (1 : Matrix Aux Aux ℂ)) * W l) :
    let L := labelControlled (fun a => fun q : keys =>
      (multiExtract enc role (localizeIV enc rule)).extract q.1 a.1.2) W
    let T := truncatedOracle X Y (t - keys.card + 1) ⊗ₖ (1 : Matrix Aux Aux ℂ)
    ‖L * T - T * L‖ ^ 2 ≤ 24 * ((max kc 2 * t : ℕ) : ℝ) / Fintype.card Y := by
  have hi := (key_rate enc rule role hkc keys t hn).trans (min_le_right _ _)
  have hr := ENNReal.toReal_mono (by finiteness) hi
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at hr
  have hc := l2_opNorm_commutator_truncatedOracle_sq_le_twentyFour_mul
    (fun D => fun q : keys => (multiExtract enc role (localizeIV enc rule)).extract q.1 D)
    (t - keys.card + 1) (W := W) (fun l a b h => funext (hW l a b h)) hU hA
  apply hc.trans
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 24)

end SharedMerkle.Localized
end
