/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Commutation
public import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Simulation of the mixed shared oracle

Intertwining both ports with evaluation at a random function yields the exact mixed law.
The argument adapts the compressed-oracle simulation to the shared table. Combining it
with the two commutation estimates supplies the first two security properties.
-/

public section

section

-- Adapted from VCVio 27feb655 Quantum/VC/Compressed.lean, Apache 2.0.
-- Single shared table, one ordinary port and a checked read indexed directly by X.

open Matrix MeasureTheory Convexity
open scoped Kronecker ENNReal NNReal

universe u uL vL w u₁ v₁

namespace Quantum.SharedSimulation
private theorem evalDistMap_eq_of_runtime_simulation
    {spec : QuantumOracleSpec.{u₁, v₁}} (R₁ R₂ : QuantumRuntime spec)
    (V : MatrixMap R₁.D R₂.D)
    (h : ∀ i r, (R₂.step i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (R₁.step i).branch r)
    (hV : V.IsTP) (hinit : V R₁.init.matrix = R₂.init.matrix)
    {L : LocalSig.{uL, vL}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, W u) → γ) : R₂.evalDistMap I x ρ f = R₁.evalDistMap I x ρ f := by
  simp only [QuantumRuntime.evalDistMap]
  refine congrArg Measure.sum (funext fun p ↦ ?_)
  rw [QuantumRuntime.trace_jointPost_eq_of_simulation I h hV hinit x ρ p]

private theorem runtimeLaw_eq_sum {spec : QuantumOracleSpec.{u₁, v₁}}
    {Ω : Type*} [Fintype Ω] (E : QuantumRuntime spec)
    (F : Ω → QuantumRuntime spec) (M : ∀ ω, Matrix (F ω).D E.D ℂ) (c : Ω → ℝ≥0)
    (hM : ∑ ω, (M ω)ᴴ * M ω = 1)
    (hstep : ∀ ω i r, ((F ω).step i).branch r ∘ₗ
        (MatrixMap.conj (M ω)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (M ω)).amplifyLeft (spec.Out i) ∘ₗ (E.step i).branch r)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix =
      ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    {L : LocalSig.{uL, vL}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, W u) → γ) :
    E.evalDistMap I x ρ f =
      ∑ ω, (c ω : ℝ≥0∞) • (F ω).evalDistMap I x ρ f := by
  have htr (p : Σ u, W u) : (E.jointPost I x ρ p).matrix.trace =
      ∑ ω, ((c ω : ℝ) : ℂ) * ((F ω).jointPost I x ρ p).matrix.trace := by
    rw [← MatrixMap.sum_trace_amplifyLeft_conj M hM]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsim := QuantumRuntime.simulation (R₁ := E) (R₂ := (F ω))
      (V := MatrixMap.conj (M ω)) I (hstep ω) x p
    have h' := LinearMap.congr_fun hsim (ρ.matrix ⊗ₖ E.init.matrix)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, hinit,
      kronecker_smul, map_smul] at h'
    rw [QuantumRuntime.matrix_jointPost, QuantumRuntime.matrix_jointPost, ← h', Matrix.trace_smul,
      smul_eq_mul]
  refine Measure.ext fun s hs ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs]
  simp only [smul_apply, smul_eq_mul, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs,
    htr, Complex.re_sum, Complex.re_ofReal_mul, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_congr fun p ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [ENNReal.ofReal_mul (c ω).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
  · exact fun ω _ ↦ mul_nonneg (c ω).coe_nonneg (SubState.trace_re_nonneg _)
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Ordinary and read intertwiners together intertwine every mixed runtime branch. -/
theorem mixed_step_intertwine (E F : SharedVCOracle X Y) (M : Matrix F.S E.S ℂ)
    (hU : ∀ i, F.U i * (1 ⊗ₖ M) = (1 ⊗ₖ M) * E.U i)
    (hA : ∀ c a, F.classicalRead.A c a * M = M * E.classicalRead.A c a)
    (p : (sharedMixedOracleSpec X Y).Port) (r : (sharedMixedOracleSpec X Y).Result p) :
    (F.mixedRuntime.step p).branch r ∘ₗ
        (MatrixMap.conj M).amplifyLeft ((sharedMixedOracleSpec X Y).In p) =
      (MatrixMap.conj M).amplifyLeft ((sharedMixedOracleSpec X Y).Out p) ∘ₗ
        (E.mixedRuntime.step p).branch r := by
  cases p with
  | inl p =>
    change MatrixMap.conj (F.coherent.U p) ∘ₗ (MatrixMap.conj M).amplifyLeft _ =
      (MatrixMap.conj M).amplifyLeft _ ∘ₗ MatrixMap.conj (E.coherent.U p)
    rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
      EmulatedOracle.coherent_U_mul_one_kronecker E.toEmulatedOracle F.toEmulatedOracle M hU]
  | inr c =>
    change Option Y at r
    change (F.classicalRead.step c).branch r ∘ₗ (MatrixMap.conj M).amplifyLeft Unit =
      (MatrixMap.conj M).amplifyLeft Unit ∘ₗ (E.classicalRead.step c).branch r
    rw [ProjectiveClassicalAnswers.step_branch, ProjectiveClassicalAnswers.step_branch,
      MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
      ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul, hA]

/-- An isometry intertwining both capabilities preserves every observed law. -/
theorem evalDistMap_eq_of_mixed_intertwine (E F : SharedVCOracle X Y) (M : Matrix F.S E.S ℂ)
    (hM : Mᴴ * M = 1)
    (hU : ∀ i, F.U i * (1 ⊗ₖ M) = (1 ⊗ₖ M) * E.U i)
    (hA : ∀ c a, F.classicalRead.A c a * M = M * E.classicalRead.A c a)
    (hinit : MatrixMap.conj M E.init.matrix = F.init.matrix) {L : LocalSig.{uL, vL}}
    (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (sharedMixedOracleSpec X Y) W A) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, W u) → γ) :
    F.mixedRuntime.evalDistMap I x ρ f = E.mixedRuntime.evalDistMap I x ρ f := by
  exact evalDistMap_eq_of_runtime_simulation E.mixedRuntime F.mixedRuntime (MatrixMap.conj M)
    (mixed_step_intertwine E F M hU hA) (MatrixMap.isTP_conj hM) hinit I x ρ f

/-- A complete family of mixed intertwiners resolves a runtime law as a mixture. -/
theorem evalDistMap_eq_sum_of_mixed_intertwine {Ω : Type*} [Fintype Ω] (E : SharedVCOracle X Y)
    (F : Ω → SharedVCOracle X Y) (M : ∀ ω, Matrix (F ω).S E.S ℂ) (c : Ω → ℝ≥0)
    (hM : ∑ ω, (M ω)ᴴ * M ω = 1)
    (hU : ∀ ω i, (F ω).U i * (1 ⊗ₖ M ω) = (1 ⊗ₖ M ω) * E.U i)
    (hA : ∀ ω d a, (F ω).classicalRead.A d a * M ω = M ω * E.classicalRead.A d a)
    (hinit : ∀ ω, MatrixMap.conj (M ω) E.init.matrix =
      ((c ω : ℝ) : ℂ) • (F ω).init.matrix)
    {L : LocalSig.{uL, vL}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (sharedMixedOracleSpec X Y) W A) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, W u) → γ) :
    E.mixedRuntime.evalDistMap I x ρ f =
      ∑ ω, (c ω : ℝ≥0∞) • (F ω).mixedRuntime.evalDistMap I x ρ f :=
  runtimeLaw_eq_sum E.mixedRuntime (fun ω ↦ (F ω).mixedRuntime) M c hM
    (fun ω ↦ mixed_step_intertwine E (F ω) (M ω) (hU ω) (hA ω)) hinit I x ρ f

variable [AddCommGroup Y]
omit [AddCommGroup Y] in
theorem sum_conjTranspose_evalRow_mul_self :
    ∑ H : X → Y, (evalRow H)ᴴ * evalRow H = 1 := by
  ext H' H''
  simp [Matrix.sum_apply, Matrix.mul_apply, evalRow, Matrix.one_apply, eq_comm]

omit [AddCommGroup Y] in
/-- Evaluating a complete table intertwines each optional read with the real read. -/
theorem rom_read_mul_evalRow (H : X → Y) (c : X) (a : Option Y) :
    (if a = some (H c) then (1 : Matrix Unit Unit ℂ) else 0) * evalRow H =
      evalRow H * diagonal (fun H' ↦ if some (H' c) = a then (1 : ℂ) else 0) := by
  ext u H'
  by_cases ha : a = some (H c) <;> by_cases hh : H = H' <;>
    simp_all [evalRow, mul_diagonal, eq_comm]

variable (X Y)
/-- The shared oracle in the complete function basis. -/
@[expose]
noncomputable def purified : SharedVCOracle X Y where
  S := QReg.of (X → Y)
  init := uniformFunctionState X Y
  U _ := tableOracle (id : (X → Y) → X → Y)
  unitary _ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact conjTranspose_tableOracle_mul_self _
  classicalRead := {
    A := fun c a ↦ diagonal fun H ↦ if some (H c) = a then 1 else 0
    hermitian := by
      intro c a
      ext H H'
      by_cases h : H = H' <;> by_cases ha : some (H c) = a <;>
        simp_all [conjTranspose_apply, eq_comm]
    orthogonal := by
      intro c a b
      rw [diagonal_mul_diagonal]
      ext H H'
      by_cases hab : a = b <;> by_cases h : H = H' <;>
        by_cases ha : some (H c) = a <;> by_cases hb : some (H c) = b <;>
        simp_all
    complete := by
      intro c
      ext H H'
      by_cases h : H = H' <;> simp [Matrix.sum_apply, Matrix.one_apply, h]
    commute_cells := by intros; simp only [diagonal_mul_diagonal, mul_comm]
    commute_ordinary := by
      intro i c a
      apply tableOracle_mul_one_kronecker_comm
      intro H H' h
      have he : H = H' := by
        by_contra hn
        exact h (by simp [hn])
      rw [he] }

variable {X Y}
/-- A read on a tabulated complete function selects exactly its optional value. -/
theorem compressedReadProjector_mul_tabulate (c : X) (a : Option Y) :
    sharedReadProjector X Y c a *
        (compressAll X Y * basisMatrix ((Database.ofFun : (X → Y) → Database X Y))) =
      (compressAll X Y * basisMatrix ((Database.ofFun : (X → Y) → Database X Y))) *
        diagonal (fun H ↦ if some (H c) = a then (1 : ℂ) else 0) := by
  have h : (diagonal (fun D : Database X Y ↦
      if D c = a then (1 : ℂ) else 0)) * basisMatrix ((Database.ofFun : (X → Y) → Database X Y)) =
      basisMatrix ((Database.ofFun : (X → Y) → Database X Y)) *
        diagonal (fun H ↦ if some (H c) = a then (1 : ℂ) else 0) := by
    ext D H
    simp only [diagonal_mul, mul_diagonal, basisMatrix_apply]
    by_cases he : D = (Database.ofFun : (X → Y) → Database X Y) H
    · subst D; exact mul_comm _ _
    · simp [he]
  calc
    _ = compressAll X Y *
        ((diagonal fun D : Database X Y ↦ if D c = a then (1 : ℂ) else 0) *
          basisMatrix ((Database.ofFun : (X → Y) → Database X Y))) := by
      rw [sharedReadProjector, Matrix.mul_assoc,
        ← Matrix.mul_assoc (compressAll X Y) (compressAll X Y),
        compressAll_mul_self, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_assoc]

theorem eval_init (H : X → Y) :
    MatrixMap.conj (evalRow H) (purified X Y).init.matrix =
      (((Fintype.card (X → Y) : ℝ≥0)⁻¹ : ℝ) : ℂ) • (sharedRomVCOracle X Y H).init.matrix := by
  change MatrixMap.conj (evalRow H) (uniformFunctionState X Y).matrix =
    _ • (SubState.basis ()).matrix
  rw [conj_evalRow_uniformFunctionState]
  apply congrArg (fun z : ℂ => z • (SubState.basis ()).matrix)
  simp

variable {L : LocalSig.{uL, vL}} (I : L.Interp)
  {W : QReg → Type w} {A : QReg} {γ : Type*} [MeasurableSpace γ]

theorem evalDistMap_mixed_compressedVCOracle
    (x : QuantumComp L (sharedMixedOracleSpec X Y) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (sharedCompressedVCOracle X Y).mixedRuntime.evalDistMap I x ρ f =
      ∑ H : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ •
        (sharedRomVCOracle X Y H).mixedRuntime.evalDistMap I x ρ f := by
  rw [evalDistMap_eq_of_mixed_intertwine
    (purified X Y) (sharedCompressedVCOracle X Y)
    (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y))
    conjTranspose_compressAll_mul_basisMatrix_mul_self
    (fun _ => compressedOracle_mul_one_kronecker_compressAll_mul_basisMatrix)
    compressedReadProjector_mul_tabulate
    conj_compressAll_mul_basisMatrix_uniformFunctionState I x ρ f,
    evalDistMap_eq_sum_of_mixed_intertwine (purified X Y)
      (fun H ↦ sharedRomVCOracle X Y H) (fun H ↦ evalRow H)
      (fun _ ↦ (Fintype.card _ : ℝ≥0)⁻¹) sum_conjTranspose_evalRow_mul_self
      (fun H _ => oracleUnitary_kronecker_one_mul_one_kronecker_evalRow H)
      rom_read_mul_evalRow eval_init I x ρ f]
  simp [ENNReal.coe_inv]

theorem simulates_compressedVCOracle :
    SharedSimulates (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H ↦ (sharedRomVCOracle X Y H).mixedRuntime) (sharedCompressedVCOracle X Y) 0 := by
  intro t A W x f ρ _
  rw [mixedLawWith_barycenter, evalDistMap_mixed_compressedVCOracle]
  simp only [Pi.zero_apply, add_zero, le_refl, and_self]

end Quantum.SharedSimulation
end

section

open Quantum OracleSpec MerkleTreeHashing SharedMerkle.Locality Convexity
open scoped ENNReal

universe v w
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax kc : ℕ}

variable [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

/-- The localized rule satisfies the original IV contract. Its genuine shared extractor
meets admissibility, P1 and both clauses of P2 with the stated commutation error. -/
theorem simulation_and_commutation [dm : DecidableEq Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
    (hiv : RoundIVSound enc role rule ivValid)
    (hkc : ∀ (s : Option Stmt) (cm : Fin k → RoundCm Msg Y plainLen),
      (Finset.univ.filter fun i : Fin k =>
        (rule.toShapedRule.atFull s cm i).1 = true).card ≤ kc)
    (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z) :
    (localizeIV enc rule).toShapedRule = rule.toShapedRule ∧
    RoundIVSound enc role (localizeIV enc rule) ivValid ∧
    (multiExtract enc role (localizeIV enc rule)).Admissible ∧
    SharedSimulates.{v, w} (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H => (sharedRomVCOracle X Y H).mixedRuntime) (sharedCompressedVCOracle X Y)
      (sharedMerkleErrors (Fintype.card Y) kc dmax).sim ∧
    SharedOraclesCommute (sharedCompressedVCOracle X Y) ∧
    SharedComBound.{v, w} (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code
      (sharedMerkleErrors (Fintype.card Y) kc dmax).com := by
  have he : dm = (inferInstance : LinearOrder Msg).toDecidableEq := Subsingleton.elim _ _
  subst dm
  have hb := localized_commutation.{v, w} enc rule role (kc := kc) code hkc
  exact ⟨rfl, localizeIV_sound enc rule role ivValid hiv,
    multiExtract_admissible enc role (localizeIV enc rule),
    SharedSimulation.simulates_compressedVCOracle,
    sharedCompressedVCOracle_commute, hb⟩

end SharedMerkle.Localized
end
