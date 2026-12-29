/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.CommitGuessing
public import LatticeCrypto.MLDSA.SecurityExpandARO
public import LatticeCrypto.MLDSA.SecurityHVZK
public import LatticeCrypto.MLDSA.UniformMatrix
import all LatticeCrypto.MLDSA.SecurityHVZK

/-!
# ML-DSA identification at a public matrix

The prover and verifier use the FIPS 204 arithmetic at the matrix in the statement. The key
generator samples that matrix independently of the public seed and publishes both parts of
`Power2Round(t)`. Publishing the low part lets the simulator reconstruct the honest rejection
tests, as in Barbosa et al., *Fixing and Mechanizing the Security Proof of Fiat-Shamir with
Aborts and Dilithium* (CRYPTO 2023), Lemma 4.

The simulator matches the honest transcript distribution on every valid key. A unit entry
bounds commitment guessing on an individual key, and the uniform matrix draw bounds the
probability of generating a key without such an entry.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto TransformOps

namespace MLDSA

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)

/-- Public statement for identification at an explicit transform-domain matrix. -/
structure MatrixPublicKey where
  /-- Matrix used in key generation, commitment and verification. -/
  aHat : TqMatrix p.k p.l
  /-- The public seed and the two parts of the rounded key vector. -/
  fpk : FullPublicKey p prims

/-- The short secrets and the explicit matrix determine the rounded key. Both keys carry the
same public seed and low part, and the secret key carries the hash of the encoded public key. -/
structure MatrixKeyMaterial (pk : MatrixPublicKey p prims) (sk : SecretKey p) : Prop where
  s1_short : polyVecBounded sk.s1 p.eta
  s2_short : polyVecBounded sk.s2 p.eta
  rounded : prims.power2RoundVec (pk.aHat * sk.s1 + sk.s2) = (pk.fpk.pk.t1, sk.t0)
  low_eq : pk.fpk.t0 = sk.t0
  rho_eq : pk.fpk.pk.rho = sk.rho
  hash_eq : sk.tr = prims.hashPublicKey sk.rho pk.fpk.pk.t1

/-- Boolean key relation for the explicit-matrix scheme. -/
noncomputable def validKeyPairMatrix (pk : MatrixPublicKey p prims) (sk : SecretKey p) : Bool :=
  @decide (MatrixKeyMaterial p prims nttOps pk sk) (Classical.propDecidable _)

@[simp] theorem validKeyPairMatrix_eq_true_iff (pk : MatrixPublicKey p prims) (sk : SecretKey p) :
    validKeyPairMatrix p prims nttOps pk sk = true ↔ MatrixKeyMaterial p prims nttOps pk sk :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Draw the matrix uniformly and generate short keys at that matrix. -/
@[expose] def keygenMatrix : ProbComp (MatrixPublicKey p prims × SecretKey p) := do
  let A ← $ᵗ (TqMatrix p.k p.l)
  let (pk, sk) ← NMA.keygenShortWith p prims nttOps (fun _ => A)
  return (⟨A, ⟨pk, sk.t0⟩⟩, sk)

/-- Honest key generation for the explicit-matrix relation. -/
def matrixRelation :
    GenerableRelation (MatrixPublicKey p prims) (SecretKey p)
      (validKeyPairMatrix p prims nttOps) where
  gen := keygenMatrix p prims nttOps
  gen_sound pk sk h := by
    simp only [keygenMatrix, NMA.keygenShortWith, bind_assoc, pure_bind, mem_support_bind_iff] at h
    obtain ⟨A, -, key, -, rho, -, s1, hs1, s2, hs2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ h)
    exact (validKeyPairMatrix_eq_true_iff ..).2
      ⟨NMA.mem_support_sampleShortVec hs1, NMA.mem_support_sampleShortVec hs2, rfl, rfl, rfl, rfl⟩

@[simp] theorem matrixRelation_gen :
    (matrixRelation p prims nttOps).gen = keygenMatrix p prims nttOps := by
  unfold matrixRelation
  rfl

/-- The ML-DSA identification protocol at the matrix supplied in the statement.
The response uses the commitment state and the secret key, as in FIPS 204 Algorithm 7. -/
@[expose] def identificationSchemeMatrix [DecidableEq prims.High] [NeZero p.gamma1] :
    IdenSchemeWithAbort (MatrixPublicKey p prims) (SecretKey p)
      (Commitment p prims) (SigningState p) (CommitHashBytes p) (Response p prims)
      (validKeyPairMatrix p prims nttOps) where
  commit pk _ := do
    let y ← sampleMaskVec p.l p.gamma1
    let w := pk.aHat * y
    return (prims.highBitsVec w, ⟨y, w⟩)
  respond pk := (identificationSchemeFull p prims nttOps).respond pk.fpk
  verify pk := verifyWithMatrix p prims nttOps pk.aHat pk.fpk.pk

section Fidelity

variable [DecidableEq prims.High] [NeZero p.gamma1] (fpk : FullPublicKey p prims)

/-- At the seed-expanded matrix the commitment and prover state agree for every witness. -/
theorem identificationSchemeMatrix_commit_expandA :
    (identificationSchemeMatrix p prims nttOps).commit ⟨prims.expandA fpk.pk.rho, fpk⟩ =
      (identificationSchemeFull p prims nttOps).commit fpk := rfl

/-- The response depends on the matrix only through the saved commitment state. -/
theorem identificationSchemeMatrix_respond (A : TqMatrix p.k p.l) :
    (identificationSchemeMatrix p prims nttOps).respond ⟨A, fpk⟩ =
      (identificationSchemeFull p prims nttOps).respond fpk := rfl

/-- Verification agrees with the full-public-key scheme at the seed-expanded matrix. -/
theorem identificationSchemeMatrix_verify_expandA :
    (identificationSchemeMatrix p prims nttOps).verify ⟨prims.expandA fpk.pk.rho, fpk⟩ =
      (identificationSchemeFull p prims nttOps).verify fpk := by
  funext w c z
  exact (identificationScheme_verify_eq_verifyWithMatrix p prims nttOps fpk.pk w c z).symm

end Fidelity

/-! ## Reconstruction from the rounded key equation -/

/-- At a valid matrix key, the verifier reconstructs `A·y − c·s₂ + c·t₀` from the response.
Only the rounded-key equation is needed for this identity. -/
theorem computeWApprox_matrix_eq (laws : prims.Laws nttOps)
    {A : TqMatrix p.k p.l} {sk : SecretKey p} {t1 : Vector prims.Power2High p.k}
    (hr : prims.power2RoundVec (A * sk.s1 + sk.s2) = (t1, sk.t0))
    (c : Rq) (y : RqVec p.l) :
    computeWApprox p prims nttOps A c (y + c • sk.s1) t1 = A * y - c • sk.s2 + c • sk.t0 := by
  have := laws.transform
  have hshift : prims.power2RoundShiftVec t1 + sk.t0 = A * sk.s1 + sk.s2 := by
    have ht1 : (prims.power2RoundVec (A * sk.s1 + sk.s2)).1 = t1 := congrArg Prod.fst hr
    have ht0 : (prims.power2RoundVec (A * sk.s1 + sk.s2)).2 = sk.t0 := congrArg Prod.snd hr
    rw [← ht1, ← ht0]
    refine Vector.ext fun i hi => ?_
    simp only [Primitives.power2RoundShiftVec, Primitives.power2RoundVec,
      Vector.getElem_add, Vector.getElem_map]
    exact laws.power2Round_decomp _
  have hAs : A * sk.s1 = prims.power2RoundShiftVec t1 + sk.t0 - sk.s2 := by
    rw [hshift, rqVec_add_sub_cancel]
  have hlin : A * (y + c • sk.s1) = A * y + c • (A * sk.s1) := by
    change nttOps.unhatVec (nttOps.matVecMul A (nttOps.hatVec (y + c • sk.s1))) = _
    rw [nttOps.hatVec_add, nttOps.matVecMul_add, nttOps.unhatVec_add]
    congr 1
    have hround {k : ℕ} (v : TqVec k) : nttOps.hatVec (nttOps.unhatVec v) = v := by
      refine Vector.ext fun i _ => ?_
      simp only [hatVec, unhatVec, Vector.getElem_map, laws.transform.toHat_fromHat]
    change nttOps.unhatVec (nttOps.matVecMul A (nttOps.hatVec (nttOps.unhatVec _))) =
      nttOps.unhatVec (nttOps.scalarVecMul _ (nttOps.hatVec (nttOps.unhatVec _)))
    rw [hround, hround]
    congr 1
    refine Vector.ext fun i _ => ?_
    simp only [matVecMul, scalarVecMul, Vector.getElem_map]
    exact nttOps.dot_scalar_right (nttOps.toHat c) _ _
  rw [NMA.computeWApprox_eq_mul_sub_smul p prims nttOps laws.transform, hlin, hAs]
  change _ + nttOps.coeffScalarVecMul c (_ + _ - _) - nttOps.coeffScalarVecMul c _ =
    A * y - nttOps.coeffScalarVecMul c sk.s2 + nttOps.coeffScalarVecMul c sk.t0
  rw [nttOps.coeffScalarVecMul_sub, nttOps.coeffScalarVecMul_add]
  refine Vector.ext fun i _ => ?_
  simp only [Vector.getElem_add, Vector.getElem_sub]
  abel

/-! ## Honest and simulated transcripts -/

/-- Fix the matrix used by the transcript functions of the full-public-key scheme. -/
private abbrev atMatrix (A : TqMatrix p.k p.l) : Primitives p :=
  { prims with expandA := fun _ => A }

/-- Honest transcript for a challenge and response, with the mask recovered as `z − c·s₁`. -/
def hvzkHonestOutMatrix (pk : MatrixPublicKey p prims) (sk : SecretKey p) :
    CommitHashBytes p → RqVec p.l →
      Option (Commitment p prims × CommitHashBytes p × Response p prims) :=
  hvzkHonestOut p (atMatrix p prims pk.aHat) nttOps ⟨pk.fpk.pk.rho, pk.fpk.pk.t1⟩ sk

/-- Simulated transcript for a challenge and response. The public matrix and low part let
the simulator reconstruct the hint and apply all four honest abort tests. -/
def hvzkSimOutMatrix (pk : MatrixPublicKey p prims) :
    CommitHashBytes p → RqVec p.l →
      Option (Commitment p prims × CommitHashBytes p × Response p prims) :=
  hvzkSimOut p (atMatrix p prims pk.aHat) nttOps ⟨⟨pk.fpk.pk.rho, pk.fpk.pk.t1⟩, pk.fpk.t0⟩

/-- Sample one uniform challenge and one mask, then apply the public transcript computation. -/
@[expose] def simMatrix [SampleableType (CommitHashBytes p)] [NeZero p.gamma1]
    (pk : MatrixPublicKey p prims) :
    ProbComp (Option (Commitment p prims × CommitHashBytes p × Response p prims)) := do
  let c ← $ᵗ (CommitHashBytes p)
  let z ← sampleMaskVec p.l p.gamma1
  return hvzkSimOutMatrix p prims nttOps pk c z

private theorem recover_highBits (laws : prims.Laws nttOps) (w s u : RqVec p.k)
    (hs : polyVecNorm s ≤ p.beta) (hr : polyVecNorm (prims.lowBitsVec (w - s)) < p.gamma2 - p.beta)
    (hu : polyVecNorm u < p.gamma2) :
    prims.useHintVec (prims.makeHintVec (-u) (w - s + u)) (w - s + u) = prims.highBitsVec w := by
  rw [useHintVec_makeHintVec p prims nttOps laws _ _ (fun j => by
    rw [Vector.get_eq_getElem, Vector.getElem_neg, polyNorm_neg]
    exact (LatticeCrypto.PolyVec.component_cInfNorm_le normOps u j).trans hu.le)]
  have hcancel : w - s + u + -u = w - s := by
    refine Vector.ext fun i _ => ?_
    simp only [Vector.getElem_add, Vector.getElem_neg]
    abel
  rw [hcancel]
  have hh := hide_lowVec p prims nttOps laws (w - s) s p.beta
    (fun j => (LatticeCrypto.PolyVec.component_cInfNorm_le normOps s j).trans hs) (fun j => by
      have hj := (LatticeCrypto.PolyVec.component_cInfNorm_le normOps
        (prims.lowBitsVec (w - s)) j).trans_lt hr
      simp only [Primitives.lowBitsVec, Vector.get_map, polyNorm] at hj ⊢
      omega)
  rw [rqVec_sub_add_cancel] at hh
  exact hh.symm

/-- For valid material the two deterministic transcripts agree, including when either gate
aborts. The proof uses the rounded-key equation and the bound on `c·s₂`. -/
theorem hvzkHonestOutMatrix_eq_hvzkSimOutMatrix (laws : prims.Laws nttOps)
    {pk : MatrixPublicKey p prims} {sk : SecretKey p} (h : MatrixKeyMaterial p prims nttOps pk sk)
    (c : CommitHashBytes p) (z : RqVec p.l) :
    hvzkHonestOutMatrix p prims nttOps pk sk c z = hvzkSimOutMatrix p prims nttOps pk c z := by
  have hw := computeWApprox_matrix_eq p prims nttOps laws h.rounded (prims.sampleInBall c)
    (z - prims.sampleInBall c • sk.s1)
  rw [rqVec_sub_add_cancel] at hw
  unfold hvzkHonestOutMatrix hvzkSimOutMatrix hvzkHonestOut hvzkSimOut
  dsimp only [atMatrix]
  change computeWApprox p (atMatrix p prims pk.aHat) nttOps pk.aHat (prims.sampleInBall c)
    z pk.fpk.pk.t1 = _ at hw
  simp only [h.low_eq, hw, rqVec_add_sub_cancel]
  split_ifs with hr hu
  · simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    exact (recover_highBits p prims nttOps laws _ _ _
      (laws.sampleInBall_smul_bound c sk.s2 h.s2_short) hr.2 hu.1).symm
  all_goals rfl

/-- The honest execution can draw `z` directly from the mask box. Outside the response gate
both computations abort, and inside the gate the short shift `c·s₁` preserves its mass. -/
theorem honestExecutionMatrix_evalDistEq_gated [DecidableEq prims.High] [NeZero p.gamma1]
    [SampleableType (CommitHashBytes p)] (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (pk : MatrixPublicKey p prims) (sk : SecretKey p) (hs : polyVecBounded sk.s1 p.eta) :
    (identificationSchemeMatrix p prims nttOps).honestExecution pk sk =ᵈ
      (do
        let c ← $ᵗ (CommitHashBytes p)
        let z ← sampleMaskVec p.l p.gamma1
        return hvzkHonestOutMatrix p prims nttOps pk sk c z) := by
  let fixed := atMatrix p prims pk.aHat
  let key : PublicKey p fixed := ⟨pk.fpk.pk.rho, pk.fpk.pk.t1⟩
  change (identificationScheme p fixed nttOps).honestExecution key sk =ᵈ _
  rw [honestExecution_eq_pregate]
  exact honest_pregate_evalDistEq p prims nttOps hq
    (fun c => laws.sampleInBall_smul_bound c sk.s1 hs)
    (fun c z => (pure (hvzkHonestOutMatrix p prims nttOps pk sk c z) : ProbComp _))
    (fun _ => pure none) (fun c z hz => by simp [hvzkHonestOutMatrix, hvzkHonestOut, hz])

/-- Perfect honest-verifier zero knowledge at every valid explicit-matrix key, including
the abort probability (Barbosa et al., CRYPTO 2023, Lemma 4). -/
theorem identificationSchemeMatrix_perfectHVZK [DecidableEq prims.High] [NeZero p.gamma1]
    [SampleableType (CommitHashBytes p)] (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus) :
    (identificationSchemeMatrix p prims nttOps).PerfectHVZK (simMatrix p prims nttOps) := by
  intro pk sk hrel
  have h := (validKeyPairMatrix_eq_true_iff ..).mp hrel
  simpa only [simMatrix, hvzkHonestOutMatrix_eq_hvzkSimOutMatrix p prims nttOps laws h] using
    honestExecutionMatrix_evalDistEq_gated p prims nttOps laws hq pk sk h.s1_short

/-! ## Good keys and commitment guessing -/

/-- An explicit matrix has an entry whose inverse transform is a unit of the coefficient ring. -/
@[expose] def MatrixPublicKey.HasUnitEntry {p : Params} {prims : Primitives p}
    (pk : MatrixPublicKey p prims) (nttOps : NTTRingOps) : Prop :=
  ∃ i j, IsUnit (nttOps.fromHat ((pk.aHat.get i).get j))

/-- On a key with a unit entry, each commitment has probability at most
`((2γ₂ + 1)/(2γ₁))^256`. -/
theorem prEvent_commitMatrix_eq_le_ofReal [DecidableEq prims.High] [NeZero p.gamma1]
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (pk : MatrixPublicKey p prims) (sk : SecretKey p) (h : pk.HasUnitEntry nttOps)
    (cm : Commitment p prims) :
    Pr{let x ← Prod.fst <$> (identificationSchemeMatrix p prims nttOps).commit pk sk}[x = cm] ≤
      ENNReal.ofReal (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree) := by
  obtain ⟨i, j, hu⟩ := h
  exact prEvent_commit_eq_le_ofReal (atMatrix p prims pk.aHat) nttOps
    { laws with } hq ⟨pk.fpk.pk.rho, pk.fpk.pk.t1⟩ sk i j hu cm

/-- Projecting the matrix out of key generation gives exactly a uniform matrix in distribution. -/
theorem keygenMatrix_matrix_evalDistEq :
    (fun ks => ks.1.aHat) <$> (keygenMatrix p prims nttOps) =ᵈ ($ᵗ (TqMatrix p.k p.l)) := by
  simp only [keygenMatrix, map_bind, map_pure]
  conv_rhs => rw [← bind_pure ($ᵗ (TqMatrix p.k p.l))]
  exact EvalDistEq.bind_right _ fun A => OracleComp.EvalDistEq.bind_const _ (pure A)

/-- With the FIPS 204 NTT, key generation draws a key without a unit entry with probability
at most `(256/q)^(k·l)`. -/
theorem prEvent_matrixRelation_not_hasUnitEntry_le_ofReal :
    Pr{let ks ← (matrixRelation p prims Concrete.concreteNTTRingOps).gen}[
      ¬ ks.1.HasUnitEntry Concrete.concreteNTTRingOps] ≤
      ENNReal.ofReal (((ringDegree : ℝ) / modulus) ^ (p.k * p.l)) := by
  have h := (keygenMatrix_matrix_evalDistEq p prims Concrete.concreteNTTRingOps).prEvent_eq
    (fun A => ¬ ∃ i j, IsUnit (Concrete.concreteNTTRingOps.fromHat ((A.get i).get j)))
  rw [prEvent_map] at h
  exact h.le.trans (prEvent_uniformSample_not_exists_isUnit_le_ofReal p.k p.l)

end MLDSA
