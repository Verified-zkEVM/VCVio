/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrix
import all LatticeCrypto.MLDSA.SecurityMatrix
import all LatticeCrypto.MLDSA.SecurityHVZK

/-!
# Rejection probabilities for explicit-matrix ML-DSA

In one honest identification attempt, the prover draws a mask and the verifier draws a fresh
uniform challenge. Assume the primitive laws, `0 < γ₁ − β`, and `2γ₁ < q`. On every valid key,
the short shift `c·s₁` preserves the mass of the responses that pass the norm gate. The gate
therefore passes with probability `((2(γ₁ − β) − 1)/(2γ₁))^(256ℓ)`, an upper bound on full
acceptance. Separate bounds for the LowBits, low-part product, and hint-weight failures on the
passing region give an upper bound on total rejection.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto TransformOps

namespace MLDSA

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)

/-- The fraction of mask vectors that pass the response-norm gate, for `0 < γ₁ − β`
and `2γ₁ < q`. -/
@[expose] noncomputable def responseGateAcceptance (p : Params) : ℝ≥0∞ :=
  ((2 * (p.gamma1 - p.beta) - 1 : ℕ) : ℝ≥0∞) ^ (ringDegree * p.l) /
    ((2 * p.gamma1 : ℕ) : ℝ≥0∞) ^ (ringDegree * p.l)

namespace MatrixPublicKey

variable {p prims} (pk : MatrixPublicKey p prims) (nttOps : NTTRingOps)

/-- The LowBits gate rejects when the reconstructed low part reaches its norm threshold. -/
@[expose] def lowBitsRejects (cTilde : CommitHashBytes p) (z : RqVec p.l) : Prop :=
  let c := prims.sampleInBall cTilde
  let w := computeWApprox p prims nttOps pk.aHat c z pk.fpk.pk.t1
  p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec (w - c • pk.fpk.t0))

/-- The low-part product gate rejects when the norm of `c·t₀` reaches `γ₂`. -/
@[expose] def lowPartRejects (cTilde : CommitHashBytes p) : Prop :=
  p.gamma2 ≤ polyVecNorm (prims.sampleInBall cTilde • pk.fpk.t0)

/-- The hint gate rejects when the reconstructed hint has weight strictly greater than `ω`. -/
@[expose] def hintWeightRejects (cTilde : CommitHashBytes p) (z : RqVec p.l) : Prop :=
  let c := prims.sampleInBall cTilde
  let w := computeWApprox p prims nttOps pk.aHat c z pk.fpk.pk.t1
  p.omega < prims.hintWeight (prims.makeHintVec (-(c • pk.fpk.t0)) w)

end MatrixPublicKey

/-- On the response gate's passing region, the explicit-matrix simulator rejects exactly
when the LowBits, low-part product, or hint-weight gate rejects. -/
theorem hvzkSimOutMatrix_eq_none_iff_of_response_lt (pk : MatrixPublicKey p prims)
    (c : CommitHashBytes p) (z : RqVec p.l) (hz : polyVecNorm z < p.gamma1 - p.beta) :
    hvzkSimOutMatrix p prims nttOps pk c z = none ↔
      pk.lowBitsRejects nttOps c z ∨ pk.lowPartRejects nttOps c ∨
        pk.hintWeightRejects nttOps c z := by
  unfold hvzkSimOutMatrix hvzkSimOut
  dsimp only [MatrixPublicKey.lowBitsRejects, MatrixPublicKey.lowPartRejects,
    MatrixPublicKey.hintWeightRejects]
  split <;> rename_i h
  · split <;> rename_i h'
    · simp only [reduceCtorEq, false_iff]
      exact fun hf => hf.elim (not_le.mpr h.2) (fun hf' =>
        hf'.elim (not_le.mpr h'.1) (not_lt.mpr h'.2))
    · simp only [true_iff]
      exact Or.inr (or_iff_not_imp_left.mpr fun hc =>
        lt_of_not_ge fun hh => h' ⟨lt_of_not_ge hc, hh⟩)
  · exact iff_of_true rfl (Or.inl (le_of_not_gt fun hlo => h ⟨hz, hlo⟩))

variable [NeZero p.gamma1]

/-- The honest response `z = y + c·s₁` passes the response-norm gate with the same probability
as a fresh mask. The proof uses only the shortness of `s₁` from validity of the key. -/
theorem prEvent_shiftedMask_polyVecNorm_lt
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (hb : 0 < p.gamma1 - p.beta) (s₁ : RqVec p.l) (hs : polyVecBounded s₁ p.eta) :
    Pr{
      let y ← sampleMaskVec p.l p.gamma1
      let c ← $ᵗ (CommitHashBytes p)
      let z := y + prims.sampleInBall c • s₁}[polyVecNorm z < p.gamma1 - p.beta] =
      responseGateAcceptance p := by
  have he := honest_pregate_evalDistEq p prims nttOps hq
    (fun c => laws.sampleInBall_smul_bound c s₁ hs)
    (fun _ z => pure (polyVecNorm z < p.gamma1 - p.beta)) (fun _ => pure False)
    (fun _ _ hz => by simp [hz])
  have hr := (he.trans (OracleComp.EvalDistEq.bind_const _ _)).prEvent_eq id
  rw [responseGateAcceptance, ← prEvent_sampleMaskVec_polyVecNorm_lt p.l hb (Nat.sub_le ..) hq]
  simpa only [bind_pure_comp, Function.comp_def, map_bind, Functor.map_map, id_eq] using hr

/-- The probability that the low-bits, `c·t₀`, or hint gate rejects after the response gate passes.
The simulator draws a uniform challenge and an independent mask and applies all four gates. -/
@[expose] noncomputable def remainingRejectionProbability (pk : MatrixPublicKey p prims) : ℝ≥0∞ :=
  Pr{
    let c ← $ᵗ (CommitHashBytes p)
    let z ← sampleMaskVec p.l p.gamma1}[
      polyVecNorm z < p.gamma1 - p.beta ∧ hvzkSimOutMatrix p prims nttOps pk c z = none]

/-- A per-key bound on the joint probability of passing the response gate and failing at
least one later gate. A separate estimate for each gate suffices by the union bound.
The definition places no distributional or independence assumptions on the later gates. -/
@[expose] def MatrixRemainingRejectionBound (pk : MatrixPublicKey p prims) (r : ℝ≥0∞) : Prop :=
  remainingRejectionProbability p prims nttOps pk ≤ r

/-- Separate bounds on the joint mass of passing the response gate and failing each later
gate give a bound on remaining rejection. The three failure events may overlap. -/
theorem MatrixRemainingRejectionBound.of_gate_bounds (pk : MatrixPublicKey p prims)
    {rLow rProd rHint : ℝ≥0∞}
    (hLow : Pr{
      let c ← $ᵗ (CommitHashBytes p)
      let z ← sampleMaskVec p.l p.gamma1}[polyVecNorm z < p.gamma1 - p.beta ∧
        pk.lowBitsRejects nttOps c z] ≤ rLow)
    (hProd : Pr{
      let c ← $ᵗ (CommitHashBytes p)
      let z ← sampleMaskVec p.l p.gamma1}[polyVecNorm z < p.gamma1 - p.beta ∧
        pk.lowPartRejects nttOps c] ≤ rProd)
    (hHint : Pr{
      let c ← $ᵗ (CommitHashBytes p)
      let z ← sampleMaskVec p.l p.gamma1}[polyVecNorm z < p.gamma1 - p.beta ∧
        pk.hintWeightRejects nttOps c z] ≤ rHint) :
    MatrixRemainingRejectionBound p prims nttOps pk (rLow + rProd + rHint) := by
  let draws : ProbComp (CommitHashBytes p × RqVec p.l) := do
    let c ← $ᵗ (CommitHashBytes p)
    let z ← sampleMaskVec p.l p.gamma1
    return (c, z)
  let gated (f : CommitHashBytes p → RqVec p.l → Prop) (cz : CommitHashBytes p × RqVec p.l) :=
    polyVecNorm cz.2 < p.gamma1 - p.beta ∧ f cz.1 cz.2
  let low := gated (pk.lowBitsRejects nttOps)
  let prod := gated fun c _ => pk.lowPartRejects nttOps c
  let hint := gated (pk.hintWeightRejects nttOps)
  have hUnion := prEvent_or_le draws (fun cz => low cz ∨ prod cz) hint
  have hSplit := prEvent_or_le draws low prod
  have hle := prEvent_mono draws
    (gated fun c z => hvzkSimOutMatrix p prims nttOps pk c z = none)
    (fun cz => (low cz ∨ prod cz) ∨ hint cz) (by
      rintro ⟨c, z⟩ ⟨hz, h⟩
      rcases (hvzkSimOutMatrix_eq_none_iff_of_response_lt p prims nttOps pk c z hz).mp h with
        h | h | h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inl (Or.inr ⟨hz, h⟩)
      · exact Or.inr ⟨hz, h⟩)
  refine (show remainingRejectionProbability p prims nttOps pk ≤ _ from ?_).trans
    (add_le_add (add_le_add hLow hProd) hHint)
  simpa only [remainingRejectionProbability, draws, gated, low, prod, hint, prEvent_norm] using
    hle.trans (hUnion.trans (add_le_add hSplit le_rfl))

variable [DecidableEq prims.High]

/-- The single-attempt abort probability is the sum of two disjoint events. The response gate
rejects with probability `1 - responseGateAcceptance p`. On its passing region, the remaining
rejection probability is the mass of draws for which any later gate fails. -/
theorem prEvent_honestExecutionMatrix_eq_none
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (hb : 0 < p.gamma1 - p.beta) {pk : MatrixPublicKey p prims} {sk : SecretKey p}
    (hvalid : MatrixKeyMaterial p prims nttOps pk sk) :
    Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution pk sk}[x = none] =
      (1 - responseGateAcceptance p) + remainingRejectionProbability p prims nttOps pk := by
  let draws : ProbComp (CommitHashBytes p × RqVec p.l) := do
    let c ← $ᵗ (CommitHashBytes p)
    let z ← sampleMaskVec p.l p.gamma1
    return (c, z)
  let passes := fun cz : CommitHashBytes p × RqVec p.l =>
    polyVecNorm cz.2 < p.gamma1 - p.beta
  let aborts := fun cz : CommitHashBytes p × RqVec p.l =>
    hvzkSimOutMatrix p prims nttOps pk cz.1 cz.2 = none
  have he := identificationSchemeMatrix_perfectHVZK p prims nttOps laws hq pk sk
    ((validKeyPairMatrix_eq_true_iff ..).mpr hvalid)
  have hmap : simMatrix p prims nttOps pk =
      (fun cz => hvzkSimOutMatrix p prims nttOps pk cz.1 cz.2) <$> draws := by
    simp only [simMatrix, draws, map_bind, map_pure]
  have hpass : Pr{let cz ← draws}[passes cz] = responseGateAcceptance p := by
    have he' := (OracleComp.EvalDistEq.bind_const ($ᵗ (CommitHashBytes p))
      ((fun z : RqVec p.l => polyVecNorm z < p.gamma1 - p.beta) <$>
        sampleMaskVec p.l p.gamma1)).prEvent_eq id
    rw [responseGateAcceptance, ← prEvent_sampleMaskVec_polyVecNorm_lt p.l hb (Nat.sub_le ..) hq]
    simpa only [draws, passes, bind_pure_comp, Function.comp_def, map_bind, Functor.map_map,
      id_eq] using he'
  have hreject : Pr{let cz ← draws}[aborts cz ∧ ¬ passes cz] =
      1 - responseGateAcceptance p := by
    rw [← hpass, ← OracleComp.prEvent_not_eq_one_sub draws passes]
    refine prEvent_congr _ _ _ fun cz => ⟨And.right, fun hz => ⟨?_, hz⟩⟩
    change ¬polyVecNorm cz.2 < p.gamma1 - p.beta at hz
    simp only [aborts, hvzkSimOutMatrix, hvzkSimOut, hz, false_and, ite_false]
  rw [he.prEvent_eq _, hmap, prEvent_map]
  change Pr{let cz ← draws}[aborts cz] = _
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not draws aborts passes, hreject, add_comm]
  simp only [draws, passes, aborts, remainingRejectionProbability, map_bind, Functor.map_map,
    bind_pure_comp, and_comm]

/-- The response gate alone gives a lower bound on the single-attempt abort probability. -/
theorem one_sub_responseGateAcceptance_le_prEvent_honestExecutionMatrix_eq_none
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (hb : 0 < p.gamma1 - p.beta) {pk : MatrixPublicKey p prims} {sk : SecretKey p}
    (hvalid : MatrixKeyMaterial p prims nttOps pk sk) :
    1 - responseGateAcceptance p ≤
      Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution pk sk}[x = none] := by
  rw [prEvent_honestExecutionMatrix_eq_none p prims nttOps laws hq hb hvalid]
  exact le_self_add

/-- Passing every gate is at most as likely as passing the response-norm gate. -/
theorem prEvent_honestExecutionMatrix_ne_none_le
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (hb : 0 < p.gamma1 - p.beta) {pk : MatrixPublicKey p prims} {sk : SecretKey p}
    (hvalid : MatrixKeyMaterial p prims nttOps pk sk) :
    Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution pk sk}[x ≠ none] ≤
      responseGateAcceptance p := by
  have hle := one_sub_responseGateAcceptance_le_prEvent_honestExecutionMatrix_eq_none
    p prims nttOps laws hq hb hvalid
  rw [OracleComp.prEvent_not_eq_one_sub]
  exact (tsub_le_tsub_left hle 1).trans tsub_tsub_le

/-- A joint bound on the remaining rejections bounds the total abort probability by the
sum of the exact response-gate rejection probability and that joint bound. -/
theorem prEvent_honestExecutionMatrix_eq_none_le_of_remainingRejectionBound
    (laws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (hb : 0 < p.gamma1 - p.beta) {pk : MatrixPublicKey p prims} {sk : SecretKey p}
    (hvalid : MatrixKeyMaterial p prims nttOps pk sk) {r : ℝ≥0∞}
    (hr : MatrixRemainingRejectionBound p prims nttOps pk r) :
    Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution pk sk}[x = none] ≤
      (1 - responseGateAcceptance p) + r := by
  rw [prEvent_honestExecutionMatrix_eq_none p prims nttOps laws hq hb hvalid]
  exact add_le_add_right hr _

/-- The bad-key probability for a per-attempt abort threshold depends only on the residual
rejection probability of the public key once the response-gate rejection mass is added.
This equality transfers a tail estimate for the remaining gates to the cap-independent
EUF-CMA theorem. -/
theorem prEvent_matrixRelation_abort_gt_eq (laws : prims.Laws nttOps)
    (hq : 2 * p.gamma1 < modulus) (hb : 0 < p.gamma1 - p.beta) (t : ℝ≥0∞) :
    Pr{let ks ← (matrixRelation p prims nttOps).gen}[
      ¬ Pr{let x ← (identificationSchemeMatrix p prims nttOps).honestExecution ks.1 ks.2}[
        x = none] ≤ t] =
    Pr{let ks ← (matrixRelation p prims nttOps).gen}[
      ¬ (1 - responseGateAcceptance p) +
        remainingRejectionProbability p prims nttOps ks.1 ≤ t] := by
  refine prEvent_congr_of_support _ _ _ fun ⟨pk, sk⟩ hks => ?_
  have hrel := (matrixRelation p prims nttOps).gen_sound pk sk hks
  rw [prEvent_honestExecutionMatrix_eq_none p prims nttOps laws hq hb
    ((validKeyPairMatrix_eq_true_iff ..).mp hrel)]

end MLDSA
