/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunState
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference

/-!
# Message-digest eligibility for the FORS score

The FORS forgery test reads a message digest, so its score needs only the message-digest cells of
the public key that the nonce cache has not used (`messageEligible`). On a publicly separated
setup none of these cells carries a target of the projected reference, so the `κ`-score of the
eligible cells commutes with the good projector of the projected targets
(`commute_goodProjector_kappaDatabaseScoreFactor_messageEligible`). A signature removes exactly
its own digest address (`messageEligible_update`). A direct call of the projected reference is
therefore charged only on its message-digest eligible rows
(`rpow_inv_two_kappaDatabaseScorePotential_projectedDirectKraus_le`).
-/

public section

open Quantum Matrix
open SLHDSA.SHAKE128s.AdaptiveFors SLHDSA.SHAKE128s.ForsCoverage
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.CanonicalOverlay

variable {D : Finset Bytes} {pk : PublicKey}

/-- The raw addresses that are the message-digest input of some nonce and frame under the public
key: the two public blocks follow the first `n` bytes (`mem_messageCells`). -/
def messageCells (D : Finset Bytes) (pk : PublicKey) : Finset D :=
  Finset.univ.filter fun x =>
    (x.val.drop n).take (2 * n) = HashSeparation.publicBytes (pk.seed, pk.root)

/-- A raw address is a message cell exactly when it is a message-digest input. -/
theorem mem_messageCells {x : D} :
    x ∈ messageCells D pk ↔ ∃ r f, x.val = Hashing.messageInput r pk f := by
  simp only [messageCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hlen : n ≤ x.val.length := by
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop, HashSeparation.publicBytes,
        List.length_append, Bridge.length_bytesBE] at this
      omega
    let b : SLHDSA.Bytes n := ⟨(x.val.take n).toArray, by simp [hlen]⟩
    refine ⟨(Bridge.bytesEquiv n).symm b, x.val.drop (n + 2 * n), ?_⟩
    have hb : bytesBE n ((Bridge.bytesEquiv n).symm b) = x.val.take n := by
      rw [Bridge.bytesBE_bytesEquiv_symm]
      simp [b]
    rw [Hashing.messageInput, hb, List.append_assoc, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop n x.val]
    congr 1
    rw [← List.take_append_drop (2 * n) (x.val.drop n), h, List.drop_drop]
    simp [HashSeparation.publicBytes]
  · rintro ⟨r, f, hx⟩
    rw [hx, Hashing.messageInput, List.append_assoc, List.append_assoc,
      List.drop_left' (Bridge.length_bytesBE n r), ← List.append_assoc,
      List.take_left' (by simp [two_mul])]
    rfl

/-- The message-digest cells eligible for a forgery digest test: the message cells of the public
key whose nonce and frame are not in the nonce cache. -/
noncomputable def messageEligible (D : Finset Bytes) (pk : PublicKey) (c : NonceCache) :
    Finset D :=
  cacheEligible D pk c ∩ messageCells D pk

/-- Membership in the message-digest eligible set. -/
theorem mem_messageEligible {c : NonceCache} {x : D} :
    x ∈ messageEligible D pk c ↔ x ∈ cacheEligible D pk c ∧ x ∈ messageCells D pk := by
  simp [messageEligible]

/-- A new signature removes precisely its own digest address from message-digest eligibility. -/
theorem messageEligible_update (pk : PublicKey) (c : NonceCache) (f : Bytes) (r : Digest)
    (fresh : c f = none) (inside : Hashing.messageInput r pk f ∈ D) :
    messageEligible D pk (Function.update c f (some r)) =
      (messageEligible D pk c).erase ⟨_, inside⟩ := by
  classical
  ext x
  simp only [mem_messageEligible, Finset.mem_erase, cacheEligible_update pk c f r fresh inside]
  tauto

/-- On a publicly separated setup no message cell carries a projected target. -/
theorem projectedTargets_eq_none_of_mem_messageCells (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) {x : D} (hx : x ∈ messageCells D setup.pk) :
    projectedTargets D setup served x = none := by
  obtain ⟨r, f, hr⟩ := mem_messageCells.mp hx
  exact projectedTargets_messageInput D setup separated served x r f hr

/-- On a publicly separated setup no message-digest eligible cell carries a projected target. -/
theorem projectedTargets_eq_none_of_mem_messageEligible (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (c : NonceCache) {x : D}
    (hx : x ∈ messageEligible D setup.pk c) :
    projectedTargets D setup served x = none :=
  projectedTargets_eq_none_of_mem_messageCells setup separated served (mem_messageEligible.mp hx).2

/-- On a publicly separated setup the good projector of the projected targets commutes with the
`κ`-score of the message-digest eligible cells. -/
theorem commute_goodProjector_kappaDatabaseScoreFactor_messageEligible (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (c : NonceCache) (κ : ℝ) (parse : DigestBits → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) :
    Commute (goodProjector (projectedTargets D setup served))
      (kappaDatabaseScoreFactor κ parse τ n d (messageEligible D setup.pk c)) :=
  commute_goodProjector_kappaDatabaseScoreFactor _ κ parse τ n d _ fun _ hx =>
    projectedTargets_eq_none_of_mem_messageEligible setup separated served c hx

/-! ## The direct call of the projected reference -/

variable (D) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

open QuantumRuntime in
/-- On a publicly separated setup, a direct call of the projected reference raises the root of
the message-digest eligible `κ`-score potential by at most the root of `6 (1 + κ)` times the
ledger mean times the weight of its input on the rows whose base address is message-digest
eligible. The good projector commutes with the score and does not raise the row weight, and the
overlaid call is charged by `rpow_inv_two_kappaDatabaseScorePotential_overlayCall_eligible_le`. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_projectedDirectKraus_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1) (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (c : NonceCache) (parse : DigestBits → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    let eligible := messageEligible D setup.pk c
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (potential score (MatrixMap.conj (projectedDirectKraus D address setup served) σ)) ^
        (2⁻¹ : ℝ) ≤
      (potential score σ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d) *
          rowWeight (fun q : X × DigestBits => address q.1 ∈ eligible) σ) ^ (2⁻¹ : ℝ) := by
  intro eligible score
  set T := projectedTargets D setup served
  set G := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ goodProjector T
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector T
  have hGσ : (MatrixMap.conj G σ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  have split : MatrixMap.conj (projectedDirectKraus D address setup served) σ =
      MatrixMap.conj (AdditiveOracle.overlayCompressedKraus address
        (openTableBits D address setup served)) (MatrixMap.conj G σ) := by
    rw [projectedDirectKraus, MatrixMap.conj_mul, LinearMap.comp_apply]
  have hcomm : Commute (goodProjector T) score :=
    commute_goodProjector_kappaDatabaseScoreFactor_messageEligible setup separated served c κ
      parse τ n d
  have h := rpow_inv_two_kappaDatabaseScorePotential_overlayCall_eligible_le hκ address
    (openTableBits D address setup served) parse τ n d eligible hGσ
  dsimp only at h
  rw [AdditiveOracle.branch_run₂_overlayCall_compressedRuntime, ← split] at h
  have half : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  refine h.trans (add_le_add (ENNReal.rpow_le_rpow ?_ half) (ENNReal.rpow_le_rpow
    (mul_le_mul_right ?_ _) half))
  · refine potential_conj_le_of_commute _ G hG.norm_le ?_ hσ
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, hcomm.eq]
  · exact rowWeight_conj_le_of_commute _ G hG.norm_le
      (commute_one_kronecker_goodProjector_kronecker_one T _).symm hσ

end SLHDSA.SHAKE128s.CanonicalOverlay
