/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.Extraction.Fors

/-!
# Exact FORS signatures from fixed-oracle verification

A FORS signature that recovers the honest public key either contains a collision
or agrees with the honest signature in every secret and authentication entry.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.Extraction.Fors

variable {hash : HasQuery HashSpec Id}

/-- A collision at the root compression, a tree authentication step, or a selected leaf. -/
@[expose] def Collision (hash : HasQuery HashSpec Id) (secretSeed publicSeed : Digest)
    (address : Address) (indices : SHAKE128s.Fors.Indices) (signature : ForsSignature) : Prop :=
  let nodes := SHAKE128s.Fors.node (m := Id) secretSeed publicSeed address
  let combine := fun height nodeIndex (left right : Digest) =>
    Hashing.tweakable (m := Id) publicSeed (SHAKE128s.Fors.nodeAddress address height nodeIndex)
      (BinaryPath.pairBytes (left, right))
  CompressionCollision hash (recoveredRoot hash signature indices publicSeed address)
      (canonicalRoots hash secretSeed publicSeed address) publicSeed address ∨
    ∃ i : Fin forsTrees,
      (∃ j < forsHeight, BinaryPath.Collision nodes combine (leafIndex indices i)
        (recoveredLeaf hash signature indices publicSeed address i) (siblings signature i) j) ∨
      LeafCollision hash secretSeed publicSeed address (leafIndex indices i) (signature i).secret

private theorem sign_apply (indices : SHAKE128s.Fors.Indices) (secretSeed publicSeed : Digest)
    (address : Address) (i : Fin forsTrees) :
    SHAKE128s.Fors.sign (m := Id) indices secretSeed publicSeed address i =
      { secret := SHAKE128s.Fors.secret (m := Id) secretSeed publicSeed address
          (leafIndex indices i)
        authentication := fun j => SHAKE128s.Fors.node (m := Id) secretSeed publicSeed address
          j.val (Nat.xor (leafIndex indices i / 2 ^ j.val) 1) } := by
  simp only [SHAKE128s.Fors.sign_eq_sequenceFin, Correctness.sequenceFin_id, bind, pure, leafIndex,
    ForsTreeSignature.mk.injEq, true_and]
  funext j
  rw [Correctness.offset_div_pow _ _ _ _ (le_of_lt j.isLt),
    Correctness.xor_add_even _ _ (Correctness.offset_even i.val forsHeight j.val j.isLt)]

/-- Recovering the honest FORS public key gives a collision or the exact honest signature. -/
theorem collision_or_eq_sign (secretSeed publicSeed : Digest) (address : Address)
    (indices : SHAKE128s.Fors.Indices) (signature : ForsSignature)
    (hpk : SHAKE128s.Fors.publicKeyFromSignature (m := Id) signature indices publicSeed address =
      Hashing.tweakable (m := Id) publicSeed (rootAddress address)
        (digestArrayBytes (canonicalRoots hash secretSeed publicSeed address))) :
    Collision hash secretSeed publicSeed address indices signature ∨
      signature = SHAKE128s.Fors.sign (m := Id) indices secretSeed publicSeed address := by
  classical
  rcases publicKey_canonical_decomposition secretSeed publicSeed address indices signature hpk
    with hroot | htrees
  · exact Or.inl (Or.inl hroot)
  by_cases hcollision : Collision hash secretSeed publicSeed address indices signature
  · exact Or.inl hcollision
  refine Or.inr (funext fun i => ?_)
  rcases htrees i with ⟨hleaf, hauth⟩ | hpath
  · rcases recoveredLeaf_canonical_secret_or_collision secretSeed publicSeed address
      indices signature i hleaf with hsecret | hcollisionLeaf
    · rw [sign_apply]
      cases hsignature : signature i
      rw [hsignature] at hsecret hauth
      exact congrArg₂ ForsTreeSignature.mk hsecret (funext hauth)
    · exact (hcollision (Or.inr ⟨i, Or.inr hcollisionLeaf⟩)).elim
  · exact (hcollision (Or.inr ⟨i, Or.inl hpath⟩)).elim

end SLHDSA.SHAKE128s.Extraction.Fors
