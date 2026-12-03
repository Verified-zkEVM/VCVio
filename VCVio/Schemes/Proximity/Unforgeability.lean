/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao, Devon Tuma
-/

module
public import VCVio.Schemes.Proximity.Basic

/-! # Unforgeability of proximity signatures

A forger wins when its signature verifies, its message (vector and slot) was never signed, and the
forged slot was signed at most once. The last condition is the restriction of many-slot proximate
existential unforgeability in Angeris and Gurkan, *Proximity Signatures* (2026, Section 2.3.1):
other slots may be signed any number of times. Without it there is no security, since two
signatures on one slot give, by affine combination, a signature on every vector of their affine
span in that slot.

This is the single-signer core of the paper's scheme: the encoding, the proximity proof and the
batching across signers are not modelled. The paper's public key is `κ⁻¹ • g₂` with verification
`⟨σ, pk⟩ = ⟨H(m, s), g₂⟩`; here, as in `signature-security-lean`, it is `x • g₂` with
`e σ g₂ = e (H(m, s)) pk`.
-/

public section

open OracleComp OracleSpec

namespace Proximity

/-- At most one of the signed messages lies on the forged message's slot, counting repeats. -/
@[expose] def admissible {F Slot : Type} [DecidableEq Slot] {dimension : ℕ}
    (msg : Message F Slot dimension) (signed : List (Message F Slot dimension)) : Prop :=
  (signed.filter fun m => m.2 = msg.2).length ≤ 1

/-- The slot rule is decidable from the signed messages and the forged slot. -/
instance {F Slot : Type} [DecidableEq Slot] {dimension : ℕ}
    (msg : Message F Slot dimension) (signed : List (Message F Slot dimension)) :
    Decidable (admissible msg signed) := by unfold admissible; infer_instance

/-- The many-slot unforgeability experiment for proximity signatures. It is
`SignatureAlg.unforgeableExperiment` with the slot rule added to the winning event: the forgery
must verify, its message must never have been signed, and its slot must have been signed at most
once. Signing, verification and the adversary share the ambient oracles. -/
@[expose] def unforgeableExperiment {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₂ : G₂}
    (adv : SignatureAlg.UnforgeableAdversary
      (scheme (Slot := Slot) (dimension := dimension) e g₂)) :
    OracleComp (unifSpec + (Index Slot dimension →ₒ G₁)) Bool := do
  let (pk, sk) ← (scheme (Slot := Slot) (dimension := dimension) e g₂).keygen
  let ((msg, σ), log) ← (scheme (Slot := Slot) (dimension := dimension) e g₂).runWithSigningOracle
    pk sk (adv.main pk)
  let verified ← (scheme (Slot := Slot) (dimension := dimension) e g₂).verify pk msg σ
  let signed := log.map fun q => q.1
  return !decide (msg ∈ signed) && decide (admissible msg signed) && verified

/-- Success probability in the many-slot unforgeability experiment under the supplied runtime. -/
@[expose] noncomputable def unforgeableAdvantage {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₂ : G₂}
    (runtime : ProbCompRuntime (OracleComp (unifSpec + (Index Slot dimension →ₒ G₁))))
    (adv : SignatureAlg.UnforgeableAdversary
      (scheme (Slot := Slot) (dimension := dimension) e g₂)) : ENNReal :=
  runtime.evalDist (unforgeableExperiment adv) {true}

end Proximity
