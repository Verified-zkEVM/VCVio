/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao, Devon Tuma
-/

module
public import VCVio.Schemes.OOPS.Basic

/-! # Unforgeability of OOPS signatures

A forger wins when its signature verifies, its message was never signed, and at most `degree`
distinct messages were signed on the forged topic. The last condition is the degree rule of
Gurkan, Jovanovic and Novakovic, *OOPS: One-time Oblivious Polynomial Signatures* (ePrint
2025/2340, Section 5.1.1), in the winning event as in
`Signatures/OOPS/Game.lean` of `signature-security-lean`. Without it there is no security: from
`degree + 1` signatures on one topic, interpolation gives a signature on every message of that
topic.

The paper counts signature queries on the forged topic; `OOPS.Admissible` counts distinct messages.
Signing one message twice gives the same signature, so the extra wins it allows teach the forger
nothing, and the game here is at least as hard to win as the paper's.
-/

public section

open OracleComp OracleSpec

namespace OOPS

/-- At most `degree` distinct signed scalar messages lie on the final forgery's topic. -/
@[expose] def Admissible {F T : Type} [DecidableEq F] [DecidableEq T]
    (degree : ℕ) (mt : F × T) (signed : List (F × T)) : Prop :=
  ((signed.filter fun q => q.2 = mt.2).map Prod.fst).toFinset.card ≤ degree

/-- The degree rule is decidable from the signed messages and the final topic. -/
instance {F T : Type} [DecidableEq F] [DecidableEq T]
    (degree : ℕ) (mt : F × T) (signed : List (F × T)) :
    Decidable (OOPS.Admissible degree mt signed) := by unfold OOPS.Admissible; infer_instance

/-- The OOPS unforgeability experiment. It is `SignatureAlg.unforgeableExperiment` with the
degree rule added to the winning event: the forgery must verify, its message must never have been
signed, and at most `degree` distinct messages may have been signed on its topic. Signing,
verification and the adversary share the ambient oracles. -/
@[expose] def unforgeableExperiment {F T G₁ G₂ Gₜ : Type} [Field F] [SampleableType F]
    [DecidableEq F] [DecidableEq T] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂]
    [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₂ : G₂} {degree : ℕ}
    (adv : SignatureAlg.UnforgeableAdversary (scheme (T := T) e g₂ degree)) :
    OracleComp (unifSpec + ((T × Fin (degree + 1)) →ₒ G₁)) Bool := do
  let (pk, sk) ← (scheme (T := T) e g₂ degree).keygen
  let ((msg, σ), log) ← (scheme (T := T) e g₂ degree).runWithSigningOracle pk sk (adv.main pk)
  let verified ← (scheme (T := T) e g₂ degree).verify pk msg σ
  let signed := log.map fun q => q.1
  return !decide (msg ∈ signed) && decide (OOPS.Admissible degree msg signed) && verified

/-- Success probability in the OOPS unforgeability experiment under the supplied runtime. -/
@[expose] noncomputable def unforgeableAdvantage {F T G₁ G₂ Gₜ : Type} [Field F]
    [SampleableType F] [DecidableEq F] [DecidableEq T] [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₂ : G₂} {degree : ℕ}
    (runtime : ProbCompRuntime (OracleComp (unifSpec + ((T × Fin (degree + 1)) →ₒ G₁))))
    (adv : SignatureAlg.UnforgeableAdversary (scheme (T := T) e g₂ degree)) : ENNReal :=
  runtime.evalDist (unforgeableExperiment adv) {true}

end OOPS
