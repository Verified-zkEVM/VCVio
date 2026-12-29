/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.SigningOracle

/-!
# Working-key recovery from unforgeability

A key-recovery adversary receives a public key and a signing oracle, and outputs a pair `(m, sk')`
consisting of a message and a candidate secret key. It wins when `m` was never queried to the
signing oracle and signing `m` with `sk'` verifies under `pk`. Note that `sk'` need not equal
the honest secret key — any key that signs a fresh message suffices. A fixed-message variant against
a predetermined message is the special case of pairing that fixed message with the output key.

This file proves the tight zero-loss reduction: for every `SignatureAlg` and every runtime,
key-recovery advantage equals the EUF-CMA advantage of
`KeyRecoveryAdversary.toUnforgeableAdversary`.
-/

public section

open OracleSpec OracleComp ENNReal

namespace SignatureAlg

universe u

variable {ι : Type u} {spec : OracleSpec ι} {M PK SK S : Type}

/-- An adversary attempting to recover a secret key that signs a fresh message using the signing
oracle. -/
structure KeyRecoveryAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Given the honest public key, query the signing oracle and output a fresh message together
  with a candidate secret key. -/
  main : PK → OracleComp (spec + (M →ₒ S)) (M × SK)

open scoped Classical in
/-- Key-recovery experiment. The adversary outputs `(m, sk')` and wins if it never queried `m`
and signing `m` with `sk'` verifies under `pk`. -/
@[expose] noncomputable def keyRecoveryExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : KeyRecoveryAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((m, sk'), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let σ ← sigAlg.sign pk sk' m
  let verified ← sigAlg.verify pk m σ
  return !log.wasQueried m && verified

/-- Key-recovery advantage under a `ProbCompRuntime`. -/
@[expose] noncomputable def keyRecoveryAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec))
    (adv : KeyRecoveryAdversary sigAlg) : ℝ≥0∞ :=
  rt.evalDist (keyRecoveryExperiment adv) {true}

/-- Reduction turning a key-recovery adversary into a standard EUF-CMA forger: run `adv` to obtain
`(m, sk')`, sign `m` locally with `sk'`, and output `(m, σ)`. -/
@[expose] def KeyRecoveryAdversary.toUnforgeableAdversary
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : KeyRecoveryAdversary sigAlg) :
    UnforgeableAdversary sigAlg where
  main pk := do
    let (m, sk') ← adv.main pk
    let σ ← liftM (sigAlg.sign pk sk' m)
    return (m, σ)

/-- The key-recovery experiment equals the EUF-CMA experiment of
`adv.toUnforgeableAdversary`. -/
theorem keyRecoveryExperiment_eq_unforgeableExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : KeyRecoveryAdversary sigAlg) :
    keyRecoveryExperiment adv =
      unforgeableExperiment adv.toUnforgeableAdversary := by
  simp [keyRecoveryExperiment, unforgeableExperiment, KeyRecoveryAdversary.toUnforgeableAdversary,
    runWithSigningOracle_bind, runWithSigningOracle_map, runWithSigningOracle_liftM]

/-- **Working-key recovery equals EUF-CMA of the reduction:** for every `SignatureAlg` and
runtime, key-recovery advantage equals the EUF-CMA advantage of `adv.toUnforgeableAdversary`. -/
theorem keyRecoveryAdvantage_eq_unforgeableAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec))
    (adv : KeyRecoveryAdversary sigAlg) :
    keyRecoveryAdvantage rt adv =
      unforgeableAdvantage rt adv.toUnforgeableAdversary := by
  unfold keyRecoveryAdvantage unforgeableAdvantage
  rw [keyRecoveryExperiment_eq_unforgeableExperiment]

end SignatureAlg
