/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg

/-!
# Beyond unforgeability: message binding and exclusive ownership

Unforgeability is about signatures that verify under the honest signer's key. It says nothing about
keys that the adversary chooses. Cremers, Düzlü, Fiedler, Fischlin and Janson ("BUFFing signature
schemes beyond unforgeability and the case of post-quantum signatures", IEEE S&P 2021) name the
properties that protocols rely on in practice. This file defines three of them as games for an
arbitrary scheme `sigAlg : SignatureAlg (OracleComp spec) M PK SK S`, with advantages under a
`ProbCompRuntime`.

* **Message binding (MBS).** No adversary can output a public key of its choice (possibly
  malformed) and one signature that verifies on two different messages.
* **Strong conservative exclusive ownership (S-CEO).** Given an honest public key and a signing
  oracle, no adversary can output a different public key under which a pair the oracle returned
  verifies.
* **Strong destructive exclusive ownership (S-DEO).** The same, for a signature the oracle returned
  on one message, verified on another message under a different key.

"Strong" means that the adversary queries the signing oracle adaptively and outputs only a public
key, with no secret key for it. The declaration names leave the word out.

## Main definitions

* `SignatureAlg.messageBindingExperiment`, `SignatureAlg.messageBindingAdvantage`.
* `SignatureAlg.conservativeExclusiveOwnershipExperiment`,
  `SignatureAlg.conservativeExclusiveOwnershipAdvantage`.
* `SignatureAlg.destructiveExclusiveOwnershipExperiment`,
  `SignatureAlg.destructiveExclusiveOwnershipAdvantage`.
-/

public section

universe u

open OracleComp OracleSpec ENNReal

namespace SignatureAlg

variable {ι : Type u} {spec : OracleSpec ι} {M PK SK S : Type}

/-- A message-binding adversary: using the ambient oracles, it outputs a public key of its
choice, two messages and a signature. -/
structure MessageBindingAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Output a public key, two messages and one signature. -/
  main : OracleComp spec (PK × M × M × S)

open scoped Classical in
/-- The message-binding experiment: the adversary wins when its two messages differ and its
signature verifies on both under its public key. -/
@[expose]
noncomputable def messageBindingExperiment {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : MessageBindingAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, m, m', σ) ← adv.main
  let b ← sigAlg.verify pk m σ
  let b' ← sigAlg.verify pk m' σ
  return decide (m ≠ m') && b && b'

/-- The probability that `messageBindingExperiment adv` returns `true` under `runtime`. -/
@[expose]
noncomputable def messageBindingAdvantage {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : MessageBindingAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (messageBindingExperiment adv) {true}

/-- An exclusive-ownership adversary: given the honest public key, with the ambient oracles and a
signing oracle, it outputs a public key, a message and a signature. -/
structure ExclusiveOwnershipAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Given the honest public key, output a public key, a message and a signature. -/
  main (pk : PK) : OracleComp (spec + (M →ₒ S)) (PK × M × S)

open scoped Classical in
/-- The S-CEO experiment. The adversary wins when its public key differs from the honest one,
`(m, σ)` came from the signing oracle, and `σ` verifies on `m` under its key. -/
@[expose]
noncomputable def conservativeExclusiveOwnershipExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : ExclusiveOwnershipAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((pk', m, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← sigAlg.verify pk' m σ
  return decide (pk' ≠ pk) && signingLogContains log m σ && verified

/-- The probability that `conservativeExclusiveOwnershipExperiment adv` returns `true` under
`runtime`. -/
@[expose]
noncomputable def conservativeExclusiveOwnershipAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ExclusiveOwnershipAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (conservativeExclusiveOwnershipExperiment adv) {true}

open scoped Classical in
/-- The S-DEO experiment. The adversary wins when its public key differs from the honest one,
the signing oracle returned `σ` on another message, and `σ` verifies on `m` under its key. -/
@[expose]
noncomputable def destructiveExclusiveOwnershipExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : ExclusiveOwnershipAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((pk', m, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← sigAlg.verify pk' m σ
  return decide (pk' ≠ pk) && log.any (fun e => decide (e.1 ≠ m ∧ (e.2 : S) = σ)) && verified

/-- The probability that `destructiveExclusiveOwnershipExperiment adv` returns `true` under
`runtime`. -/
@[expose]
noncomputable def destructiveExclusiveOwnershipAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ExclusiveOwnershipAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (destructiveExclusiveOwnershipExperiment adv) {true}

end SignatureAlg
