/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.KeyRecovery

/-!
# Working-key recovery on a toy scheme

A deterministic scheme whose signature is the secret key itself separates a winning key-recovery
adversary (which queries one message and outputs another) from one that outputs the message it
queried (which scores zero).
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace VCVioTest.SignatureAlgKeyRecovery

/-- Toy scheme whose signature is the secret key itself, verified against the public key. -/
@[expose] def leaky : SignatureAlg ProbComp Bool Bool Bool Bool where
  keygen := pure (true, true)
  sign _ sk _ := pure sk
  verify pk _ σ := pure (σ == pk)

/-- Query the signing oracle on `false` to recover `sk`, then output `(target, sk)`. -/
@[expose] def recoverAndSign (target : Bool) : KeyRecoveryAdversary leaky where
  main _ := do
    let sk' ← (unifSpec + (Bool →ₒ Bool)).query (.inr false)
    return (target, sk')

-- Outputting a fresh message (`true`) wins with probability 1; outputting the queried message
-- (`false`) scores 0.
example : 𝒟[keyRecoveryExperiment (recoverAndSign true)] {true} = 1 ∧
    𝒟[keyRecoveryExperiment (recoverAndSign false)] {true} = 0 := by
  simp [keyRecoveryExperiment, recoverAndSign, leaky, runWithSigningOracle, signingOracle]

end VCVioTest.SignatureAlgKeyRecovery
