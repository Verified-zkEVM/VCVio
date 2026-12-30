/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Buff

/-!
# Message binding and exclusive ownership on toy schemes

Three deterministic schemes separate the three games of `SignatureAlg/Buff.lean`. In all of them the
honest key is `false` and the signature is the message.

* `lax` accepts everything, and loses all three games.
* `recording` ignores the public key and checks the message, and loses only S-CEO.
* `keyed` accepts everything, but only under the key `false`. It loses only message binding.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace VCVioTest.SignatureAlgBuff

/-- Verification accepts everything. -/
@[expose] def lax : SignatureAlg ProbComp Bool Bool Unit Bool where
  keygen := pure (false, ())
  sign _ _ m := pure m
  verify _ _ _ := pure true

/-- Verification ignores the public key and compares the signature with the message. -/
@[expose] def recording : SignatureAlg ProbComp Bool Bool Unit Bool where
  keygen := pure (false, ())
  sign _ _ m := pure m
  verify _ m σ := pure (σ == m)

/-- Verification accepts everything under the honest key `false`, and nothing under `true`. -/
@[expose] def keyed : SignatureAlg ProbComp Bool Bool Unit Bool where
  keygen := pure (false, ())
  sign _ _ m := pure m
  verify pk _ _ := pure (!pk)

/-- Open the signature `false` under the key `false` to the messages `m` and `m'`. -/
@[expose] def openAt (alg : SignatureAlg ProbComp Bool Bool Unit Bool) (m m' : Bool) :
    MessageBindingAdversary alg := ⟨pure (false, m, m', false)⟩

/-- Ask for a signature on `false`, and claim `f` of it for `m` under the key `pk'`. -/
@[expose] def claim (alg : SignatureAlg ProbComp Bool Bool Unit Bool) (pk' m : Bool)
    (f : Bool → Bool := id) : ExclusiveOwnershipAdversary alg where
  main _ := do
    let σ ← (unifSpec + (Bool →ₒ Bool)).query (.inr false)
    return (pk', m, f σ)

-- Message binding: the two messages must differ, and both verifications count. `recording` accepts
-- `false` on the message `false` only, so each order of the messages tests one verification.
example : 𝒟[messageBindingExperiment (openAt lax false true)] {true} = 1 ∧
    𝒟[messageBindingExperiment (openAt keyed false true)] {true} = 1 ∧
    𝒟[messageBindingExperiment (openAt lax false false)] {true} = 0 ∧
    𝒟[messageBindingExperiment (openAt recording false true)] {true} = 0 ∧
    𝒟[messageBindingExperiment (openAt recording true false)] {true} = 0 := by
  simp [messageBindingExperiment, openAt, lax, recording, keyed]

-- S-CEO: the pair the oracle returned must verify under the claimed key, which `keyed` prevents.
-- The honest key does not count, and neither does a pair the oracle did not return.
example : 𝒟[conservativeExclusiveOwnershipExperiment (claim recording true false)] {true} = 1 ∧
    𝒟[conservativeExclusiveOwnershipExperiment (claim keyed true false)] {true} = 0 ∧
    𝒟[conservativeExclusiveOwnershipExperiment (claim recording false false)] {true} = 0 ∧
    𝒟[conservativeExclusiveOwnershipExperiment (claim lax true true)] {true} = 0 := by
  simp [conservativeExclusiveOwnershipExperiment, claim, lax, recording, keyed,
    runWithSigningOracle, signingOracle, signingLogContains]

-- S-DEO: the signature must verify on another message. The message it was returned on, the honest
-- key and a signature the oracle did not return do not count.
example : 𝒟[destructiveExclusiveOwnershipExperiment (claim lax true true)] {true} = 1 ∧
    𝒟[destructiveExclusiveOwnershipExperiment (claim recording true true)] {true} = 0 ∧
    𝒟[destructiveExclusiveOwnershipExperiment (claim keyed true true)] {true} = 0 ∧
    𝒟[destructiveExclusiveOwnershipExperiment (claim lax true false)] {true} = 0 ∧
    𝒟[destructiveExclusiveOwnershipExperiment (claim lax false true)] {true} = 0 ∧
    𝒟[destructiveExclusiveOwnershipExperiment (claim lax true true not)] {true} = 0 := by
  simp [destructiveExclusiveOwnershipExperiment, claim, lax, recording, keyed,
    runWithSigningOracle, signingOracle]

end VCVioTest.SignatureAlgBuff
