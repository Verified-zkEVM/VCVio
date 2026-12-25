/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.MultiUser.Basic

/-!
# Multi-user SUF-CMA on a toy scheme

A deterministic scheme whose signature is the message separates a cross-user forgery (which wins
with probability 1, and whose reduction for the forged user also wins with probability 1) from a
same-user replay and an out-of-range user index (both of which score 0).
-/

public section

open OracleComp OracleSpec SignatureAlg SignatureAlg.MultiUser

namespace VCVioTest.SignatureAlgMultiUser

/-- Toy deterministic scheme whose signature is the message itself. -/
@[expose] def trivialSig : SignatureAlg ProbComp Bool Unit Unit Bool where
  keygen := pure ((), ())
  sign _ _ m := pure m
  verify _ m σ := pure (σ == m)

/-- Query user `0` on `false`, then output a signature on `(targetUser, false)`. -/
@[expose] def forgeAt (targetUser : ℕ) : StrongUnforgeableAdversary (muAlg trivialSig 2) where
  main _ := do
    let _ ← (unifSpec + (ℕ × Bool →ₒ Option Bool)).query (.inr (0, false))
    return ((targetUser, false), some false)

-- Forging on user 1 wins with probability 1; replaying user 0 or targeting an out-of-range user
-- scores 0.
example : 𝒟[strongUnforgeableExperiment (forgeAt 1)] {true} = 1 ∧
    𝒟[strongUnforgeableExperiment (forgeAt 0)] {true} = 0 ∧
    𝒟[strongUnforgeableExperiment (forgeAt 2)] {true} = 0 := by
  simp [strongUnforgeableExperiment, forgeAt, muAlg, genKeys, trivialSig,
    runWithSigningOracle, signingOracle, signingLogContains]

-- The single-user reduction for user 1 wins with probability 1 on the cross-user forgery.
example : 𝒟[strongUnforgeableExperiment (reduce trivialSig 2 1 false (forgeAt 1))] {true} = 1 := by
  rw [experiment_reduce]
  simp [forgeAt, muAlg, genKeys, trivialSig, runWithSigningOracle, signingOracle,
    signingLogContains, projLog]

-- Direct consumer of the guessing bound on the toy scheme.
example : strongUnforgeableAdvantage ProbCompRuntime.probComp (forgeAt 1) ≤
    ∑ i ∈ Finset.range 2, strongUnforgeableAdvantage ProbCompRuntime.probComp
      (reduce trivialSig 2 i false (forgeAt 1)) :=
  mu_suf_le_sum trivialSig 2 false (forgeAt 1)

end VCVioTest.SignatureAlgMultiUser
