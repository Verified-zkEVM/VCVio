/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.AsymmEncAlg.Defs
public import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Pseudorandom ciphertexts of uniform messages (PR-CPA)

This file defines the PR-CPA notion of an explicit-coins public-key encryption scheme. Its
advantage measures how well a distinguisher tells an honest encryption of a uniform message under
fresh uniform coins from the output of a simulator `sim : ProbComp C`. The simulator sees neither
the public key nor the message. The distinguisher receives the public key, the message and the
ciphertext.

A small advantage says that the ciphertexts carry no information about the public key. This is
the step used to prove that a KEM built from the scheme hides which public key a ciphertext was
made for.

## Main definitions

* `AsymmEncAlg.ExplicitCoins.PR_CPA_Adversary`: a distinguisher on a public key, a message and a
  ciphertext.
* `AsymmEncAlg.ExplicitCoins.PR_CPA_RealExperiment`: the distinguisher sees an honest encryption
  of a uniform message under uniform coins.
* `AsymmEncAlg.ExplicitCoins.PR_CPA_IdealExperiment`: the distinguisher sees a ciphertext drawn
  by the simulator.
* `AsymmEncAlg.ExplicitCoins.PR_CPA_Advantage`: the Boolean distance (`Measure.boolDist`) of the
  two experiments.
-/

public section

open OracleComp ENNReal

namespace AsymmEncAlg.ExplicitCoins

variable {M PK SK R C : Type} (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-- A PR-CPA distinguisher against `_pke`: given a public key, a message and a ciphertext, guess
whether the ciphertext is an honest encryption of the message or a simulated one. -/
abbrev PR_CPA_Adversary (_pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) :=
  PK → M → C → ProbComp Bool

/-- The real PR-CPA experiment: generate a key pair, draw a uniform message and uniform coins, and
run the distinguisher on the public key, the message and its encryption. -/
@[expose]
def PR_CPA_RealExperiment [SampleableType M] [SampleableType R]
    (D : pke.PR_CPA_Adversary) : ProbComp Bool := do
  let (pk, _) ← pke.keygen
  let m ← $ᵗ M
  let r ← $ᵗ R
  D pk m (pke.encrypt pk m r)

/-- The ideal PR-CPA experiment for the simulator `sim`. Generate a key pair, draw a uniform
message, and draw a ciphertext from `sim`, which sees neither. Then run the distinguisher on the
public key, the message and that ciphertext. -/
@[expose]
def PR_CPA_IdealExperiment [SampleableType M] (sim : ProbComp C)
    (D : pke.PR_CPA_Adversary) : ProbComp Bool := do
  let (pk, _) ← pke.keygen
  let m ← $ᵗ M
  let c ← sim
  D pk m c

/-- The PR-CPA advantage of `D` for the simulator `sim`: the distance between the probabilities
that `D` answers `true` in the real and in the ideal experiment. -/
@[expose]
noncomputable def PR_CPA_Advantage [SampleableType M] [SampleableType R] (sim : ProbComp C)
    (D : pke.PR_CPA_Adversary) : ℝ≥0∞ :=
  (𝒟[pke.PR_CPA_RealExperiment D]).boolDist 𝒟[pke.PR_CPA_IdealExperiment sim D]

end AsymmEncAlg.ExplicitCoins

end
