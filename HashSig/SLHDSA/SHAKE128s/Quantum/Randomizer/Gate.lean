/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Input
import HashSig.SLHDSA.SHAKE128s.Proof.FreshHitBound
import HashSig.SLHDSA.SHAKE128s.Proof.HashSeparation

/-!
# Randomizer inputs in the shared SHAKE table

The first block of a `PRF_msg` input determines its seed. Canonical graph inputs
use the public seed in that block. The shared table also gives a message-digest
input the form of a `PRF_msg` input with its randomizer as the leading seed.
-/

public section

open OracleComp OracleSpec ENNReal

namespace SLHDSA.SHAKE128s.RandomizerGate

open CanonicalGraph

open Classical in
/-- The first block of a `PRF_msg` input, with a default outside that format. -/
@[expose] noncomputable def prfGuess (input : Bytes) : Digest :=
  if hformat : ∃ (prf seed : Digest) (message : Bytes),
    input = Hashing.randomizerInput prf seed message then hformat.choose else default

/-- A `PRF_msg` input carries the seed used to form it. -/
theorem prfGuess_randomizerInput (prf seed : Digest) (message : Bytes) :
    prfGuess (Hashing.randomizerInput prf seed message) = prf := by
  classical
  have hformat : ∃ (candidate other : Digest) (payload : Bytes),
      Hashing.randomizerInput prf seed message =
        Hashing.randomizerInput candidate other payload := ⟨prf, seed, message, rfl⟩
  rw [prfGuess, dite_eq_left hformat]
  obtain ⟨other, payload, hspec⟩ := hformat.choose_spec
  exact (Hashing.randomizerInput_injective hspec).1.symm

/-- Distinct leading seeds separate a canonical graph input from a `PRF_msg` input. -/
theorem canonicalInput_ne_randomizerInput (publicSeed prfSeed seed : Digest) (cells : Cells)
    (parent : StructuralNode) (message : Bytes) (hne : prfSeed ≠ publicSeed) :
    canonicalInput publicSeed cells parent ≠ Hashing.randomizerInput prfSeed seed message :=
  fun hequal => HashSeparation.randomizer_tweakable_ne hne hequal.symm

/-- A digest input has the `PRF_msg` format at the seed equal to its own randomizer. -/
theorem messageInput_eq_randomizerInput (randomizer : Digest) (pk : PublicKey)
    (message : Bytes) :
    Hashing.messageInput randomizer pk message =
      Hashing.randomizerInput randomizer pk.seed (bytesBE n pk.root ++ message) := by
  simp only [Hashing.messageInput, Hashing.randomizerInput, List.append_assoc]

/-- A digest input in the `PRF_msg` slice has that slice's seed as its randomizer. -/
theorem messageInput_eq_randomizerInput_iff (randomizer prfSeed seed : Digest) (pk : PublicKey)
    (message payload : Bytes) :
    Hashing.messageInput randomizer pk message =
        Hashing.randomizerInput prfSeed seed payload →
      randomizer = prfSeed := by
  rw [messageInput_eq_randomizerInput]
  exact fun h => (Hashing.randomizerInput_injective h).1

/-- A fresh answer truncates to a fixed digest with probability `2 ^ -128`. -/
theorem prob_truncate_eq (target : Digest) :
    Pr{let answer ← ($ᵗ HashOutput : ProbComp HashOutput)}[Hashing.truncate answer = target] =
      1 / ((2 ^ 128 : Nat) : ℝ≥0∞) :=
  FreshHitBound.prob_truncate_eq target

end SLHDSA.SHAKE128s.RandomizerGate
