/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.AddressBounds
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Correspondence
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Programming
public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay

/-!
# Fixed data for the canonical SHAKE-128s table

The setup contains the two seeds outside the canonical graph and the full graph table.
The programmed cache answers each canonical input with its 30-byte response.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph

/-- The secret randomizer seed, public seed and canonical graph table. -/
structure Setup where
  /-- The key for `PRF_msg`. -/
  prf : Digest
  /-- The seed used in structural and message digest inputs. -/
  publicSeed : Digest
  /-- The short graph cells and the remaining bytes of each structural answer. -/
  table : Cells × Padding

namespace Setup

/-- The structural secret seed is a coordinate of the graph table. -/
@[expose] def secretSeed (setup : Setup) : Digest := setup.table.1 .secretSeed

/-- The cache of all canonical inputs and their full responses. -/
@[expose] noncomputable def warm (setup : Setup) : QueryCache HashSpec :=
  Programming.cacheFrom setup.publicSeed setup.table.1 (fullOutput setup.table.1 setup.table.2)
    Programming.order ∅

/-- The public seed and top hypertree root. -/
@[expose] def pk (setup : Setup) : PublicKey :=
  ⟨setup.publicSeed, setup.table.1 (.structural topRoot)⟩

/-- The two secret seeds together with the public key. -/
@[expose] def sk (setup : Setup) : SecretKey := ⟨setup.secretSeed, setup.prf, setup.pk⟩

/-- The seeds differ, and the public key separates message digests from structural inputs. -/
@[expose] def Good (setup : Setup) : Prop :=
  setup.prf ≠ setup.publicSeed ∧ ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)

/-- The warm cache answers a canonical input with its structural node's full response. -/
theorem warm_lookup (setup : Setup) (parent : StructuralNode) :
    setup.warm (canonicalInput setup.publicSeed setup.table.1 parent) =
      some (fullOutput setup.table.1 setup.table.2 parent) := by
  rw [warm, Programming.cacheFrom_lookup, ite_eq_left (Programming.mem_order parent)]

/-- Every populated address in the warm cache is a canonical input. -/
theorem canonical_of_warm (setup : Setup) (input : Bytes) (h : setup.warm input ≠ none) :
    ∃ parent : StructuralNode, input = canonicalInput setup.publicSeed setup.table.1 parent :=
  Programming.cacheFrom_empty_canonical _ _ _ _ _ h

/-- Replaying the warm cache computes the sampled graph cells. -/
theorem value_replay_warm (setup : Setup) :
    value (CacheReplay.replayQuery setup.warm) setup.secretSeed setup.publicSeed =
      setup.table.1 := by
  apply value_unique
  · rfl
  · intro parent
    have h := CacheReplay.hash_replayQuery setup.warm _ _ (setup.warm_lookup parent)
    simp only [Hashing.shortHash, h, bind, pure]
    exact truncate_fullOutput setup.table.1 setup.table.2 parent

/-- The warm cache leaves the message-digest input outside the structural table. -/
theorem warm_messageInput (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (randomizer : Digest) (frame : Bytes) :
    setup.warm (Hashing.messageInput randomizer setup.pk frame) = none := by
  by_contra h
  obtain ⟨parent, hparent⟩ := setup.canonical_of_warm _ h
  rw [canonicalInput] at hparent
  exact HashSeparation.message_tweakable_ne (randomizer := randomizer) (pk := setup.pk)
    (message := frame) (seed := setup.publicSeed) separated (withinBounds_structural parent)
    hparent

end Setup

/-- The total table extends the canonical cache by using the base table off its domain. -/
@[expose] noncomputable def full (setup : Setup) (base : Bytes → HashOutput)
    (input : Bytes) : HashOutput :=
  (setup.warm input).getD (base input)

end SLHDSA.SHAKE128s.CanonicalOverlay
