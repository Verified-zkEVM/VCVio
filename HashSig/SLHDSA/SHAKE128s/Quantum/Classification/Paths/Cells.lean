/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Evaluation

/-!
# Canonical cells under replay

Applying the canonical evaluation equation to a fixed cache identifies each
honest parent with the hash of the bytes of its children.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalCells

open CanonicalGraph

/-- **The honest cell of a node is the tweakable hash of its children's bytes**, read under
the instance that answers from a finished cache. -/
theorem parentCell_tweakable (cache : QueryCache HashSpec) (secretSeed publicSeed : Digest)
    (parent : StructuralNode) :
    value (CacheReplay.replayQuery cache) secretSeed publicSeed
        (.structural parent) =
      @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed parent.address
        (childBytes (value (CacheReplay.replayQuery cache) secretSeed publicSeed)
          parent.children) :=
  @value_equation (CacheReplay.replayQuery cache) secretSeed publicSeed parent

end SLHDSA.SHAKE128s.CanonicalCells
