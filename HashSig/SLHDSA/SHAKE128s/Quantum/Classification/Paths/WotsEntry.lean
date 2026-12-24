/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay

/-!
# WOTS chain queries during replay

Every addressed step queries the hash on the chain value produced by the
preceding steps. The proof follows the verifier chain under the replay cache.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.WotsEntry

open CacheReplay

/-- **Every step of a chain consults its input at the chain's own partial value.** -/
theorem queriesUnder_chain (cache : QueryCache HashSpec) (publicSeed : Digest)
    (address : Address) :
    ∀ (steps offset start : Nat) (value : Digest), offset < steps →
      QueriesUnder cache
        (SLHDSA.SHAKE128s.Wots.chain (m := OracleComp HashSpec) publicSeed address start steps
          value)
        (Hashing.tweakableInput publicSeed
          { address with hashOrIndex := BitVec.ofNat 32 (start + offset) }
          (bytesBE n (@SLHDSA.SHAKE128s.Wots.chain Id _ (replayQuery cache) publicSeed address
            start offset value))) := by
  intro steps
  induction steps with
  | zero => intro offset _ _ hoffset; exact absurd hoffset (by omega)
  | succ remaining ih =>
    intro offset start value hoffset
    rw [Wots.chain_succ]
    cases offset with
    | zero =>
      simp only [Nat.add_zero, Wots.chain_zero]
      exact queriesUnder_tweakable cache publicSeed
        { address with hashOrIndex := BitVec.ofNat 32 start } (bytesBE n value) _
    | succ offset =>
      rw [@Wots.chain_succ Id _ (replayQuery cache)]
      refine queriesUnder_bind_right cache _ _ _ ?_
      rw [show start + (offset + 1) = start + 1 + offset by omega]
      exact ih offset (start + 1) _ (by omega)

end SLHDSA.SHAKE128s.WotsEntry
