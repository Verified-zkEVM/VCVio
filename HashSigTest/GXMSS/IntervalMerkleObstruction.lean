/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleCollision

/-!
# The Merkle obstruction bound through public imports

The bound, instantiated at `v = 0` through public imports only.
-/

public section
namespace GXMSS.MerkleObstructionProbe
open GXMSS.IntervalMerkle GXMSS.Interval GXMSS.Interval.Unforgeability GXMSS.Reductions
open SyncSignatureAlg OracleSpec TweakableHash

/-- The bound needs no chain: it holds for a hash instance with `v = 0`, where the key has no
chain step and the targets are the nodes of the tree. -/
theorem bound_zero_chains {PP T X H M R : Type} {h w : ℕ}
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq X] [DecidableEq H] [DecidableEq M]
    [DecidableEq (GXMSS.Signature R H h 0)]
    (P : HashInstance PP T X H h w 0)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) 0 (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h 0)) :
    Pr{let p ← (Interval.intervalScheme P enc K I).interactionWithSecretKey A}[
        merkleObstructionEvent P enc K I p.1 p.2 = true] ≤
      SM_DT_TCR_Advantage (merkleTargetCollisionAdversary P enc K I A) :=
  prEvent_merkleObstructionEvent_le_advantage P enc K I A

end GXMSS.MerkleObstructionProbe
