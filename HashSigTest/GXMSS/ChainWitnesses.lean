/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Auxiliary.ChainWitnesses
public import HashSig.GXMSS.Security.Auxiliary.ChainSelection
public import HashSigTest.GXMSS.MerkleWitnesses

/-!
# Collisions and preimages on chains

The hash of `GXMSS.MerkleWitnessProbe.witnessInstance` maps a value `x` at chain position `j` to
`x / 2 + j + 1`, so values that differ by one can merge. The examples run the two chain searches
on a merge, two chains that never merge, a preimage whose predecessor differs from the value, a
merge after the compared position, an empty search and a search ending at the compared position,
and apply the soundness and existence lemmas to them. They also count the guesses of the chain
reduction.
-/

public section

namespace GXMSS.ChainWitnessProbe

open GXMSS.MerkleWitnessProbe GXMSS.Reductions

/-- From position two, `8` and `9` both step to `7`: the search returns offset zero. -/
theorem aligned : (witnessInstance 3 3).findChainCollision () 5 0 2 3 8 9 = some 0 := by decide

/-- That offset is a collision of the hash under the chain tweak of position two. -/
example : (witnessInstance 3 3).thf.IsCollision ()
    ⟨(witnessInstance 3 3).chainTweak (5, 0, ⟨2, by decide⟩),
      (witnessInstance 3 3).digestInput 8, (witnessInstance 3 3).digestInput 9⟩ :=
  (witnessInstance 3 3).findChainCollision_hash_sound () 5 0 2 3 8 9 aligned

/-- The chains from `8` and `9` at position two agree after three steps, so the search succeeds. -/
example : ((witnessInstance 3 3).findChainCollision () 5 0 2 3 8 9).isSome :=
  (witnessInstance 3 3).findChainCollision_isSome () 5 0 2 3 8 9 (by decide) (by decide)

/-- From position zero, `0` runs through `1, 2, 4` and `8` through `5, 4, 5`: they never merge. -/
example : (witnessInstance 3 3).findChainCollision () 5 0 0 3 0 8 = none := by decide

/-- A search over no steps returns nothing. -/
example : (witnessInstance 3 3).findChainCollision () 5 0 2 0 8 9 = none := by decide

/-- From `2` at position zero the chain reaches `2` at position one and `3` at position two:
comparing with `3` at position two returns the predecessor `2`. -/
theorem cut_preimage :
    (witnessInstance 3 3).findChainCut () 5 0 0 2 3 3 2 = some (.inl 2) := by decide

/-- The predecessor hashes to `3` under the step at position one. -/
example : (witnessInstance 3 3).thf.eval ()
    ((witnessInstance 3 3).chainTweak (5, 0, ⟨1, by decide⟩))
    ((witnessInstance 3 3).digestInput 2) = 3 :=
  (witnessInstance 3 3).findChainCut_preimage_sound () 5 0 0 2 3 3 2 2 (by decide)
    ⟨1, by decide⟩ rfl cut_preimage

/-- With no steps after position two, the predecessor is still returned. -/
example : (witnessInstance 3 3).findChainCut () 5 0 0 2 2 3 2 = some (.inl 2) := by decide

/-- From `10` the chain reaches `5`, not `4`, at position two, and `4` and `5` both step to `5`:
the search returns offset zero after position two. -/
theorem cut_collision :
    (witnessInstance 3 3).findChainCut () 5 0 0 2 3 4 10 = some (.inr 0) := by decide

/-- That offset is a collision under the chain tweak of position two, of `4` and `5`. -/
example : (witnessInstance 3 3).thf.IsCollision ()
    ⟨(witnessInstance 3 3).chainTweak (5, 0, ⟨2, by decide⟩),
      (witnessInstance 3 3).digestInput 4, (witnessInstance 3 3).digestInput 5⟩ :=
  (witnessInstance 3 3).findChainCut_hash_sound () 5 0 0 2 3 4 10 cut_collision

/-- The chain from `2` at digit zero reaches `3` at digit two, so the chains from `3` at two and
from `2` at zero have the same endpoint and the search up to the last position succeeds. -/
example : ((witnessInstance 3 3).findChainCut () 5 0 0 2 7 3 2).isSome :=
  (witnessInstance 3 3).findChainCut_isSome_of_lt () 5 0 0 2 (by decide) 3 2 (by decide)

/-- A guess is its epoch, chain and position. -/
example (g : Guess 3 3 1) : (g.epoch, g.chain, g.position) = g := rfl

/-- Eight epochs, one chain and seven positions give 56 guesses. -/
example : Fintype.card (Guess 3 3 1) = 56 := by
  rw [card_guess]
  decide

/-- With no chains there are no guesses. -/
example : Fintype.card (Guess 3 3 0) = 0 := by
  rw [card_guess]
  decide

/-- With one value per digit there is no position. -/
example : Fintype.card (Guess 3 0 1) = 0 := by
  rw [card_guess]
  decide

end GXMSS.ChainWitnessProbe
