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
`x / 2 + j + 1`, so values that differ by one can merge. The examples run the two chain searches:
a merge, a preimage, a merge after the compared position, an empty search and a preimage at the
end of the search. They also count the guesses of the chain reduction.
-/

public section

namespace GXMSS.ChainFoundationProbe

open GXMSS.MerkleWitnessProbe GXMSS.Reductions

/-- From position two, `8` and `9` both step to `7`: the search returns offset zero. -/
theorem aligned : (witnessInstance 3 3).findChainCollision () 5 0 2 3 8 9 = some 0 := by decide

/-- That offset is a collision of the hash under the chain tweak of position two. -/
example : (witnessInstance 3 3).thf.IsCollision ()
    ⟨(witnessInstance 3 3).chainTweak (5, 0, ⟨2, by decide⟩),
      (witnessInstance 3 3).digestInput 8, (witnessInstance 3 3).digestInput 9⟩ :=
  (witnessInstance 3 3).findChainCollision_hash_sound () 5 0 2 3 8 9 (by decide) aligned

/-- From `6` at position zero the chain reaches `4` at position one and `4` at position two:
comparing with `4` at position two returns the preimage `4`. -/
theorem cut_preimage :
    (witnessInstance 3 3).findChainCut () 5 0 0 2 3 4 6 = some (.inl 4) := by decide

/-- From `10` the chain reaches `5`, not `4`, at position two, and `4` and `5` both step to `5`:
the search returns offset zero after position two. -/
theorem cut_collision :
    (witnessInstance 3 3).findChainCut () 5 0 0 2 3 4 10 = some (.inr 0) := by decide

/-- A search over no steps returns nothing. -/
theorem zero_span : (witnessInstance 3 3).findChainCollision () 5 0 2 0 8 9 = none := by decide

/-- With no steps after position two, the preimage is still returned. -/
theorem endpoint_cut :
    (witnessInstance 3 3).findChainCut () 5 0 0 2 2 4 6 = some (.inl 4) := by decide

/-- Eight epochs, one chain and seven positive positions give 56 guesses. -/
example : Fintype.card (Guess 3 3 1) = 56 := by
  rw [guess_cardinality]
  decide

/-- With no chains there are no guesses. -/
example : Fintype.card (Guess 3 3 0) = 0 := by
  rw [guess_cardinality]
  decide

/-- With one value per digit there is no positive position. -/
example : Fintype.card (Guess 3 0 1) = 0 := by
  rw [guess_cardinality]
  decide

end GXMSS.ChainFoundationProbe
