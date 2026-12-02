/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Data.Fintype.Prod

/-!
# The guesses of the chain reduction

The chain reductions of generalized XMSS guess an epoch, a chain label and a positive position on
the chain. `GXMSS.Reductions.Guess h w v` is the type of these guesses, with
`2 ^ h * v * (2 ^ w - 1)` elements (`GXMSS.Reductions.guess_cardinality`), one for each hash
evaluation of the chains of key generation.
-/

public section

namespace GXMSS.Reductions

/-- An epoch, a chain label and a positive position on the chain, numbered from zero. -/
abbrev Guess (h w v : ℕ) := Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)

/-- There is one guess for each positive step of each chain of each epoch. -/
theorem guess_cardinality (h w v : ℕ) :
    Fintype.card (Guess h w v) = 2 ^ h * v * (2 ^ w - 1) := by
  simp [Guess, Fintype.card_prod, Nat.mul_assoc]

end GXMSS.Reductions
