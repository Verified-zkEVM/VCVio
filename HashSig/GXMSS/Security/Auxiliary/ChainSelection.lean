/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Data.Fintype.Prod

/-!
# The guesses of the chain reduction

The chain reductions of generalized XMSS guess one hash evaluation of the chains of key
generation: an epoch, a chain label and a position. `GXMSS.Reductions.Guess h w v` is the type of
these guesses, the domain of the chain tweaks, with `2 ^ h * v * (2 ^ w - 1)` elements
(`GXMSS.Reductions.card_guess`).
-/

public section

namespace GXMSS.Reductions

/-- A guess `(e, i, j)` names the step at position `j` of the chain of epoch `e` and label `i`,
hashed under the chain tweak `(e, i, j)`. -/
abbrev Guess (h w v : ℕ) := Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)

variable {h w v : ℕ}

/-- The epoch of a guess. -/
abbrev Guess.epoch (guess : Guess h w v) : Fin (2 ^ h) := guess.1

/-- The chain label of a guess. -/
abbrev Guess.chain (guess : Guess h w v) : Fin v := guess.2.1

/-- The position of the guessed step on its chain. -/
abbrev Guess.position (guess : Guess h w v) : Fin (2 ^ w - 1) := guess.2.2

/-- There is one guess for each step of each chain of each epoch. -/
theorem card_guess (h w v : ℕ) :
    Fintype.card (Guess h w v) = 2 ^ h * v * (2 ^ w - 1) := by
  simp [Guess, Fintype.card_prod, Nat.mul_assoc]

end GXMSS.Reductions
