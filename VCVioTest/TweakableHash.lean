/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.TweakableHash

/-!
# Collisions of a tweakable hash

A hash on natural numbers that halves its input and adds the tweak. Two inputs that halve to the
same value collide, equal inputs do not, and neither do inputs with different halves. An
injective encoding carries a collision of encoded values over to the hash.
-/

public section

namespace VCVioTest.TweakableHashProbe

open TweakableHash

/-- Halve the input and add the tweak. -/
@[expose] def halving : TweakableHash Unit ℕ ℕ ℕ where
  seedGen := pure ()
  eval _ t x := x / 2 + t

/-- Two and three halve to one. -/
example : halving.IsCollision () ⟨5, 2, 3⟩ := by decide

/-- Equal inputs are no collision. -/
example : ¬ halving.IsCollision () ⟨5, 2, 2⟩ := by decide

/-- Two and four have different halves. -/
example : ¬ halving.IsCollision () ⟨5, 2, 4⟩ := by decide

/-- The values of `Fin 4` as natural numbers. -/
@[expose] def finToNat : Fin 4 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

/-- `0` and `1` in `Fin 4` are distinct and their values halve to zero. -/
example : halving.IsCollision () ⟨7, finToNat 0, finToNat 1⟩ :=
  halving.isCollision_of_embedding () 7 finToNat (by decide) (by decide)

end VCVioTest.TweakableHashProbe
