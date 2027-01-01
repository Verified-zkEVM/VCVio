/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

/-!
# Vector maps, insertion and decomposition

Mapping a function over a vector commutes with inserting an element, taking the head
of a nonempty vector and taking the tail.
-/

public section

namespace Vector

variable {α β : Type*} {n : ℕ}

theorem map_insertIdx (f : α → β) (xs : Vector α n) (i : ℕ) (x : α) (h : i ≤ n) :
    (xs.insertIdx i x h).map f = (xs.map f).insertIdx i (f x) h := by
  ext j hj
  grind

theorem map_head (f : α → β) (xs : Vector α (n + 1)) : f xs.head = (xs.map f).head := by
  simp [Vector.head]

theorem map_tail (f : α → β) (xs : Vector α n) : xs.tail.map f = (xs.map f).tail := by
  ext j hj
  simp

end Vector
