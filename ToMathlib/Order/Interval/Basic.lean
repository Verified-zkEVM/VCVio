/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Membership in nonempty intervals

Membership `a ∈ s` in a `NonemptyInterval α` is decidable when `≤` is decidable on `α`, and every
element of a bounded order lies in the top interval `⊤ = [⊥, ⊤]`.
-/

public section

namespace NonemptyInterval

variable {α : Type*}

/-- Membership in `s` is decided by comparing with its endpoints. -/
instance decidableMem [Preorder α] [DecidableLE α] (s : NonemptyInterval α) (a : α) :
    Decidable (a ∈ s) :=
  decidable_of_iff (s.fst ≤ a ∧ a ≤ s.snd) mem_def.symm

/-- Every element lies in the top interval. -/
@[simp] theorem mem_top [Preorder α] [BoundedOrder α] (a : α) :
    a ∈ (⊤ : NonemptyInterval α) :=
  ⟨bot_le, le_top⟩

end NonemptyInterval
