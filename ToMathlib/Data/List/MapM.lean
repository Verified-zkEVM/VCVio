/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.Forall2

/-!
# Entrywise success of an `Option`-valued function on a list

For `f : α → Option β`, `List.mapM_eq_some_iff_forall₂` says that `l.mapM f` succeeds with `vs`
exactly when `f` succeeds at every entry of `l` with the matching entry of `vs`. This file states
that entrywise success as the equation `l.map f = vs.map some`.
-/

public section

namespace List

variable {α β : Type*}

/-- `f` sends the entries of `l` to the matching entries of `vs` exactly when `l.map f` is
`vs.map some`. -/
theorem forall₂_apply_eq_some_iff {f : α → Option β} {l : List α} {vs : List β} :
    Forall₂ (fun a b ↦ f a = some b) l vs ↔ l.map f = vs.map some := by
  rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]

end List
