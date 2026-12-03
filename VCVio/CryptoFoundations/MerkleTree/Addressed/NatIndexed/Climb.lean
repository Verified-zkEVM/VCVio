/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Option

/-!
# Splitting a climb along a path

Pure forms of `climbM_concat` and `climbM_append`: a climb along `auth ++ [a]` is one more hash on
top of the climb along `auth`, and a climb along `auth₁ ++ auth₂` is the climb along `auth₁`
followed by a climb along `auth₂` in the tree above height `auth₁.length`.
-/

public section

namespace PerfectMerkleTree

universe v

variable {Y : Type v}

/-- A climb along `auth ++ [a]` is the climb along `auth` followed by one hash at height
`auth.length + 1` and index `idx / 2 ^ (auth.length + 1)`, with the climbed value and `a` ordered
by the parity of `idx / 2 ^ auth.length`. -/
theorem climb_concat (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y) (a : Y) :
    climb nodeHash idx node (auth ++ [a]) =
      if idx / 2 ^ auth.length % 2 = 0 then
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1)) (climb nodeHash idx node auth) a
      else
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1)) a
          (climb nodeHash idx node auth) := by
  have h := congrArg Id.run
    (climbM_concat (m := Id) (fun h i l r => pure (nodeHash h i l r)) idx node auth a)
  simp only [idRun_climbM, Id.run_bind, Id.run_pure] at h
  rw [h]
  split <;> rfl

/-- A climb along `auth₁ ++ auth₂` is the climb along `auth₁`, then a climb along `auth₂` from
index `idx / 2 ^ auth₁.length` with the heights of `nodeHash` shifted by `auth₁.length`. -/
theorem climb_append (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth₁ auth₂ : List Y) :
    climb nodeHash idx node (auth₁ ++ auth₂) =
      climb (fun h i => nodeHash (h + auth₁.length) i) (idx / 2 ^ auth₁.length)
        (climb nodeHash idx node auth₁) auth₂ := by
  have h := congrArg Id.run
    (climbM_append (m := Id) (fun h i l r => pure (nodeHash h i l r)) idx node auth₁ auth₂)
  simp only [idRun_climbM, Id.run_bind, Id.run_pure] at h
  exact h

/-- A climb along a path is the climb along its first `z` entries, then the climb along the
rest in the tree above height `z`. -/
theorem climb_eq_climb_drop_climb_take (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y)
    (auth : List Y) (z : ℕ) (hz : z ≤ auth.length) :
    climb nodeHash idx node auth =
      climb (fun h i => nodeHash (h + z) i) (idx / 2 ^ z)
        (climb nodeHash idx node (auth.take z)) (auth.drop z) := by
  have h := climb_append nodeHash idx node (auth.take z) (auth.drop z)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hz] at h
  exact h

end PerfectMerkleTree
