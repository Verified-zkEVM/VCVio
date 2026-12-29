/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Climb

/-!
# Verifying a natural-number-indexed opening relative to its hash

`verifyM nodeHash idx node auth root` checks an opening of the leaf at index `idx`. It climbs from
the leaf value `node` along the authentication path `auth`, making one call of `nodeHash` per
level, and compares the result with `root`. The monad is a parameter. The same program runs
against a hash oracle, against a deterministic hash, or as a free program whose calls a machine
answers.

* `climbM_eq_foldlM` writes the climb as a left fold over the path. The fold's state is the level
  and the value climbed so far, and each step (`climbStepM`) makes one hash call, so loop rules
  over lists apply to it.
* `climbM_pure` and `verifyM_pure` evaluate the program against a deterministic hash: it returns
  the pure `climb` and its comparison with the root.
* `verifyM_authPath` verifies the honest path of a leaf against the root of the honest tree.
-/

public section

namespace PerfectMerkleTree

variable {Y : Type} {m : Type → Type*} [Monad m]

/-- Verify an opening relative to `nodeHash`: climb from `node` at leaf `idx` along `auth`, then
compare the result with `root`. -/
@[expose]
def verifyM [DecidableEq Y] (nodeHash : ℕ → ℕ → Y → Y → m Y) (idx : ℕ) (node : Y)
    (auth : List Y) (root : Y) : m Bool :=
  (· == root) <$> climbM nodeHash idx node auth

/-- One level of the climb from the state `(level, value)`: hash `value` with the sibling `a` at
height `level + 1` and index `idx / 2 ^ (level + 1)`, ordered by the parity of
`idx / 2 ^ level`, and move to the next level. -/
@[expose]
def climbStepM (nodeHash : ℕ → ℕ → Y → Y → m Y) (idx : ℕ) (state : ℕ × Y) (a : Y) :
    m (ℕ × Y) :=
  (state.1 + 1, ·) <$>
    if idx / 2 ^ state.1 % 2 = 0 then
      nodeHash (state.1 + 1) (idx / 2 ^ (state.1 + 1)) state.2 a
    else nodeHash (state.1 + 1) (idx / 2 ^ (state.1 + 1)) a state.2

variable [LawfulMonad m]

/-- Folding `climbStepM` over a path from level zero returns the length of the path with the
climbed value. -/
theorem foldlM_climbStepM (nodeHash : ℕ → ℕ → Y → Y → m Y) (idx : ℕ) (node : Y)
    (auth : List Y) :
    auth.foldlM (climbStepM nodeHash idx) (0, node) =
      (auth.length, ·) <$> climbM nodeHash idx node auth := by
  induction auth using List.reverseRecOn with
  | nil => simp
  | append_singleton auth a ih =>
      rw [List.foldlM_append, ih, climbM_concat]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_map_left, map_bind, bind_pure,
        climbStepM, List.length_append, List.length_singleton]

/-- The climb is the left fold of `climbStepM` over the path, from level zero. -/
theorem climbM_eq_foldlM (nodeHash : ℕ → ℕ → Y → Y → m Y) (idx : ℕ) (node : Y)
    (auth : List Y) :
    climbM nodeHash idx node auth =
      Prod.snd <$> auth.foldlM (climbStepM nodeHash idx) (0, node) := by
  rw [foldlM_climbStepM, Functor.map_map]
  exact (id_map _).symm

/-- Against a deterministic hash, the climb returns the pure `climb`. -/
theorem climbM_pure (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y) :
    climbM (m := m) (fun h i l r => pure (nodeHash h i l r)) idx node auth =
      pure (climb nodeHash idx node auth) := by
  induction auth using List.reverseRecOn with
  | nil => rfl
  | append_singleton auth a ih =>
      rw [climbM_concat, ih, pure_bind, climb_concat]
      split <;> rfl

/-- Against a deterministic hash, verification returns the comparison of the pure `climb` with
the root. -/
theorem verifyM_pure [DecidableEq Y] (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y)
    (auth : List Y) (root : Y) :
    verifyM (m := m) (fun h i l r => pure (nodeHash h i l r)) idx node auth root =
      pure (climb nodeHash idx node auth == root) := by
  rw [verifyM, climbM_pure, map_pure]

/-- The honest authentication path of leaf `idx` verifies the honest leaf value against the root
of the height-`z` honest subtree above it. -/
theorem verifyM_authPath [DecidableEq Y] (leaf : ℕ → Y) (nodeHash : ℕ → ℕ → Y → Y → Y)
    (idx z : ℕ) :
    verifyM (m := m) (fun h i l r => pure (nodeHash h i l r)) idx (leaf idx)
        (authPath leaf nodeHash idx z) (merkleRoot leaf nodeHash z (idx / 2 ^ z)) =
      pure true := by
  rw [verifyM_pure, climb_authPath, beq_self_eq_true]

end PerfectMerkleTree
