/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.CryptoFoundations.MerkleTree.Verify

/-!
# Inputs and an honest run of the Merkle verifier

The encoded opening has the binary length of the leaf index and a constant multiple of `n` bits
for each digest of the path, the leaf and the root. The polynomial of
`PerfectMerkleTree.verifyProg_isOraclePPTOn` is therefore a polynomial in the tree height, the
digest width and the bits of the index. The size equation fails if the index is encoded in unary,
which makes the input exponential in the tree height.

The second example runs the lowered verifier against the codec's word oracle for a deterministic
hash. It accepts the honest opening of every leaf at every height. It fails if lowering along the
codec stops preserving the verifier's behaviour, or if the verifier stops agreeing with `climb`.
-/

public section

namespace VCVioFrontierTest.MerkleVerify

open Cslib Cslib.Probability PFunctor PerfectMerkleTree Turing.MultiTapeTM

-- The leaf index costs twice its bits, and every digest about `2 * n` bits.
example (n : ℕ) (opening : Opening n) :
    (encOpening n opening).length =
      2 * opening.1.bits.length + (4 * opening.2.2.1.length + 3) * n +
        2 * opening.2.2.1.length + 3 := by
  obtain ⟨idx, leaf, path, root⟩ := opening
  have hpath : (encList (encBitString n) path).length = path.length * (2 * n + 1) := by
    induction path with
    | nil => simp only [encList_nil, List.length_nil, zero_mul]
    | cons digest path ih =>
        simp only [encList_cons, List.length_append, length_delimit, encBitString_apply,
          List.length_ofFn, ih, List.length_cons]
        ring
  simp only [length_encProd, encNat_apply, encBitString_apply, List.length_ofFn, hpath]
  ring

-- Against the word oracle of an honest deterministic hash, the lowered verifier accepts the
-- honest opening and leaves the state unchanged.
example (n : ℕ) (hash : NodeQuery n → BitString n) (leaf : ℕ → BitString n) (idx z : ℕ)
    {State : Type} (s : State) :
    ProbOracleComp.runWith ((nodeCodec n).functionOracle fun query =>
        (pure (hash query) : StateT State PMF (BitString n)))
      ((verifyProg n (idx, leaf idx, authPath leaf (fun h i l r => hash (h, i, l, r)) idx z,
        merkleRoot leaf (fun h i l r => hash (h, i, l, r)) z (idx / 2 ^ z))).mapLens
          (nodeLens n) : FunctionOracleComp Unit Bool) s =
      PMF.pure (true, s) := by
  rw [runWith_wordOracle_verifyProg, runWith_verifyProg_pure, climb_authPath, beq_self_eq_true]

end VCVioFrontierTest.MerkleVerify
