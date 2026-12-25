/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.CryptoFoundations.MerkleTree.SaltedCommit
import VCVioFrontier.OracleComp.Measure
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# Satisfiable hypotheses and the output size of the salted tree machine

The first section instantiates every hypothesis of `SaltedMerkle.buildProg_isPPTOn_cachedSampler`
and `SaltedMerkle.rom_evalDist_commitTree` at once. Messages, salts and oracle queries are bit
words, a leaf query and a node query are tagged pairs, every request word is valid, and a fresh
reply is cslib-frontier's fair-word sampler `Cslib.BitString.sampleList n`. Its examples fail if
either theorem comes to assume something that an honest query encoding and the fair-bit sampler do
not give.

The second section gives the encoded length of a tree on the perfect skeleton of depth `d`:
`(2 * n + 1) * 3 ^ d - (n + 1)` bits, polynomial in the number of leaves but not in `d`, which is
why each certificate is stated for one depth. It fails if the tree encoding changes size.
-/

public section

namespace VCVioFrontierTest.MerkleSaltedCommit

open Cslib Cslib.Probability PFunctor Turing.MultiTapeTM BinaryTree MerkleTreeHashing OracleComp
open OracleSpec SaltedMerkle

/-! ## An honest instance of the hypotheses -/

/-- Leaf queries and node queries as tagged pairs of words. -/
@[expose] noncomputable def wordEnc (n : ℕ) :
    QueryEncoding (List Bool) Unit Unit (List Bool × List Bool) (BitString n) where
  leaf _ p := false :: encProd encBits encBits p
  node _ p := true :: encProd (encBitString n) (encBitString n) p
  leaf_injective _ _ _ h := (encProd encBits encBits).injective (List.cons_injective h)
  node_injective _ _ _ h :=
    (encProd (encBitString n) (encBitString n)).injective (List.cons_injective h)

theorem wordEnc_leaf_polyTime (n : ℕ) :
    ComputableInPolyTime ((wordEnc n).leaf ()) (encProd encBits encBits) encBits := by
  unfold wordEnc
  polytime

theorem wordEnc_node_polyTime (n : ℕ) :
    ComputableInPolyTime ((wordEnc n).node ()) (encProd (encBitString n) (encBitString n))
      encBits := by
  unfold wordEnc
  polytime

/-- The first `n` bits of a fair `n`-bit word are a uniform `n`-bit string. -/
theorem sampleList_law (n : ℕ) :
    (fun w => BitString.ofList n (w.take n)) <$>
        (BitString.sampleList n : _root_.ProbComp (List Bool)) =ᵈ
      ($ᵗ (BitString n) : _root_.ProbComp (BitString n)) := by
  let _ : MeasurableSpace (BitString n) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [VCVioFrontier.evalDist_eq_toMeasure, VCVioFrontier.evalDist_eq_toMeasure,
    VCVioFrontier.eval_uniformSample]
  congr 1
  rw [Cslib.ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  have hid : ((fun w => BitString.ofList n (w.take n)) ∘ List.ofFn :
      BitString n → BitString n) = id := by
    funext b
    simp only [Function.comp_apply, List.take_of_length_le (List.length_ofFn).le,
      BitString.ofList_ofFn, id_eq]
  rw [hid, PMF.map_id]

-- With the fair-word sampler, the salted tree builder is one strict PPT machine at each depth.
example (n d : ℕ) :
    IsPPTOn (encTreeInput encBits encBits d)
      (encProd (encFullData n (Skeleton.perfect d)) (encMemoCache encBits encBits)) fun input =>
        (Cslib.ProbOracleComp.runState
          ((buildProg n (wordEnc n) d input).mapLens (digestLens n encBits) :
            FunctionOracleComp Unit _)
          fun request => cachedSamplerOracle (fun _ => true) (BitString.sampleList n)
            request.2).run [] :=
  buildProg_isPPTOn_cachedSampler encBits encBits encBits (wordEnc n) d
    (wordEnc_leaf_polyTime n) (wordEnc_node_polyTime n) _ _ (.const true)
    (isPPTOn_sampleList.preprocess (ComputableInPolyTime.const n))

-- The same machine's output, read as a commitment, has the random-oracle law of `commitTree`.
example (n d : ℕ) [MeasurableSpace (BitString n × Td (BitString n) (List Bool) d)]
    (msg γ : Fin (2 ^ d) → List Bool) :
    (ProbCompRuntime.rom (List Bool →ₒ BitString n)).evalDist
        (liftComp (commitTree (wordEnc n) d msg γ) (_root_.unifSpec + (List Bool →ₒ BitString n))) =
      𝒟[(fun result => (result.1.getRootValue, (fun i => some (γ i), result.1.map some))) <$>
        ((Cslib.ProbOracleComp.runState
          ((buildProg n (wordEnc n) d (msg, γ)).mapLens (digestLens n encBits) :
            FunctionOracleComp Unit _)
          fun request => cachedSamplerOracle (fun _ => true) (BitString.sampleList n)
            request.2).run [] :
            _root_.ProbComp (FullData (BitString n) (Skeleton.perfect d) ×
              List (List Bool × List Bool)))] :=
  rom_evalDist_commitTree encBits (wordEnc n) d (fun _ => true) (fun _ => rfl) _
    (sampleList_law n) msg γ

/-! ## The size of the output -/

-- An encoded tree of depth `d` with `n`-bit labels has `(2 * n + 1) * 3 ^ d - (n + 1)` bits.
example (n d : ℕ) : fullDataLength n (Skeleton.perfect d) + n + 1 = (2 * n + 1) * 3 ^ d := by
  induction d with
  | zero => simp only [Skeleton.perfect_zero, fullDataLength, pow_zero]; omega
  | succ d ih => rw [Skeleton.perfect_succ, fullDataLength, pow_succ]; nlinarith

end VCVioFrontierTest.MerkleSaltedCommit
