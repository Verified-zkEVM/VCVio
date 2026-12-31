/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.Codec

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Foundations.Data.BitString.List
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Verify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Merkle path verification as a strict oracle PPT program

`PerfectMerkleTree.verifyM` checks an opening of a natural-number-indexed Merkle tree relative to
its node hash. `PerfectMerkleTree.verifyProg n` is that verifier with digests of `n` bits, as a
free program over the typed hash interface. Each node hash is one call. Its query is the height and
index of the node with its two child digests (`NodeQuery`), and its reply is a digest. The whole
opening is the input: the leaf index, the leaf digest, the authentication path and the root. So one
program serves every tree height.

A codec presents the typed interface to cslib-frontier's word oracle (`nodeCodec`): a query is
sent as its encoding, and the first `n` bits of a word reply are read as the digest. Lowered along
its lens (`nodeLens`), the verifier is strict oracle PPT (`verifyProg_isOraclePPTOn`). The
certificate is a derivation over the typed interface under every answer, with no machine built by
hand. The climb is a left fold over the path (`climbM_eq_foldlM`) with one call per level, so
`IsPolyRealizableWithSilentOn.foldlM_multiTapePolyTime` applies over the call rule, and a final
comparison with the root follows by `IsPolyRealizableWithSilentOn.bindWith`. Typed digests have
`n` bits, so the state of the fold stays polynomial whatever the oracle answers.
`IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec` turns the derivation into the certificate.

Two corollaries say what the lowered program computes. Against the word oracle that the codec
presents for a typed oracle, it runs as the typed verifier (`runWith_wordOracle_verifyProg`).
Against a deterministic hash, the typed verifier returns the pure comparison of `climb` with the
root (`runWith_verifyProg_pure`).

The digest width `n` is fixed. The derivation never inspects digests, so the same proof serves every
width.
-/

public section

namespace PerfectMerkleTree

open Cslib Cslib.Probability PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation
open Turing.MultiTapeTM

variable (n : ℕ)

/-! ## The typed hash interface -/

/-- A node-hash query: the height and index of the node, and its two child digests. -/
abbrev NodeQuery : Type := ℕ × ℕ × BitString n × BitString n

/-- Every node-hash query replies with an `n`-bit digest. -/
abbrev NodeDigest (_ : NodeQuery n) : Type := BitString n

/-- An opening: the leaf index, the leaf digest, the authentication path and the root. -/
abbrev Opening : Type := ℕ × BitString n × List (BitString n) × BitString n

/-- Hash one node by one call of the typed interface. -/
@[expose]
def hashNode (height index : ℕ) (left right : BitString n) :
    ProbOracleComp (NodeDigest n) (BitString n) :=
  FreeM.lift (P := probOracle (NodeDigest n)) (Sum.inr (height, index, left, right))

/-- The verifier of an opening, over the typed hash interface. -/
@[expose]
def verifyProg (opening : Opening n) : ProbOracleComp (NodeDigest n) Bool :=
  verifyM (hashNode n) opening.1 opening.2.1 opening.2.2.1 opening.2.2.2

/-! ## Encodings and the codec -/

/-- Node-hash queries: the height in unary, the index in binary and the two digests as words. -/
abbrev encNodeQuery : NodeQuery n ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd (encBitString n) (encBitString n)))

/-- Openings: the leaf index in binary, then the leaf digest, the authentication path and the root
as words. -/
abbrev encOpening : Opening n ↪ List Bool :=
  encProd encNat (encProd (encBitString n) (encProd (encList (encBitString n)) (encBitString n)))

/-- The codec of the typed hash interface on the one word operation: a query is sent as its
encoding, and a digest is returned as its `n` bits. -/
@[expose]
noncomputable def nodeCodec : OracleCodec Unit (NodeQuery n) (NodeDigest n) where
  encodeQuery query := ((), encNodeQuery n query)
  decodeQuery request := Function.partialInv (encNodeQuery n) request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ query
    simp only [Prod.mk.injEq, true_and]
    exact (encNodeQuery n).injective.isPartialInv query word
  encodeReply _ := encBitString n

/-- The lens that lowers the typed hash interface to the word oracle: it reads the first `n` bits of
a word reply as the digest. -/
noncomputable abbrev nodeLens : Lens (probOracle (NodeDigest n)) (wordOracle Unit) :=
  Lens.ofCodec (nodeCodec n) (fun _ => n) fun _ => BitString.ofList n

/-! ## One level of the climb as one call -/

/-- The query of one level of the climb, from the leaf index, the state `(level, value)` and the
sibling: the parent's height and index, and the two children in order. -/
@[expose]
def climbQuery (idx : ℕ) (state : ℕ × BitString n) (sibling : BitString n) : NodeQuery n :=
  (state.1 + 1, idx / 2 ^ (state.1 + 1),
    if idx / 2 ^ state.1 % 2 = 0 then (state.2, sibling) else (sibling, state.2))

/-- The digest an answer index carries: the reply of a node-hash call, and a fixed digest for a
draw. -/
@[expose]
def replyDigest : (probOracle (NodeDigest n)).Idx → BitString n
  | ⟨Sum.inl _, _⟩ => fun _ => false
  | ⟨Sum.inr _, digest⟩ => digest

/-- One level of the typed climb is one call, at `climbQuery`. -/
theorem climbStepM_hashNode (idx : ℕ) (state : ℕ × BitString n) (sibling : BitString n) :
    climbStepM (hashNode n) idx state sibling =
      FreeM.lift (P := probOracle (NodeDigest n)) (Sum.inr (climbQuery n idx state sibling)) >>=
        fun digest => pure (state.1 + 1, digest) := by
  unfold climbStepM hashNode
  by_cases h : idx / 2 ^ state.1 % 2 = 0
  · have hquery : climbQuery n idx state sibling =
        (state.1 + 1, idx / 2 ^ (state.1 + 1), state.2, sibling) := by
      simp only [climbQuery, h, ↓reduceIte]
    rw [hquery]
    simp only [h, ↓reduceIte]
    rfl
  · have hquery : climbQuery n idx state sibling =
        (state.1 + 1, idx / 2 ^ (state.1 + 1), sibling, state.2) := by
      simp only [climbQuery, h, ↓reduceIte]
    rw [hquery]
    simp only [h, ↓reduceIte]
    rfl

/-- The typed verifier is the fold of the climb followed by the comparison with the root. -/
theorem verifyProg_eq_foldlM (opening : Opening n) :
    verifyProg n opening =
      opening.2.2.1.foldlM (climbStepM (hashNode n) opening.1) (0, opening.2.1) >>=
        fun state => pure (state.2 == opening.2.2.2) := by
  rw [verifyProg, verifyM, climbM_eq_foldlM, Functor.map_map, map_eq_bind_pure_comp]
  rfl

/-! ## The derivation -/

instance : DecidableEq (probOracle (NodeDigest n)).A :=
  haveI : DecidableEq (BitString n) := inferInstance
  inferInstanceAs (DecidableEq (ℕ ⊕ NodeQuery n))

/-- The boundary of the fold: openings in, the state `(level, value)` out. -/
noncomputable abbrev foldBoundary :
    Boundary StepClass.multiTapePolyTime (probOracle (NodeDigest n)) (Opening n)
      (ℕ × BitString n) :=
  typedBoundary (nodeCodec n) (encNodeQuery n) (encOpening n) (encProd encUnary (encBitString n))

private theorem foldBoundary_fst :
    ComputableInPolyTime (fun index : (probOracle (NodeDigest n)).Idx => index.1)
      (foldBoundary n).idx (foldBoundary n).pos :=
  typedBoundary.computableInPolyTime_fst (nodeCodec n) (encNodeQuery n) (encOpening n) _

/-- A state `(level, value)` has the size of its level in unary beside `n` bits. -/
private theorem size_state (level : ℕ) (value : BitString n) :
    StepClass.HasSize.size (C := StepClass.multiTapePolyTime)
      (encProd encUnary (encBitString n)) (level, value) = 2 * level + 1 + n := by
  change (encProd encUnary (encBitString n) (level, value)).length = _
  rw [length_encProd]
  change 2 * StepClass.HasSize.size (C := StepClass.multiTapePolyTime) encUnary level + 1 +
    (List.ofFn value).length = _
  rw [StepClass.size_encUnary, List.length_ofFn]

/-- One level of the climb, derived by the call rule under every answer. -/
theorem climbStepM_isPolyRealizableOn :
    IsPolyRealizableOn StepClass.multiTapePolyTime
      ((foldBoundary n).withInput
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n))))
      (fun _ _ => True) Set.univ fun x => climbStepM (hashNode n) x.1.1 x.2.1 x.2.2 := by
  have hquery : ComputableInPolyTime
      (fun x : Opening n × (ℕ × BitString n) × BitString n =>
        (Sum.inr (climbQuery n x.1.1 x.2.1 x.2.2) : (probOracle (NodeDigest n)).A))
      (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
      (encSum encUnary (encNodeQuery n)) := by
    have hidx : ComputableInPolyTime (fun x : Opening n × (ℕ × BitString n) × BitString n => x.1.1)
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
        encNat := by
      polytime
    have hpow : ComputableInPolyTime
        (fun x : Opening n × (ℕ × BitString n) × BitString n => 2 ^ x.2.1.1)
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
        encNat := by
      polytime
    have hparity : ComputableInPolyTime
        (fun x : Opening n × (ℕ × BitString n) × BitString n =>
          decide (x.1.1 / 2 ^ x.2.1.1 % 2 = 0))
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
        encBool :=
      ComputableInPolyTime.decide_eq' (encB := encNat)
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' hidx hpow) (.const 2))
        (.const 0)
    have hchildren := ComputableInPolyTime.ite hparity
      (f := fun x : Opening n × (ℕ × BitString n) × BitString n => (x.2.1.2, x.2.2))
      (g := fun x => (x.2.2, x.2.1.2)) (encMid := encProd (encBitString n) (encBitString n))
      (by polytime) (by polytime)
    have hheight : ComputableInPolyTime
        (fun x : Opening n × (ℕ × BitString n) × BitString n => x.2.1.1 + 1)
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
        encUnary := by
      polytime
    have hindex : ComputableInPolyTime
        (fun x : Opening n × (ℕ × BitString n) × BitString n => x.1.1 / 2 ^ (x.2.1.1 + 1))
        (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
        encNat := by
      polytime
    refine ((ComputableInPolyTime.sumInr encUnary (encNodeQuery n)).comp
      (hheight.prod (hindex.prod hchildren))).of_enc_eq fun x => ?_
    simp only [climbQuery, decide_eq_true_eq, Function.comp_apply]
  have hflat : ComputableInPolyTime
      (fun pair : (Opening n × (ℕ × BitString n) × BitString n) ×
          ((ℕ × ℕ) ⊕ (NodeQuery n × List Bool)) =>
        (pair.1.2.1.1 + 1, pair.2.elim (fun _ => List.replicate n false) fun reply => reply.2))
      (encProd (encProd (encOpening n) (encProd (encProd encUnary (encBitString n))
        (encBitString n))) (typedIndexWordEncoding (encNodeQuery n)))
      (encProd encUnary encBits) := by
    polytime
  have hanswer : ComputableInPolyTime
      (fun pair : (Opening n × (ℕ × BitString n) × BitString n) ×
          (probOracle (NodeDigest n)).Idx => (pair.1.2.1.1 + 1, replyDigest n pair.2))
      (encProd (encProd (encOpening n) (encProd (encProd encUnary (encBitString n))
        (encBitString n))) (typedIndexEncoding (nodeCodec n) (encNodeQuery n)))
      (encProd encUnary (encBitString n)) := by
    refine (hflat.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.of_eq (f := typedIndex (nodeCodec n)) fun _ => rfl).comp
        (ComputableInPolyTime.snd _ _)))).of_enc_eq ?_
    rintro ⟨x, ⟨_ | query, digest⟩⟩
    · change encProd encUnary (encBitString n) (x.2.1.1 + 1, fun _ => false) =
        encProd encUnary encBits (x.2.1.1 + 1, List.replicate n false)
      simp only [encProd_apply, encBitString_apply, List.ofFn_const]
      rfl
    · rfl
  have hbound : ComputableInPolyTime
      (fun x : Opening n × (ℕ × BitString n) × BitString n =>
        (x.2.1.1 + 1, (fun _ => false : BitString n)))
      (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
      (encProd encUnary (encBitString n)) :=
    (by polytime : ComputableInPolyTime
      (fun x : Opening n × (ℕ × BitString n) × BitString n => x.2.1.1 + 1)
      (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n)))
      encUnary).prod (.const _)
  have h := isPolyRealizableOn_call
    (bd := (foldBoundary n).withInput
      (encProd (encOpening n) (encProd (encProd encUnary (encBitString n)) (encBitString n))))
    (allows := fun _ _ => True) (s := Set.univ)
    (query := fun x => Sum.inr (climbQuery n x.1.1 x.2.1 x.2.2))
    (answer := fun pair => (pair.1.2.1.1 + 1, replyDigest n pair.2)) hquery hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ (foldBoundary_fst n))
    ⟨_, StepClass.Hom.isPolyBounded_size (C := StepClass.multiTapePolyTime) hbound,
      fun x _ digest _ => by
        change StepClass.HasSize.size (C := StepClass.multiTapePolyTime)
            (encProd encUnary (encBitString n)) (x.2.1.1 + 1, digest) ≤
          StepClass.HasSize.size (C := StepClass.multiTapePolyTime)
            (encProd encUnary (encBitString n)) (x.2.1.1 + 1, fun _ => false)
        rw [size_state, size_state]⟩
  rw [show (fun x : Opening n × (ℕ × BitString n) × BitString n =>
      climbStepM (hashNode n) x.1.1 x.2.1 x.2.2) = _ from
    funext fun x => climbStepM_hashNode n x.1.1 x.2.1 x.2.2]
  exact h

/-- The climb, derived by the list-fold rule over one level. The invariant counts the levels
climbed and the entries left, and the value is always an `n`-bit digest. -/
theorem foldlM_climbStepM_isPolyRealizableWithSilentOn :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime (foldBoundary n).withSilent
      (fun _ _ => True) Set.univ fun opening : Opening n =>
        opening.2.2.1.foldlM (climbStepM (hashNode n) opening.1) (0, opening.2.1) := by
  have hbound : ComputableInPolyTime
      (fun opening : Opening n => (opening.2.2.1.length, (fun _ => false : BitString n)))
      (encOpening n) (encProd encUnary (encBitString n)) :=
    (by polytime : ComputableInPolyTime (fun opening : Opening n => opening.2.2.1.length)
      (encOpening n) encUnary).prod (.const _)
  refine IsPolyRealizableWithSilentOn.foldlM_multiTapePolyTime (foldBoundary_fst n)
    (step := fun opening state sibling => climbStepM (hashNode n) opening.1 state sibling)
    ((climbStepM_isPolyRealizableOn n).withSilent (foldBoundary_fst n))
    (by polytime) (by polytime)
    (fun opening state rest => state.1 + rest.length = opening.2.2.1.length)
    (fun _ _ => Nat.zero_add _) (fun _ _ _ _ _ _ _ => Set.mem_univ _) ?_
    ⟨_, StepClass.Hom.isPolyBounded_size (C := StepClass.multiTapePolyTime) hbound,
      fun opening _ state rest _ hstate => ?_⟩
  · intro opening _ state sibling rest _ hstate
    rw [climbStepM_hashNode]
    simp only [FreeM.wpFold_bind, FreeM.wpFold_lift, FreeM.wpFold_pure]
    intro _ _
    simp only [List.length_cons] at hstate
    omega
  · obtain ⟨level, value⟩ := state
    change StepClass.HasSize.size (C := StepClass.multiTapePolyTime)
        (encProd encUnary (encBitString n)) (level, value) ≤
      StepClass.HasSize.size (C := StepClass.multiTapePolyTime)
        (encProd encUnary (encBitString n)) (opening.2.2.1.length, fun _ => false)
    rw [size_state, size_state]
    dsimp only at hstate
    omega

/-- The verifier, derived over the typed interface under every answer: the fold of the climb, then
the comparison with the root. -/
theorem verifyProg_isPolyRealizableWithSilentOn :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (typedBoundary (nodeCodec n) (encNodeQuery n) (encOpening n) encBool).withSilent
      (fun _ _ => True) Set.univ (verifyProg n) := by
  have hcompare : ComputableInPolyTime
      (fun pair : (ℕ × BitString n) × Opening n => decide (pair.1.2 = pair.2.2.2.2))
      (encProd (encProd encUnary (encBitString n)) (encOpening n)) encBool :=
    ComputableInPolyTime.decide_eq' (by polytime) (by polytime)
  have hnext : IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      ((foldBoundary n).withSilent.strongMid encBool) (fun _ _ => True)
      {pair | pair.2 ∈ Set.univ ∧ pair.1 ∈
        (pair.2.2.2.1.foldlM (climbStepM (hashNode n) pair.2.1) (0, pair.2.2.1)).reachableUnder
          fun _ _ => True}
      fun pair => pure (pair.1.2 == pair.2.2.2.2) :=
    (isPolyRealizableOn_ofFn (C := StepClass.multiTapePolyTime)
      (bd := (foldBoundary n).strongMid encBool) hcompare).withSilent (foldBoundary_fst n)
  rw [show verifyProg n = _ from funext (verifyProg_eq_foldlM n)]
  exact (foldlM_climbStepM_isPolyRealizableWithSilentOn n).bindWith hnext

/-- The verifier makes no draws. -/
theorem verifyProg_callsIn (opening : Opening n) :
    (verifyProg n opening).CallsIn fairPositions := by
  have hbind {α β : Type} {x : ProbOracleComp (NodeDigest n) α}
      {f : α → ProbOracleComp (NodeDigest n) β} (hx : x.CallsIn fairPositions)
      (hf : ∀ a, (f a).CallsIn fairPositions) : (x >>= f).CallsIn fairPositions := by
    induction x with
    | pure a => exact hf a
    | liftBind position rest ih =>
        have hx := (FreeM.callsIn_liftBind_iff _ _).mp hx
        exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨hx.1, fun b => ih b (hx.2 b)⟩
  have hfold : ∀ (path : List (BitString n)) (state : ℕ × BitString n),
      (path.foldlM (climbStepM (hashNode n) opening.1) state).CallsIn fairPositions := by
    intro path
    induction path with
    | nil => exact fun _ => trivial
    | cons sibling path ih =>
        intro state
        rw [List.foldlM_cons, climbStepM_hashNode]
        refine hbind ((FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h),
          fun _ => trivial⟩) fun _ => ih _
  rw [verifyProg_eq_foldlM]
  exact hbind (hfold _ _) fun _ => trivial

/-! ## The certificate and what it computes -/

/-- The verifier, lowered to the word oracle along the codec, is strict oracle PPT on openings. -/
theorem verifyProg_isOraclePPTOn :
    IsOraclePPTOn (encOpening n) encBool fun opening =>
      (verifyProg n opening).mapLens (nodeLens n) := by
  have hquery : ComputableInPolyTime (fun query : NodeQuery n => encNodeQuery n query)
      (encNodeQuery n) encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hflat : ComputableInPolyTime
      (fun x : NodeQuery n × List Bool => (x.2.take n ++ List.replicate n false).take n)
      (encProd (encNodeQuery n) encBits) encBits := by
    polytime
  exact (verifyProg_isPolyRealizableWithSilentOn n).isOraclePPTOn_ofCodec (operation := encUnit)
    ((ComputableInPolyTime.const ()).prod hquery) (.const _)
    (hflat.of_enc_eq fun x => BitString.ofFn_ofList_eq_take n (x.2.take n))
    (fun _ _ => trivial) (verifyProg_callsIn n)

/-- Against the word oracle that the codec presents for a typed hash oracle, the lowered verifier
runs as the typed one. -/
theorem runWith_wordOracle_verifyProg {State : Type}
    (oracle : (query : NodeQuery n) → StateT State PMF (BitString n)) (opening : Opening n)
    (s : State) :
    ProbOracleComp.runWith ((nodeCodec n).functionOracle oracle)
        ((verifyProg n opening).mapLens (nodeLens n) : FunctionOracleComp Unit Bool) s =
      ProbOracleComp.runWith oracle (verifyProg n opening) s :=
  runWith_wordOracle_mapLens_ofCodec oracle (fun _ _ => (List.length_ofFn).le)
    (fun _ digest => BitString.ofList_ofFn digest) _ s

/-- Against a deterministic hash, the typed verifier returns the comparison of the pure `climb`
with the root, and leaves the state unchanged. -/
theorem runWith_verifyProg_pure {State : Type} (hash : NodeQuery n → BitString n)
    (opening : Opening n) (s : State) :
    ProbOracleComp.runWith (fun query => (pure (hash query) : StateT State PMF (BitString n)))
        (verifyProg n opening) s =
      PMF.pure (climb (fun h i l r => hash (h, i, l, r)) opening.1 opening.2.1 opening.2.2.1 ==
        opening.2.2.2, s) := by
  have hclimb : ∀ auth : List (BitString n),
      ProbOracleComp.runWith (fun query => (pure (hash query) : StateT State PMF (BitString n)))
          (climbM (hashNode n) opening.1 opening.2.1 auth) s =
        PMF.pure (climb (fun h i l r => hash (h, i, l, r)) opening.1 opening.2.1 auth, s) := by
    intro auth
    induction auth using List.reverseRecOn with
    | nil => rfl
    | append_singleton auth sibling ih =>
        rw [climbM_concat, ProbOracleComp.runWith_bind, ih, PMF.pure_bind, climb_concat]
        split_ifs <;>
          exact (PMF.bind_pure _).trans rfl
  rw [verifyProg, verifyM, ProbOracleComp.runWith_map, hclimb, PMF.pure_map]
  rfl

end PerfectMerkleTree
