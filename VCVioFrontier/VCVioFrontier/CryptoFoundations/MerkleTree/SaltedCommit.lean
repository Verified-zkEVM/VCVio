/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Foundations.Data.BitString.List
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import VCVio.CryptoFoundations.MerkleTree.Salted.Defs
public import VCVioFrontier.OracleComp.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Tactic.PolyTime

/-!
# Building the salted Merkle tree is strict PPT under the cached random oracle

`SaltedMerkle.commitTree enc d msg γ` builds the tree of the salted Merkle commitment of depth `d`
for given messages `msg` and salts `γ`. It runs VCVio's monad-generic addressed builder
`AddressedMerkleTree.buildMerkleTreeAddressedM` with one random-oracle query per leaf and one per
internal node. `SaltedMerkle.buildProg n enc d` runs the same builder over cslib-frontier's typed
random-oracle interface `probOracle` with `n`-bit digests: each hash is one call (`hashCall`). The
messages and the salts are its input.

A codec presents the typed interface to the word oracle (`digestCodec`): a query is sent as its
encoding, and the first `n` bits of a word reply are read as the digest (`digestLens`). Lowered
along the codec's lens, the builder is strict oracle PPT (`buildProg_isOraclePPTOn`). The derivation
follows the builder down the skeleton with PolyFun's call and bind rules: the left subtree, then the
right subtree with the left one as input, then one call at the two root labels. Every tree on a
skeleton has the same encoded length (`length_encFullData`), so each answer has a constant bound.
The builder makes no draws, and `IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec` turns the
derivation into the certificate. Run against cslib-frontier's memoized sampler
`cachedSamplerOracle` from the empty cache, the lowered builder is strict PPT
(`buildProg_isPPTOn_cachedSampler`, from `isPPTOn_runState_cachedSamplerOracle`).

Lifted to `unifSpec + (X →ₒ Y)` and relabelled along `probOracleLens`, `commitTree` is `buildProg`
followed by the commitment's reading of the tree (`mapLens_liftComp_commitTree`). With the law of
the cached word oracle, `rom_evalDist_eq_runState_cachedSamplerOracle`, the output of that strict
PPT machine, read as a commitment, has the law that `ProbCompRuntime.rom` gives `commitTree`
(`rom_evalDist_commitTree`).

## What is fixed and what is assumed

The depth `d` and the digest width `n` are fixed: the input type `TreeInput Msg Salt d` depends on
`d`, so each statement is about one depth and one width, and its machine and polynomial depend on
both. Nothing here is uniform over a family of depths. The messages and the salts are read from the
input, at any encoded length. The query encoding `enc` must compute leaf and node queries in
polynomial time at the chosen encodings (`hleaf`, `hnode`). For the machine, the validity test of
the sampler must be polynomial time and the reply sampler strict PPT on the input. For the law,
every encoded query must be valid and the first `n` bits of a fresh reply uniform (`hsample`).

The salts are input. The scheme's `commit` samples them with `unifSpec` before it calls
`commitTree`, and that sampling is not covered here: its sampler is the `SampleableType` program of
`Fin (2 ^ d) → Salt`, and `isOraclePPTOn_ofCodec` asks that every draw of a program be a fair bit.
-/

public section

namespace SaltedMerkle

open Cslib Cslib.Probability PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation
open Turing.MultiTapeTM BinaryTree MerkleTreeHashing OracleComp OracleSpec VCVioFrontier

variable (n : ℕ) {X Msg Salt : Type}

/-! ## The tree builder over the typed random-oracle interface -/

/-- One call of the typed random-oracle interface at `x`, answered by an `n`-bit digest. -/
@[expose]
def hashCall (x : X) : ProbOracleComp (fun _ : X => BitString n) (BitString n) :=
  FreeM.lift (P := probOracle fun _ : X => BitString n) (Sum.inr x)

/-- The input of the commitment's tree: the message and the salt of each of the `2 ^ d` leaves. -/
abbrev TreeInput (Msg Salt : Type) (d : ℕ) : Type := (Fin (2 ^ d) → Msg) × (Fin (2 ^ d) → Salt)

/-- The tree of `commitTree`, built by VCVio's addressed builder over the typed random-oracle
interface: leaf `i` hashes the message and the salt of position `i`, and an internal node hashes
the labels of its children. -/
@[expose]
def buildProg (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n)) (d : ℕ)
    (input : TreeInput Msg Salt d) :
    ProbOracleComp (fun _ : X => BitString n) (FullData (BitString n) (Skeleton.perfect d)) :=
  AddressedMerkleTree.buildMerkleTreeAddressedM (s := Skeleton.perfect d)
    (fun i => hashCall n (enc.leaf () (input.1 ((SkeletonLeafIndex.perfectEquiv d).symm i),
      input.2 ((SkeletonLeafIndex.perfectEquiv d).symm i))))
    (fun _ a b => hashCall n (enc.node () (a, b)))

/-! ## Encodings and the codec -/

/-- The codec of the typed random-oracle interface on the one word operation: a query is sent as
its encoding, and a digest is returned as its `n` bits. -/
@[expose]
noncomputable def digestCodec (encX : X ↪ List Bool) :
    OracleCodec Unit X fun _ => BitString n where
  encodeQuery x := ((), encX x)
  decodeQuery request := Function.partialInv encX request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ x
    simp only [Prod.mk.injEq, true_and]
    exact encX.injective.isPartialInv x word
  encodeReply _ := encBitString n

/-- The lens that lowers the typed random-oracle interface to the word oracle: it reads the first
`n` bits of a word reply as the digest. -/
noncomputable abbrev digestLens (encX : X ↪ List Bool) :
    Lens (probOracle fun _ : X => BitString n) (wordOracle Unit) :=
  Lens.ofCodec (digestCodec n encX) (fun _ => n) fun _ => BitString.ofList n

/-- A one-leaf tree is its label. -/
private def leafEquiv {α : Type} : FullData α .leaf ≃ α where
  toFun t := t.getRootValue
  invFun := .leaf
  left_inv := by rintro ⟨⟩; rfl
  right_inv _ := rfl

/-- A tree with two subtrees is its root label and its subtrees. -/
private def internalEquiv {α : Type} {l r : Skeleton} :
    FullData α (.internal l r) ≃ α × FullData α l × FullData α r where
  toFun
    | .internal value left right => (value, left, right)
  invFun x := .internal x.1 x.2.1 x.2.2
  left_inv := by rintro ⟨⟩; rfl
  right_inv _ := rfl

/-- A tree of `n`-bit labels on a skeleton: a leaf as its label, and an internal node as its label
followed by its two subtrees. Each left subtree is framed inside a pair, so on the perfect skeleton
of depth `d` the length grows as `3 ^ d`. -/
noncomputable def encFullData : (s : Skeleton) → FullData (BitString n) s ↪ List Bool
  | .leaf => encOfEquiv leafEquiv (encBitString n)
  | .internal l r =>
      encOfEquiv internalEquiv (encProd (encBitString n) (encProd (encFullData l) (encFullData r)))

/-- The length of every encoded tree of `n`-bit labels on `s`. -/
@[expose]
def fullDataLength : Skeleton → ℕ
  | .leaf => n
  | .internal l r => 2 * n + 1 + (2 * fullDataLength l + 1 + fullDataLength r)

/-- Every tree of `n`-bit labels on `s` has the same encoded length, `fullDataLength n s`. -/
theorem length_encFullData : (s : Skeleton) → (t : FullData (BitString n) s) →
    (encFullData n s t).length = fullDataLength n s
  | .leaf, .leaf _ => by
      simp [encFullData, leafEquiv, fullDataLength]
  | .internal l r, .internal _ left right => by
      simp [encFullData, internalEquiv, fullDataLength,
        length_encFullData l left, length_encFullData r right]

/-- The input in words: the messages and then the salts, each as a table of `2 ^ d` entries. -/
noncomputable abbrev encTreeInput (encMsg : Msg ↪ List Bool) (encSalt : Salt ↪ List Bool)
    (d : ℕ) : TreeInput Msg Salt d ↪ List Bool :=
  encProd (encPi encMsg) (encPi encSalt)

/-! ## The derivation -/

section Derivation

variable {n} (encX : X ↪ List Bool)

/-- The digest an answer index carries: the reply of a call, and a fixed digest for a draw. -/
private def replyDigest : (probOracle fun _ : X => BitString n).Idx → BitString n
  | ⟨Sum.inl _, _⟩ => fun _ => false
  | ⟨Sum.inr _, digest⟩ => digest

private theorem replyDigest_computable :
    ComputableInPolyTime (replyDigest (n := n) (X := X))
      (typedIndexEncoding (digestCodec n encX) encX) (encBitString n) := by
  have hflat : ComputableInPolyTime
      (fun index : (ℕ × ℕ) ⊕ (X × List Bool) =>
        index.elim (fun _ => List.replicate n false) fun reply => reply.2)
      (typedIndexWordEncoding encX) encBits := by
    polytime
  refine (hflat.comp (ComputableInPolyTime.of_eq (f := typedIndex (digestCodec n encX))
    fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_ | _, digest⟩
  · simp only [replyDigest, encBitString_apply, List.ofFn_const]
    rfl
  · rfl

private theorem getRootValue_computable : (s : Skeleton) →
    ComputableInPolyTime (fun t : FullData (BitString n) s => t.getRootValue) (encFullData n s)
      (encBitString n)
  | .leaf => ComputableInPolyTime.of_eq fun _ => rfl
  | .internal l r =>
      ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.of_eq (f := internalEquiv) fun _ => rfl)).of_enc_eq
        (by rintro ⟨⟩; rfl)

/-- The builder over any skeleton, derived by the call rule at each vertex: the left subtree, then
the right subtree reading the left one, then the call at the two root labels. Every tree on the
skeleton has the same size, so each answer is bounded by a constant. -/
private theorem build_isPolyRealizableOn [DecidableEq X]
    (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n))
    (hnode : ComputableInPolyTime (enc.node ()) (encProd (encBitString n) (encBitString n)) encX) :
    (s : Skeleton) → {I : Type} → (encI : I ↪ List Bool) →
    (leafQuery : I → SkeletonLeafIndex s → X) →
    (∀ j, ComputableInPolyTime (fun x => leafQuery x j) encI encX) →
    IsPolyRealizableOn StepClass.multiTapePolyTime
      (typedBoundary (digestCodec n encX) encX encI (encFullData n s)) (fun _ _ => True) Set.univ
      fun x => AddressedMerkleTree.buildMerkleTreeAddressedM (fun j => hashCall n (leafQuery x j))
        (fun _ a b => hashCall n (enc.node () (a, b)))
  | .leaf, I, encI, leafQuery, hleafQuery => by
      have h := isPolyRealizableOn_call
        (bd := typedBoundary (digestCodec n encX) encX encI (encFullData n .leaf))
        (allows := fun _ _ => True) (s := Set.univ)
        (query := fun x => Sum.inr (leafQuery x .ofLeaf))
        (answer := fun pair => FullData.leaf (replyDigest pair.2))
        ((ComputableInPolyTime.sumInr encUnary encX).comp (hleafQuery .ofLeaf))
        (((replyDigest_computable encX).comp (ComputableInPolyTime.snd _ _)).of_enc_eq
          fun _ => rfl)
        (Lens.isAdmissible_id_multiTapePolyTime _ (typedBoundary.computableInPolyTime_fst _ _ _ _))
        ⟨fun _ => fullDataLength n .leaf, ⟨fullDataLength n .leaf, 0, fun _ => by simp⟩,
          fun _ _ _ _ => (length_encFullData n _ _).le⟩
      refine h.congr fun x => ?_
      rfl
  | .internal l r, I, encI, leafQuery, hleafQuery => by
      have hl := build_isPolyRealizableOn enc hnode l encI (fun x i => leafQuery x (.ofLeft i))
        fun i => hleafQuery (.ofLeft i)
      have hr := build_isPolyRealizableOn enc hnode r (encProd (encFullData n l) encI)
        (fun pair j => leafQuery pair.2 (.ofRight j))
        fun j => (hleafQuery (.ofRight j)).comp (ComputableInPolyTime.snd _ _)
      have hroot := isPolyRealizableOn_call
        (bd := typedBoundary (digestCodec n encX) encX
          (encProd (encFullData n r) (encProd (encFullData n l) encI))
          (encFullData n (.internal l r)))
        (allows := fun _ _ => True) (s := Set.univ)
        (query := fun pair => Sum.inr (enc.node () (pair.2.1.getRootValue, pair.1.getRootValue)))
        (answer := fun pair => FullData.internal (replyDigest pair.2) pair.1.2.1 pair.1.1)
        ((ComputableInPolyTime.sumInr encUnary encX).comp (hnode.comp
          (((getRootValue_computable l).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
          ((getRootValue_computable r).comp (ComputableInPolyTime.fst _ _)))))
        ((((replyDigest_computable encX).comp (ComputableInPolyTime.snd _ _)).prod
          ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
            (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).of_enc_eq
            fun _ => rfl)
        (Lens.isAdmissible_id_multiTapePolyTime _ (typedBoundary.computableInPolyTime_fst _ _ _ _))
        ⟨fun _ => fullDataLength n (.internal l r),
          ⟨fullDataLength n (.internal l r), 0, fun _ => by simp⟩,
          fun _ _ _ _ => (length_encFullData n _ _).le⟩
      have hroot' : IsPolyRealizableOn StepClass.multiTapePolyTime
          ((typedBoundary (digestCodec n encX) encX (encProd (encFullData n l) encI)
            (encFullData n r)).strongMid (encFullData n (.internal l r))) (fun _ _ => True) Set.univ
          fun pair : FullData (BitString n) r × FullData (BitString n) l × I =>
            hashCall n (enc.node () (pair.2.1.getRootValue, pair.1.getRootValue)) >>= fun root =>
              pure (FullData.internal root pair.2.1 pair.1) :=
        hroot.congr fun _ => rfl
      have hright : IsPolyRealizableOn StepClass.multiTapePolyTime
          ((typedBoundary (digestCodec n encX) encX encI (encFullData n l)).strongMid
            (encFullData n (.internal l r))) (fun _ _ => True) Set.univ
          fun pair : FullData (BitString n) l × I =>
            AddressedMerkleTree.buildMerkleTreeAddressedM
                (fun j => hashCall n (leafQuery pair.2 (.ofRight j)))
                (fun _ a b => hashCall n (enc.node () (a, b))) >>= fun right =>
              hashCall n (enc.node () (pair.1.getRootValue, right.getRootValue)) >>= fun root =>
                pure (FullData.internal root pair.1 right) := by
        have h := hr.bindWith (outRep := encFullData n (.internal l r))
          (next := fun (pair : FullData (BitString n) l × I) (right : FullData (BitString n) r) =>
            hashCall n (enc.node () (pair.1.getRootValue, right.getRootValue)) >>= fun root =>
              pure (FullData.internal root pair.1 right))
          (hroot'.mono (Set.subset_univ _))
        exact h.mono (Set.subset_univ _)
      refine (hl.bindWith (outRep := encFullData n (.internal l r))
        (next := fun (x : I) (left : FullData (BitString n) l) =>
          AddressedMerkleTree.buildMerkleTreeAddressedM
              (fun j => hashCall n (leafQuery x (.ofRight j)))
              (fun _ a b => hashCall n (enc.node () (a, b))) >>= fun right =>
            hashCall n (enc.node () (left.getRootValue, right.getRootValue)) >>= fun root =>
              pure (FullData.internal root left right))
        (hright.mono (Set.subset_univ _))).congr fun x => ?_
      rfl

private theorem callsIn_bind {α β : Type} {x : ProbOracleComp (fun _ : X => BitString n) α}
    {f : α → ProbOracleComp (fun _ : X => BitString n) β} (hx : x.CallsIn fairPositions)
    (hf : ∀ a, (f a).CallsIn fairPositions) : (x >>= f).CallsIn fairPositions := by
  induction x with
  | pure a => exact hf a
  | liftBind position rest ih =>
      have hx := (FreeM.callsIn_liftBind_iff _ _).mp hx
      exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨hx.1, fun b => ih b (hx.2 b)⟩

private theorem callsIn_hashCall (x : X) : (hashCall n x).CallsIn fairPositions :=
  (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ => trivial⟩

/-- The builder makes no draws. -/
private theorem callsIn_build (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n)) :
    (s : Skeleton) → (leafQuery : SkeletonLeafIndex s → X) →
    (AddressedMerkleTree.buildMerkleTreeAddressedM (fun j => hashCall n (leafQuery j))
      (fun _ a b => hashCall n (enc.node () (a, b)))).CallsIn fairPositions
  | .leaf, _ => callsIn_bind (callsIn_hashCall _) fun _ => trivial
  | .internal l r, _ =>
      callsIn_bind (callsIn_build enc l _) fun _ => callsIn_bind (callsIn_build enc r _) fun _ =>
        callsIn_bind (callsIn_hashCall _) fun _ => trivial

end Derivation

/-! ## The certificates -/

section Certificates

variable {n} (encX : X ↪ List Bool) (encMsg : Msg ↪ List Bool) (encSalt : Salt ↪ List Bool)
  (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n)) (d : ℕ)

/-- The tree builder, lowered to the word oracle along the codec, is strict oracle PPT on the
messages and salts, when the query encoding computes leaf and node queries in polynomial time. The
depth `d` and the width `n` are fixed, so the certificate is one per depth and width. -/
theorem buildProg_isOraclePPTOn
    (hleaf : ComputableInPolyTime (enc.leaf ()) (encProd encMsg encSalt) encX)
    (hnode : ComputableInPolyTime (enc.node ()) (encProd (encBitString n) (encBitString n)) encX) :
    IsOraclePPTOn (encTreeInput encMsg encSalt d) (encFullData n (Skeleton.perfect d))
      fun input => (buildProg n enc d input).mapLens (digestLens n encX) := by
  classical
  have hquery : ComputableInPolyTime (fun x : X => encX x) encX encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hflat : ComputableInPolyTime
      (fun x : X × List Bool => (x.2.take n ++ List.replicate n false).take n)
      (encProd encX encBits) encBits := by
    polytime
  exact ((build_isPolyRealizableOn encX enc hnode (Skeleton.perfect d)
    (encTreeInput encMsg encSalt d) _ fun j => hleaf.comp
      (((ComputableInPolyTime.pi_apply encMsg _).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.pi_apply encSalt _).comp (ComputableInPolyTime.snd _ _)))).withSilent
    (typedBoundary.computableInPolyTime_fst _ _ _ _)).isOraclePPTOn_ofCodec (operation := encUnit)
    ((ComputableInPolyTime.const ()).prod hquery) (.const _)
    (hflat.of_enc_eq fun x => BitString.ofFn_ofList_eq_take n (x.2.take n))
    (fun _ _ => trivial) fun _ => callsIn_build enc _ _

/-- Run against the memoized sampler `cachedSamplerOracle valid sampleReply` from the empty cache,
the lowered tree builder is strict PPT on the messages and salts. It returns the tree and the final
cache. The depth `d` and the width `n` are fixed. The validity test must be polynomial time, and the
reply sampler, the same at every input, strict PPT on the input. -/
theorem buildProg_isPPTOn_cachedSampler
    (hleaf : ComputableInPolyTime (enc.leaf ()) (encProd encMsg encSalt) encX)
    (hnode : ComputableInPolyTime (enc.node ()) (encProd (encBitString n) (encBitString n)) encX)
    (valid : List Bool → Bool) (sampleReply : _root_.ProbComp (List Bool))
    (hvalid : ComputableInPolyTime valid encBits encBool)
    (hsample : IsPPTOn (encTreeInput encMsg encSalt d) encBits fun _ => sampleReply) :
    IsPPTOn (encTreeInput encMsg encSalt d)
      (encProd (encFullData n (Skeleton.perfect d)) (encMemoCache encBits encBits)) fun input =>
        (Cslib.ProbOracleComp.runState
          ((buildProg n enc d input).mapLens (digestLens n encX) : FunctionOracleComp Unit _)
          fun request => cachedSamplerOracle valid sampleReply request.2).run [] :=
  isPPTOn_runState_cachedSamplerOracle (prepare := id) (valid := fun _ => valid)
    (buildProg_isOraclePPTOn encX encMsg encSalt enc d hleaf hnode) ComputableInPolyTime.id'
    (hvalid.comp (ComputableInPolyTime.snd _ _)) hsample

end Certificates

/-! ## The law -/

section Law

variable {n}

/-- VCVio's `commitTree`, lifted to the random-oracle interface and relabelled as cslib-frontier's
interface, is the tree builder followed by the commitment's reading of the tree: its root, and the
trapdoor of the salts and the labels. -/
theorem mapLens_liftComp_commitTree (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n))
    (d : ℕ) (msg : Fin (2 ^ d) → Msg) (γ : Fin (2 ^ d) → Salt) :
    (liftComp (commitTree enc d msg γ) (_root_.unifSpec + (X →ₒ BitString n))).mapLens
        (probOracleLens X (BitString n)) =
      (fun t => (t.getRootValue, (fun i => some (γ i), t.map some))) <$>
        buildProg n enc d (msg, γ) := by
  have hquery : ∀ x : X,
      (FreeM.mapLensHom (probOracleLens X (BitString n)))
          (liftM ((X →ₒ BitString n).query x) :
            _root_.OracleComp (_root_.unifSpec + (X →ₒ BitString n)) (BitString n)) =
        hashCall n x := fun x => rfl
  rw [liftComp, ← FreeM.mapLensHom_apply, simulateQ_natural]
  simp only [hquery, commitTree, simulateQ_bind, simulateQ_pure,
    AddressedMerkleTree.simulateQ_buildMerkleTreeAddressedM_with, simulateQ_spec_query, buildProg,
    map_eq_bind_pure_comp]
  rfl

variable (encX : X ↪ List Bool) [DecidableEq X]

/-- At messages `msg` and salts `γ`, the output law of the machine of
`buildProg_isPPTOn_cachedSampler`, with the tree read as a commitment, is the law that
`ProbCompRuntime.rom` gives VCVio's `commitTree enc d msg γ`. Every encoded query must be valid, and
the first `n` bits of a fresh reply uniform on `BitString n`. The salts are given: the scheme's
`commit` also samples them. -/
theorem rom_evalDist_commitTree (enc : QueryEncoding X Unit Unit (Msg × Salt) (BitString n))
    (d : ℕ) [MeasurableSpace (BitString n × Td (BitString n) Salt d)] (valid : List Bool → Bool)
    (hvalid : ∀ x, valid (encX x) = true) (sampleReply : _root_.ProbComp (List Bool))
    (hsample : (fun w => BitString.ofList n (w.take n)) <$> sampleReply =ᵈ
      ($ᵗ (BitString n) : _root_.ProbComp (BitString n)))
    (msg : Fin (2 ^ d) → Msg) (γ : Fin (2 ^ d) → Salt) :
    (ProbCompRuntime.rom (X →ₒ BitString n)).evalDist
        (liftComp (commitTree enc d msg γ) (_root_.unifSpec + (X →ₒ BitString n))) =
      𝒟[(fun result => (result.1.getRootValue, (fun i => some (γ i), result.1.map some))) <$>
        ((Cslib.ProbOracleComp.runState
          ((buildProg n enc d (msg, γ)).mapLens (digestLens n encX) : FunctionOracleComp Unit _)
          fun request => cachedSamplerOracle valid sampleReply request.2).run [] :
            _root_.ProbComp (FullData (BitString n) (Skeleton.perfect d) ×
              List (List Bool × List Bool)))] := by
  rw [rom_evalDist_eq_runState_cachedSamplerOracle (digestCodec n encX) (fun _ => n)
    (fun _ => BitString.ofList n) valid hvalid sampleReply (fun _ => hsample),
    mapLens_liftComp_commitTree, FreeM.mapLens_map, Cslib.ProbOracleComp.runState_map,
    StateT.run_map, Functor.map_map]

end Law

end SaltedMerkle
