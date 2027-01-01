/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import HashSig.SLHDSA.GeneralScheme
import ToMathlib.Data.Vector.Map
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Map

/-!
# Changes of representation for SLH-DSA primitives

Two bundles can represent the same nodes as byte vectors or as machine words.
A map between the bundles lets the internal algorithms use either representation.

## Main definitions

* `SLHDSA.Primitives.Hom` maps seeds, message-PRF keys and nodes between two bundles.
  It preserves the bytes of each node and commutes with the hash functions.
* `SLHDSA.Primitives.Hom.algorithms` maps the inputs to the second bundle, runs
  the algorithms there and converts the output nodes back.

## Main statements

* `SLHDSA.Primitives.Hom.map_keygenInternal` shows that mapping the generated keys
  gives the same pair as generating keys from the mapped seeds.
* `SLHDSA.Primitives.Hom.map_signInternal` gives the corresponding result for signing
  with the mapped key and randomizer input.
* `SLHDSA.Primitives.Hom.verifyInternal_map` shows that verification gives the same
  verdict when the map on nodes is injective.
* `SLHDSA.Primitives.Hom.algorithms_eq` proves equality of the algorithm bundles
  when the conversion back is a left inverse of the map on nodes.
-/

public section

namespace SLHDSA

variable {p : Params}

/-! ### Maps of signatures -/

section Signatures

variable {A B : CorePrimitives p}

/-- `f` applied to every node of an XMSS signature. -/
def XmssSigCore.map (f : A.Y → B.Y) (sig : XmssSigCore p A) : XmssSigCore p B :=
  ⟨sig.wots.map f, sig.auth.map f⟩

/-- `f` applied to every node of the signature of one FORS tree. -/
def ForsTreeSigCore.map (f : A.Y → B.Y) (sig : ForsTreeSigCore p A) : ForsTreeSigCore p B :=
  ⟨f sig.sk, sig.auth.map f⟩

/-- `f` applied to every node of a signature. -/
def SignatureCore.map (f : A.Y → B.Y) (sig : SignatureCore p A) : SignatureCore p B :=
  ⟨f sig.randomness, sig.fors.map (.map f), sig.hypertree.map (.map f)⟩

/-- A left inverse on nodes gives a left inverse on signatures. -/
theorem SignatureCore.map_map_cancel {f : A.Y → B.Y} {g : B.Y → A.Y} (h : ∀ x, g (f x) = x)
    (sig : SignatureCore p A) : (sig.map f).map g = sig := by
  simp [SignatureCore.map, ForsTreeSigCore.map, XmssSigCore.map, Function.comp_def, h]

end Signatures

/-! ### Maps of bundles -/

/-- A map between primitive bundles that preserves node encodings and commutes with each
hash function. -/
structure Primitives.Hom (A B : Primitives p) where
  /-- The map of public seeds. -/
  pkSeed : A.PkSeed → B.PkSeed
  /-- The map of secret seeds. -/
  skSeed : A.SkSeed → B.SkSeed
  /-- The map of message-PRF keys. -/
  skPrf : A.SkPrf → B.SkPrf
  /-- The map of nodes. -/
  node : A.Y → B.Y
  /-- The map commutes with the tweakable hash. -/
  map_tl (pk : A.PkSeed) (a : Adrs) (xs : List A.Y) :
    node (A.Tl pk a xs) = B.Tl (pkSeed pk) a (xs.map node)
  /-- The map commutes with the PRF of the secret values. -/
  map_prf (pk : A.PkSeed) (sk : A.SkSeed) (a : Adrs) :
    node (A.PRF pk sk a) = B.PRF (pkSeed pk) (skSeed sk) a
  /-- The map commutes with the PRF of the randomizer. -/
  map_prfMsg (k : A.SkPrf) (r : A.Y) (msg : List Byte) :
    node (A.PRFmsg k r msg) = B.PRFmsg (skPrf k) (node r) msg
  /-- Both bundles give a message the same digest. -/
  hmsg_map (r : A.Y) (pk : A.PkSeed) (root : A.Y) (msg : List Byte) :
    B.Hmsg (node r) (pkSeed pk) (node root) msg = A.Hmsg r pk root msg
  /-- A node and its image have the same bytes. -/
  yToBytes_map (x : A.Y) : B.yToBytes (node x) = A.yToBytes x

namespace Primitives.Hom

variable {A B : Primitives p} (φ : Hom A B)

/-! ### WOTS+ -/

theorem map_chain (pk : A.PkSeed) (a : Adrs) (x : A.Y) (i s : ℕ) :
    φ.node (chain A pk a x i s) = chain B (φ.pkSeed pk) a (φ.node x) i s := by
  induction s with
  | zero => simp only [chain_zero]
  | succ s ih => simp only [chain_succ, φ.map_tl, List.map_cons, List.map_nil, ih]

theorem chainStepsCore_map (msg : A.Y) (i : ℕ) :
    chainStepsCore B.core (φ.node msg) i = chainStepsCore A.core msg i := by
  simp only [chainStepsCore, chainLengthsCore, wotsMsgDigitsCore, φ.yToBytes_map]

theorem map_wotsPkGen (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) :
    φ.node (wotsPkGen A sk pk a) = wotsPkGen B (φ.skSeed sk) (φ.pkSeed pk) a := by
  simp only [wotsPkGen_eq_tl, wotsPkGenTops_eq_ofFn, φ.map_tl, ← Vector.toList_map,
    Vector.map_ofFn, Function.comp_def, φ.map_chain, φ.map_prf]

theorem map_wotsSign (msg : A.Y) (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) :
    (wotsSign A msg sk pk a).map φ.node =
      wotsSign B (φ.node msg) (φ.skSeed sk) (φ.pkSeed pk) a := by
  simp only [wotsSign_eq_ofFn, Vector.map_ofFn, Function.comp_def, φ.map_chain, φ.map_prf,
    φ.chainStepsCore_map]

theorem map_wotsPkFromSig (sig : WotsSig p A.core) (msg : A.Y) (pk : A.PkSeed) (a : Adrs) :
    φ.node (wotsPkFromSig A sig msg pk a) =
      wotsPkFromSig B (sig.map φ.node) (φ.node msg) (φ.pkSeed pk) a := by
  simp only [wotsPkFromSig_eq_tl, wotsPkFromSigTops_eq_ofFn, φ.map_tl, ← Vector.toList_map,
    Vector.map_ofFn, Function.comp_def, φ.map_chain, φ.chainStepsCore_map, Vector.getElem_map]

/-! ### XMSS -/

theorem map_xmssLeaf (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) (t : ℕ) :
    φ.node (xmssLeaf A sk pk a t) = xmssLeaf B (φ.skSeed sk) (φ.pkSeed pk) a t := by
  simp only [xmssLeaf_eq_wotsPkGen, φ.map_wotsPkGen]

theorem map_xmssNodeHash (pk : A.PkSeed) (a : Adrs) (z t : ℕ) (l r : A.Y) :
    φ.node (xmssNodeHash A pk a z t l r) =
      xmssNodeHash B (φ.pkSeed pk) a z t (φ.node l) (φ.node r) := by
  simp only [xmssNodeHash_eq_h, φ.map_tl, List.map_cons, List.map_nil]

theorem map_xmssRoot (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) :
    φ.node (xmssRoot A sk pk a) = xmssRoot B (φ.skSeed sk) (φ.pkSeed pk) a := by
  simp only [xmssRoot_eq_node, xmssNode_eq_merkleRoot, PerfectMerkleTree.map_merkleRoot
    (φ.map_xmssLeaf sk pk a) (φ.map_xmssNodeHash pk a)]

theorem map_xmssSign (msg : A.Y) (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) (idx : ℕ) :
    (xmssSign A msg sk pk a idx).map φ.node =
      xmssSign B (φ.node msg) (φ.skSeed sk) (φ.pkSeed pk) a idx := by
  simp only [xmssSign_eq_pair, XmssSigCore.map, φ.map_wotsSign,
    PerfectMerkleTree.map_intrinsicAuthPath (φ.map_xmssLeaf sk pk a) (φ.map_xmssNodeHash pk a)]

theorem map_xmssPkFromSig (idx : ℕ) (sig : XmssSig p A.core) (msg : A.Y) (pk : A.PkSeed)
    (a : Adrs) :
    φ.node (xmssPkFromSig A idx sig msg pk a) =
      xmssPkFromSig B idx (sig.map φ.node) (φ.node msg) (φ.pkSeed pk) a := by
  simp only [xmssPkFromSig_eq_climb, XmssSigCore.map, φ.map_wotsPkFromSig, Vector.toList_map,
    PerfectMerkleTree.map_climb (φ.map_xmssNodeHash pk a)]

/-! ### FORS -/

theorem map_forsLeaf (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) (t : ℕ) :
    φ.node (forsLeaf A sk pk a t) = forsLeaf B (φ.skSeed sk) (φ.pkSeed pk) a t := by
  simp only [forsLeaf_eq_f, forsSkGenCore, φ.map_tl, List.map_cons, List.map_nil, φ.map_prf]

theorem map_forsNodeHash (pk : A.PkSeed) (a : Adrs) (z t : ℕ) (l r : A.Y) :
    φ.node (forsNodeHash A pk a z t l r) =
      forsNodeHash B (φ.pkSeed pk) a z t (φ.node l) (φ.node r) := by
  simp only [forsNodeHash_eq_h, φ.map_tl, List.map_cons, List.map_nil]

theorem map_forsSign (md : List Byte) (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) :
    (forsSign A md sk pk a).map (.map φ.node) =
      forsSign B md (φ.skSeed sk) (φ.pkSeed pk) a := by
  simp only [forsSign_eq_ofFn, Vector.map_ofFn, Function.comp_def, ForsTreeSigCore.map,
    forsSkGenCore, φ.map_prf,
    PerfectMerkleTree.map_intrinsicAuthPath (φ.map_forsLeaf sk pk a) (φ.map_forsNodeHash pk a)]

theorem map_forsPkFromSig (sig : ForsSigCore p A.core) (md : List Byte) (pk : A.PkSeed)
    (a : Adrs) :
    φ.node (forsPkFromSig A sig md pk a) =
      forsPkFromSig B (sig.map (.map φ.node)) md (φ.pkSeed pk) a := by
  simp only [forsPkFromSig_eq_tl, φ.map_tl, ← Vector.toList_map, Vector.map_ofFn,
    Function.comp_def, PerfectMerkleTree.map_climb (φ.map_forsNodeHash pk a), Vector.getElem_map,
    ForsTreeSigCore.map, List.map_cons, List.map_nil]

/-! ### The hypertree -/

section Hypertree

variable {vp : ValidatedParams} {A B : Primitives vp.params} (φ : Hom A B)

theorem map_root (sk : A.SkSeed) (pk : A.PkSeed) :
    φ.node (GeneralHypertree.root vp A sk pk) =
      GeneralHypertree.root vp B (φ.skSeed sk) (φ.pkSeed pk) := by
  simp only [GeneralHypertree.root_eq_xmssRoot, φ.map_xmssRoot]

theorem map_signFromPosition (sk : A.SkSeed) (pk : A.PkSeed) (recoverFinal : Bool)
    (pos : LayerPosition vp) (layers : ℕ) (h : pos.layer.val + layers = vp.params.d) (msg : A.Y) :
    (GeneralHypertree.signFromPosition vp A sk pk recoverFinal pos layers h msg).map
        (.map φ.node) =
      GeneralHypertree.signFromPosition vp B (φ.skSeed sk) (φ.pkSeed pk) recoverFinal pos layers h
        (φ.node msg) := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos msg with
  | zero => exact Vector.ext nofun
  | one =>
    simp only [GeneralHypertree.signFromPosition_one, ite_self, ← φ.map_xmssSign, Vector.map_mk,
      List.map_toArray, List.map_cons, List.map_nil]
  | more layers _ ih =>
    simp only [GeneralHypertree.signFromPosition_add_two, Vector.map_insertIdx, φ.map_xmssSign,
      φ.map_xmssPkFromSig, ih]

theorem map_recoverFromPosition (pk : A.PkSeed) (pos : LayerPosition vp) (layers : ℕ)
    (h : pos.layer.val + layers = vp.params.d) (msg : A.Y)
    (sigs : Vector (XmssSig vp.params A.core) layers) :
    φ.node (GeneralHypertree.recoverFromPosition vp A pk pos layers h msg sigs) =
      GeneralHypertree.recoverFromPosition vp B (φ.pkSeed pk) pos layers h (φ.node msg)
        (sigs.map (.map φ.node)) := by
  induction layers using Nat.twoStepInduction generalizing pos msg with
  | zero => rfl
  | one =>
    simp only [GeneralHypertree.recoverFromPosition_one, φ.map_xmssPkFromSig, Vector.map_head]
  | more layers _ ih =>
    simp only [GeneralHypertree.recoverFromPosition_add_two, φ.map_xmssPkFromSig, ih,
      Vector.map_head, Vector.map_tail]

/-! ### The scheme -/

/-- The image of a public key. -/
def publicKey (key : PublicKeyCore A.core) : PublicKeyCore B.core :=
  ⟨φ.pkSeed key.pkSeed, φ.node key.pkRoot⟩

/-- The image of a secret key. -/
def secretKey (key : SecretKeyCore A.core) : SecretKeyCore B.core :=
  ⟨φ.skSeed key.skSeed, φ.skPrf key.skPrf, φ.pkSeed key.pkSeed, φ.node key.pkRoot⟩

/-- Key generation commutes with a map of primitive bundles. -/
theorem map_keygenInternal (sk : A.SkSeed) (prf : A.SkPrf) (pk : A.PkSeed) :
    (GeneralScheme.keygenInternal vp A sk prf pk).map φ.publicKey φ.secretKey =
      GeneralScheme.keygenInternal vp B (φ.skSeed sk) (φ.skPrf prf) (φ.pkSeed pk) := by
  apply Prod.ext
  · simp only [Prod.map_fst, GeneralScheme.keygenInternal_fst, publicKey, φ.map_root]
  · simp only [Prod.map_snd, GeneralScheme.keygenInternal_snd, secretKey, φ.map_root]

/-- Signing commutes with a map of primitive bundles. -/
theorem map_signInternal (msg : List Byte) (sk : SecretKeyCore A.core) (addrnd : A.Y) :
    (GeneralScheme.signInternal vp A msg sk addrnd).map φ.node =
      GeneralScheme.signInternal vp B msg (φ.secretKey sk) (φ.node addrnd) := by
  simp only [GeneralScheme.signInternal_eq, SignatureCore.map, secretKey, ← φ.map_prfMsg,
    φ.hmsg_map, ← φ.map_forsSign, ← φ.map_forsPkFromSig,
    GeneralHypertree.sign_eq_signFromPosition, ← φ.map_signFromPosition]

/-- A signature verifies exactly when its image does, if no two nodes have the same image. -/
theorem verifyInternal_map [DecidableEq A.Y] [DecidableEq B.Y]
    (hφ : Function.Injective φ.node) (msg : List Byte)
    (sig : GeneralScheme.SignatureCore vp A.core) (pk : PublicKeyCore A.core) :
    GeneralScheme.verifyInternal vp B msg (sig.map φ.node) (φ.publicKey pk) =
      GeneralScheme.verifyInternal vp A msg sig pk := by
  simp only [GeneralScheme.verifyInternal_eq_decide, SignatureCore.map, publicKey, φ.hmsg_map,
    ← φ.map_forsPkFromSig, GeneralHypertree.pkFromSig_eq_recoverFromPosition,
    ← φ.map_recoverFromPosition, hφ.eq_iff]

/-! ### Running the scheme over another bundle -/

/-- Run the internal algorithms over `B` with inputs from `A`. The map `φ` converts the inputs,
and `f` converts the output nodes back to the representation in `A`. -/
@[inline] def algorithms [DecidableEq B.Y] (f : B.Y → A.Y) :
    GeneralScheme.InternalAlgorithms vp A where
  keygen skSeed skPrf pkSeed :=
    let root := f (GeneralScheme.keygenInternal vp B (φ.skSeed skSeed) (φ.skPrf skPrf)
      (φ.pkSeed pkSeed)).1.pkRoot
    (⟨pkSeed, root⟩, ⟨skSeed, skPrf, pkSeed, root⟩)
  sign msg sk addrnd :=
    (GeneralScheme.signInternal vp B msg (φ.secretKey sk) (φ.node addrnd)).map f
  verify msg sig pk :=
    GeneralScheme.verifyInternal vp B msg (sig.map φ.node) (φ.publicKey pk)

/-- If `f` is a left inverse of `φ.node`, the converted algorithms agree with the internal
algorithms over `A` on every input. -/
theorem algorithms_eq [DecidableEq A.Y] [DecidableEq B.Y] {f : B.Y → A.Y}
    (hf : Function.LeftInverse f φ.node) :
    φ.algorithms f = GeneralScheme.internalAlgorithms vp A := by
  unfold algorithms GeneralScheme.internalAlgorithms
  congr
  · funext skSeed skPrf pkSeed
    apply Prod.ext <;>
      simp [← φ.map_keygenInternal, publicKey, GeneralScheme.keygenInternal_fst,
        GeneralScheme.keygenInternal_snd, hf _]
  · funext msg sk addrnd
    simp [← φ.map_signInternal, SignatureCore.map_map_cancel hf]
  · funext msg sig pk
    exact φ.verifyInternal_map hf.injective msg sig pk

end Hypertree

end Primitives.Hom

end SLHDSA
